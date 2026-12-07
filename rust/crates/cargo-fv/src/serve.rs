//! `lean-backend --serve` workers (#1290): one long-lived `lean-backend` process per parallel
//! compilation instead of one process per function, which saves the process start (the Lean
//! module initialisers, about 19 ms of CPU per run; 20,465 runs in the deps example's
//! `--test crates` target). The protocol is in the docstring of `FVTest/Backend/Main.lean`; a
//! request runs `mainWith`, the code of a fresh process, and its output is the bytes the worker
//! writes between two requests, so a run gives the same [`Output`] as a process would.
//!
//! The workers of one `fv-rustc` process are kept between the functions of its codegen units
//! and stopped by [`shutdown`] once its objects are processed. A process has at most as many
//! workers as runs at once (its compile threads, at most `FV_JOBS`), and the idle ones are
//! bounded by memory ([`release`]): after a run, the idle workers are stopped, oldest first,
//! while their peak RSS (`VmHWM`: an idle worker keeps the memory of the largest function it
//! compiled) sums to more than `FV_SERVE_RETIRE_MB`. A run that
//! exceeds the time limit kills its worker ([`Run::TimedOut`], as a process killed by the
//! watchdog); a worker that dies during a run gives the run's output so far and the worker's
//! exit status, as the process would have; either way the next run starts a new worker.
//! `FV_BACKEND_SERVE=0` turns the workers off (one process per function).

use crate::pipeline::Run;
use std::ffi::OsString;
use std::io::{Read, Write};
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, ExitStatus, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::sync::Mutex;
use std::time::{Duration, Instant};

/// The line a worker writes on stdout once it reads requests.
const READY: &[u8] = b"\x1eFV-SERVE-READY\n";
/// The start of the line that ends a request's output (followed by the request's nonce).
const END: &str = "\x1eFV-SERVE-END ";
/// How long a new worker may take to write [`READY`] (the process start, under load).
const READY_LIMIT: Duration = Duration::from_secs(120);

/// The idle workers of one program in this process, oldest first.
struct Pool {
    program: PathBuf,
    idle: Vec<Worker>,
}

static POOLS: Mutex<Vec<Pool>> = Mutex::new(Vec::new());

/// `f` on the pool of `program` (created empty).
fn with_pool<T>(program: &Path, f: impl FnOnce(&mut Pool) -> T) -> T {
    let mut pools = POOLS.lock().unwrap_or_else(|e| e.into_inner());
    let i = match pools.iter().position(|p| p.program == program) {
        Some(i) => i,
        None => {
            pools.push(Pool { program: program.to_path_buf(), idle: Vec::new() });
            pools.len() - 1
        }
    };
    f(&mut pools[i])
}

/// The peak resident set size (`VmHWM`) of process `pid`, in KiB.
fn peak_kib(pid: u32) -> Option<u64> {
    let s = std::fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
    s.lines().find_map(|l| l.strip_prefix("VmHWM:"))?.trim().strip_suffix("kB")?.trim().parse().ok()
}

/// A worker after a clean run: idle, then the idle workers of its program are stopped, oldest
/// first, while their peak RSS sums to more than `retire_mb` MiB (a peak that cannot be read
/// counts as over it). One worker over the limit by itself is stopped at once.
fn release(mut w: Worker, retire_mb: u64) {
    let limit = retire_mb.saturating_mul(1024);
    let peak = peak_kib(w.child.id()).unwrap_or(u64::MAX);
    if peak > limit {
        w.kill();
        return;
    }
    let program = w.program.clone();
    let extra: Vec<Worker> = with_pool(&program, |p| {
        let mut peaks: Vec<u64> = p.idle.iter().map(|w| peak_kib(w.child.id()).unwrap_or(u64::MAX)).collect();
        p.idle.push(w);
        peaks.push(peak);
        let mut sum: u128 = peaks.iter().map(|&k| k as u128).sum();
        let mut n = 0;
        while sum > limit as u128 {
            sum -= peaks[n] as u128;
            n += 1;
        }
        p.idle.drain(..n).collect()
    });
    for mut x in extra {
        x.kill();
    }
}

/// The programs that did not start as a worker (a `lean-backend` without `--serve`): every later
/// run of them in this process is a process of its own.
static UNSUPPORTED: Mutex<Vec<PathBuf>> = Mutex::new(Vec::new());
static NEXT: AtomicU64 = AtomicU64::new(0);

/// One pipe of a worker, read by a thread of its own (so that neither pipe can fill up while
/// the other is waited on).
struct Pipe {
    rx: Receiver<Vec<u8>>,
    buf: Vec<u8>,
    eof: bool,
}

enum Got {
    /// The bytes before the marker, and the rest of the marker's line.
    End(Vec<u8>, String),
    Eof,
    TimedOut,
}

impl Pipe {
    fn new(mut r: impl Read + Send + 'static) -> Pipe {
        let (tx, rx) = mpsc::channel();
        std::thread::spawn(move || {
            let mut b = vec![0u8; 1 << 16];
            loop {
                match r.read(&mut b) {
                    Ok(0) | Err(_) => break,
                    Ok(n) => {
                        if tx.send(b[..n].to_vec()).is_err() {
                            break;
                        }
                    }
                }
            }
        });
        Pipe { rx, buf: Vec::new(), eof: false }
    }

    /// Wait for more bytes until `deadline`; `false`: the deadline passed.
    fn fill(&mut self, deadline: Option<Instant>) -> bool {
        let r = match deadline {
            Some(d) => match d.checked_duration_since(Instant::now()) {
                Some(left) => self.rx.recv_timeout(left),
                None => Err(RecvTimeoutError::Timeout),
            },
            None => self.rx.recv().map_err(|_| RecvTimeoutError::Disconnected),
        };
        match r {
            Ok(c) => self.buf.extend_from_slice(&c),
            Err(RecvTimeoutError::Disconnected) => self.eof = true,
            Err(RecvTimeoutError::Timeout) => return false,
        }
        true
    }

    /// Read up to the line that starts with `marker`: the bytes before it and the rest of its
    /// line. Bytes after that line stay in the buffer.
    fn until(&mut self, marker: &[u8], deadline: Option<Instant>) -> Got {
        let mut from = 0;
        loop {
            if let Some(i) = find(&self.buf[from..], marker).map(|i| i + from) {
                let rest = i + marker.len();
                if let Some(j) = self.buf[rest..].iter().position(|&c| c == b'\n') {
                    let tail = String::from_utf8_lossy(&self.buf[rest..rest + j]).into_owned();
                    let after = self.buf.split_off(rest + j + 1);
                    let mut out = std::mem::replace(&mut self.buf, after);
                    out.truncate(i);
                    return Got::End(out, tail);
                }
            } else {
                from = self.buf.len().saturating_sub(marker.len());
            }
            if self.eof {
                return Got::Eof;
            }
            if !self.fill(deadline) {
                return Got::TimedOut;
            }
        }
    }

    /// Read to the end of the pipe; `false`: the deadline passed first.
    fn drain(&mut self, deadline: Option<Instant>) -> bool {
        while !self.eof {
            if !self.fill(deadline) {
                return false;
            }
        }
        true
    }
}

fn find(hay: &[u8], needle: &[u8]) -> Option<usize> {
    hay.windows(needle.len()).position(|w| w == needle)
}

struct Worker {
    program: PathBuf,
    child: Child,
    stdin: ChildStdin,
    out: Pipe,
    err: Pipe,
}

impl Worker {
    /// Start `program --serve` and wait for its [`READY`] line (at most [`READY_LIMIT`], and at
    /// most the run's time limit). `Ok(None)`: it ended, wrote something else first or did not
    /// answer (no `--serve`).
    fn start(program: &Path, limit_secs: u64) -> std::io::Result<Option<Worker>> {
        let mut child = Command::new(program)
            .arg("--serve")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        let stdin = child.stdin.take().expect("piped stdin");
        let out = Pipe::new(child.stdout.take().expect("piped stdout"));
        let err = Pipe::new(child.stderr.take().expect("piped stderr"));
        let mut w = Worker { program: program.to_path_buf(), child, stdin, out, err };
        let limit = if limit_secs > 0 { READY_LIMIT.min(Duration::from_secs(limit_secs)) } else { READY_LIMIT };
        let deadline = Some(Instant::now() + limit);
        while w.out.buf.len() < READY.len() && !w.out.eof {
            if !w.out.fill(deadline) {
                break;
            }
        }
        if w.out.buf.starts_with(READY) {
            w.out.buf.drain(..READY.len());
            return Ok(Some(w));
        }
        w.kill();
        Ok(None)
    }

    fn send(&mut self, req: &str) -> std::io::Result<()> {
        self.stdin.write_all(req.as_bytes())?;
        self.stdin.flush()
    }

    fn kill(&mut self) -> Option<ExitStatus> {
        let _ = self.child.kill();
        self.child.wait().ok()
    }
}

/// The request text of a run (`None`: an argument or value the line protocol cannot carry,
/// not UTF-8 or with a line end).
fn request(nonce: &str, args: &[OsString], env: &[(&str, OsString)]) -> Option<String> {
    let line = |s: &std::ffi::OsStr| s.to_str().filter(|s| !s.contains('\n') && !s.contains('\r')).map(str::to_string);
    let mut r = format!("FV-SERVE {nonce} {} {}\n", env.len(), args.len());
    for (k, v) in env {
        r.push_str(&format!("{k}={}\n", line(v)?));
    }
    for a in args {
        r.push_str(&line(a)?);
        r.push('\n');
    }
    Some(r)
}

/// Run `program args` with the environment overrides `env` in a worker, killed after
/// `limit_secs` seconds of wall time (0: no limit): the [`Run`] the process would give. After
/// the run the worker is kept idle or stopped ([`release`]; `retire_mb`: `FV_SERVE_RETIRE_MB`).
/// `None`: the run cannot go to a worker (workers off, the program has no `--serve`, or an
/// argument the protocol cannot carry); the caller starts a process.
pub fn run(
    program: &Path,
    args: &[OsString],
    env: &[(&str, OsString)],
    limit_secs: u64,
    retire_mb: u64,
) -> Option<std::io::Result<Run>> {
    if UNSUPPORTED.lock().unwrap_or_else(|e| e.into_inner()).iter().any(|u| u == program) {
        return None;
    }
    let nonce = format!("{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed));
    let req = request(&nonce, args, env)?;
    let idle = with_pool(program, |p| p.idle.pop());
    // an idle worker that cannot take the request (it ended meanwhile) is replaced
    let idle = idle.and_then(|mut w| {
        if w.send(&req).is_ok() {
            Some(w)
        } else {
            w.kill();
            None
        }
    });
    let mut w = match idle {
        Some(w) => w,
        None => {
            let mut w = match Worker::start(program, limit_secs) {
                Ok(Some(w)) => w,
                Ok(None) => {
                    UNSUPPORTED.lock().unwrap_or_else(|e| e.into_inner()).push(program.to_path_buf());
                    return None;
                }
                Err(e) => return Some(Err(e)),
            };
            if let Err(e) = w.send(&req) {
                w.kill();
                return Some(Err(e));
            }
            w
        }
    };
    let deadline = (limit_secs > 0).then(|| Instant::now() + Duration::from_secs(limit_secs));
    let marker = format!("{END}{nonce}");
    let err = w.err.until(marker.as_bytes(), deadline);
    let out = match &err {
        Got::End(..) => w.out.until(marker.as_bytes(), deadline),
        Got::Eof => Got::Eof,
        Got::TimedOut => Got::TimedOut,
    };
    match (err, out) {
        (Got::End(stderr, rc), Got::End(stdout, rest)) => {
            let rc: Option<u32> = rc.trim().parse().ok();
            let clean = rest.is_empty() && w.out.buf.is_empty() && w.err.buf.is_empty();
            match rc {
                Some(rc) if clean => {
                    release(w, retire_mb);
                    Some(Ok(Run::Done(Output { status: ExitStatus::from_raw(((rc & 0xff) as i32) << 8), stdout, stderr })))
                }
                _ => {
                    w.kill();
                    Some(Err(std::io::Error::other(format!("lean-backend --serve: malformed end of request {nonce}"))))
                }
            }
        }
        (Got::TimedOut, _) | (_, Got::TimedOut) => {
            w.kill();
            Some(Ok(Run::TimedOut))
        }
        // the worker ended during the run: its output since the request, its exit status
        _ => {
            if !(w.err.drain(deadline) && w.out.drain(deadline)) {
                w.kill();
                return Some(Ok(Run::TimedOut));
            }
            let status = match w.child.wait() {
                Ok(s) => s,
                Err(e) => return Some(Err(e)),
            };
            let (stdout, stderr) = (std::mem::take(&mut w.out.buf), std::mem::take(&mut w.err.buf));
            Some(Ok(Run::Done(Output { status, stdout, stderr })))
        }
    }
}

/// Stop the idle workers of this process (after its objects are processed: they would hold
/// their memory while the process links).
pub fn shutdown() {
    stop(|_| true);
}

fn stop(which: impl Fn(&Path) -> bool) {
    let ws: Vec<Worker> = {
        let mut pools = POOLS.lock().unwrap_or_else(|e| e.into_inner());
        pools.iter_mut().filter(|p| which(&p.program)).flat_map(|p| std::mem::take(&mut p.idle)).collect()
    };
    for mut w in ws {
        w.kill();
    }
}

/// The idle workers of `program` (tests).
#[cfg(test)]
fn idle_count(program: &Path) -> usize {
    with_pool(program, |p| p.idle.len())
}

/// Write the executable script `path` (tests). A process another test thread forks while the
/// file is open for writing holds the write descriptor until it execs, and an exec of the file
/// meanwhile fails with ETXTBSY: the file is written under another name, renamed into place,
/// and started (and killed) until an exec succeeds, after which no write descriptor is left.
#[cfg(test)]
pub(crate) fn write_exe(path: &Path, text: &str) {
    use std::os::unix::fs::PermissionsExt;
    let tmp = path.with_extension("tmp");
    std::fs::write(&tmp, text).unwrap();
    std::fs::set_permissions(&tmp, std::fs::Permissions::from_mode(0o755)).unwrap();
    std::fs::rename(&tmp, path).unwrap();
    loop {
        match Command::new(path).stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null()).spawn() {
            Ok(mut c) => {
                let _ = c.kill();
                let _ = c.wait();
                return;
            }
            Err(e) if e.raw_os_error() == Some(26) => std::thread::sleep(Duration::from_millis(5)),
            Err(e) => panic!("{}: {e}", path.display()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    /// A stub worker in sh: per request, the arguments decide the run (`sleep`: hang; `crash`:
    /// print and die of SIGABRT; `out S`: print S to stdout; otherwise print the arguments and
    /// the overrides to stderr and exit with the first argument's number).
    const STUB: &str = r#"#!/bin/bash
[ "$1" = --serve ] || { echo "usage" >&2; exit 2; }
printf '\036FV-SERVE-READY\n'
while read -r tag nonce ne na; do
  env=(); args=()
  for ((i = 0; i < ne; i++)); do read -r l; env+=("$l"); done
  for ((i = 0; i < na; i++)); do read -r l; args+=("$l"); done
  case "${args[0]}" in
    sleep) sleep 30 ;;
    nap) sleep 0.5; rc=0 ;;
    crash) echo "partial" >&2; kill -ABRT $$ ;;
    out) printf '%s' "${args[1]}"; rc=0 ;;
    *) echo "pid=$$ args=${args[*]} env=${env[*]}" >&2; rc=${args[0]} ;;
  esac
  printf '\036FV-SERVE-END %s\n' "$nonce"
  printf '\036FV-SERVE-END %s %s\n' "$nonce" "$rc" >&2
done
"#;

    fn stub(name: &str, text: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("cargo-fv-serve-{}-{name}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let p = dir.join("lean-backend");
        write_exe(&p, text);
        p
    }

    fn args(a: &[&str]) -> Vec<OsString> {
        a.iter().map(OsString::from).collect()
    }

    fn done(r: Option<std::io::Result<Run>>) -> Output {
        match r {
            Some(Ok(Run::Done(o))) => o,
            Some(Ok(Run::TimedOut)) => panic!("timed out"),
            Some(Err(e)) => panic!("error {e}"),
            None => panic!("not served"),
        }
    }

    fn pid_of(o: &Output) -> String {
        let e = String::from_utf8_lossy(&o.stderr);
        e.split_whitespace().find_map(|w| w.strip_prefix("pid=")).unwrap().to_string()
    }

    /// Each run gets its own output and exit status, in order, from one reused worker; a time
    /// limit kills the worker and the next run gets a new one; a worker that dies gives the
    /// run's output so far and its signal, as a process would.
    #[test]
    fn runs_reuse_a_worker_and_recover_from_timeout_and_crash() {
        let p = stub("main", STUB);
        let a = done(run(&p, &args(&["3", "x y"]), &[("FV_RA_OUT", "/tmp/r.json".into())], 30, 1024));
        assert_eq!(a.status.code(), Some(3));
        assert!(String::from_utf8_lossy(&a.stderr).ends_with("args=3 x y env=FV_RA_OUT=/tmp/r.json\n"));
        assert!(a.stdout.is_empty());
        let b = done(run(&p, &args(&["0"]), &[], 30, 1024));
        assert!(b.status.success());
        assert_eq!(pid_of(&a), pid_of(&b), "the worker is reused");
        let o = done(run(&p, &args(&["out", "no newline"]), &[], 30, 1024));
        assert_eq!(o.stdout, b"no newline");
        assert!(o.stderr.is_empty());

        let t = Instant::now();
        assert!(matches!(run(&p, &args(&["sleep"]), &[], 1, 1024), Some(Ok(Run::TimedOut))));
        assert!(t.elapsed().as_secs() < 10, "killed after {:?}", t.elapsed());
        let c = done(run(&p, &args(&["1"]), &[], 30, 1024));
        assert_eq!(c.status.code(), Some(1));
        assert_ne!(pid_of(&b), pid_of(&c), "a new worker after the time limit");

        let d = done(run(&p, &args(&["crash"]), &[], 30, 1024));
        assert_eq!(d.status.signal(), Some(6));
        assert_eq!(d.stderr, b"partial\n");
        let e = done(run(&p, &args(&["0"]), &[], 30, 1024));
        assert!(e.status.success());
        assert_ne!(pid_of(&c), pid_of(&e), "a new worker after the crash");
        stop(|w| w == p);
        fs::remove_dir_all(p.parent().unwrap()).unwrap();
    }

    /// Runs from several threads at once each get their own result, from at most one worker per
    /// thread (none is stopped under the memory limit).
    #[test]
    fn parallel_runs_keep_their_results() {
        let p = stub("par", STUB);
        let pids = Mutex::new(std::collections::BTreeSet::new());
        std::thread::scope(|s| {
            for t in 0..4 {
                let (p, pids) = (&p, &pids);
                s.spawn(move || {
                    for k in 0..20u32 {
                        let rc = (t * 20 + k) % 200;
                        let o = done(run(p, &args(&[&rc.to_string(), &format!("t{t} k{k}")]), &[], 30, 1024));
                        assert_eq!(o.status.code(), Some(rc as i32));
                        assert!(String::from_utf8_lossy(&o.stderr).contains(&format!("args={rc} t{t} k{k} ")));
                        pids.lock().unwrap().insert(pid_of(&o));
                    }
                });
            }
        });
        let n = pids.lock().unwrap().len();
        assert!(n <= 4, "{n} workers for 4 threads");
        assert!(done(run(&p, &args(&["0"]), &[], 30, 1024)).status.success());
        assert_eq!(idle_count(&p), n, "every worker idle under the limit");
        stop(|w| w == p);
        fs::remove_dir_all(p.parent().unwrap()).unwrap();
    }

    /// A worker whose peak RSS (`VmHWM`) is over the retire limit is stopped after its run (the
    /// next run starts a new one); under the limit it is kept; idle workers whose peaks sum to
    /// more than the limit are stopped, oldest first.
    #[test]
    fn workers_over_the_retire_limit_are_stopped() {
        let p = stub("retire", STUB);
        let a = done(run(&p, &args(&["0"]), &[], 30, 0));
        assert_eq!(idle_count(&p), 0, "retired");
        let b = done(run(&p, &args(&["0"]), &[], 30, 0));
        assert_ne!(pid_of(&a), pid_of(&b), "a new worker after retirement");
        let c = done(run(&p, &args(&["0"]), &[], 30, 1024));
        assert_eq!(idle_count(&p), 1, "kept under the limit");
        let d = done(run(&p, &args(&["0"]), &[], 30, 1024));
        assert_eq!(pid_of(&c), pid_of(&d));
        // a limit one worker's peak fits in, two do not
        let one = peak_kib(pid_of(&d).parse().unwrap()).unwrap();
        let limit = (one * 3 / 2).div_ceil(1024);
        assert!(limit * 1024 < 2 * one, "peak {one} KiB too small for the test");
        let nap = |p: &Path, l: u64| {
            std::thread::scope(|s| {
                for _ in 0..2 {
                    s.spawn(move || assert!(done(run(p, &args(&["nap"]), &[], 30, l)).status.success()));
                }
            })
        };
        nap(&p, 1024);
        assert_eq!(idle_count(&p), 2, "both kept under 1 GiB");
        nap(&p, limit);
        assert_eq!(idle_count(&p), 1, "the older one stopped over {limit} MiB");
        stop(|w| w == p);
        fs::remove_dir_all(p.parent().unwrap()).unwrap();
    }

    /// An argument with a line end cannot be sent, and a program without `--serve` does not
    /// start as a worker: the caller runs a process.
    #[test]
    fn unservable_runs_are_left_to_processes() {
        let p = stub("nl", STUB);
        assert!(run(&p, &args(&["a\nb"]), &[], 30, 1024).is_none());
        fs::remove_dir_all(p.parent().unwrap()).unwrap();
        let q = stub("old", "#!/bin/sh\necho usage >&2\nexit 2\n");
        assert!(run(&q, &args(&["0"]), &[], 30, 1024).is_none());
        assert!(run(&q, &args(&["0"]), &[], 30, 1024).is_none());
        fs::remove_dir_all(q.parent().unwrap()).unwrap();
    }
}
