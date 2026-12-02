#!/usr/bin/env bash
# Run from any directory. Requires clang, rust-lld, nm, jq, and AArch64 user QEMU.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
export OMP_NUM_THREADS=2 OMP_THREAD_LIMIT=2 LEAN_NUM_THREADS=2 FV_MEMCAP=12G
lean_run() { bash scripts/memcap.sh lake env lean --run "$@"; }

cat > "$d/copy.clif" <<'CLIF'
target aarch64
function %copy(i64, i64) {
    ss0 = explicit_slot 16
    fn0 = %copy_shim(i64) system_v
block0(v0: i64, v1: i64):
    v2 = load.i8x16 v0
    v3 = stack_addr.i64 ss0
    store v2, v3
    call fn0(v3)
    v4 = load.i8x16 v3
    store v4, v1
    return
}

function %copy_shim(i64) system_v {
block0(v0: i64):
    v1 = load.i8 v0
    store v1, v0
    return
}
CLIF
lean_run FVTest/Backend/Main.lean "$d/copy.clif" "$d/copy.s" --regalloc spill 2>&1 | tee "$d/backend.log"
grep -F 'verified by E2E.backend_correct_retype_legal_pass_wide_semantic_return_pins' "$d/backend.log"
awk '/^function %copy_shim/ {exit} {print}' "$d/copy.clif" > "$d/copy-original.clif"
lean_run FVTest/Backend/Main.lean "$d/copy-original.clif" "$d/copy-original.s" --regalloc spill \
  --midval-opt "$d/copy-original.clif" > "$d/original.log" 2>&1
grep -F 'midval: rejected (checked vector retyping is composed only with the original dump)' "$d/original.log"
grep -F 'verified by E2E.backend_correct_retype_legal_pass_wide_semantic_return_pins' "$d/original.log"
# LinkSpec leaves one word after each function for its synthetic return address.
awk '/^[[:space:]]*\.globl copy_shim$/ {print " nop"} {print} END {print " nop"}' \
  "$d/copy.s" > "$d/region.s"
cat > "$d/start.c" <<'C'
extern void copy(const void *, void *);
static const unsigned char src[16] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15};
static unsigned char dst[18] = { [0] = 91, [17] = 83 };
/* Preserve the initial argc before entering a normal C function. */
__asm__(".text\n.global _start\n_start:\nldr x0, [sp]\nb witness_start\n");
static long syscall6(long id, long a, long b, long c, long d, long e, long f) {
    register long x0 __asm__("x0") = a;
    register long x1 __asm__("x1") = b;
    register long x2 __asm__("x2") = c;
    register long x3 __asm__("x3") = d;
    register long x4 __asm__("x4") = e;
    register long x5 __asm__("x5") = f;
    register long x8 __asm__("x8") = id;
    __asm__ volatile("svc #0" : "+r"(x0) : "r"(x1), "r"(x2), "r"(x3), "r"(x4), "r"(x5), "r"(x8) : "memory");
    return x0;
}
static __attribute__((noreturn)) void exit_witness(long status) {
    syscall6(93, status, 0, 0, 0, 0, 0);
    __builtin_unreachable();
}
void witness_start(unsigned long argc) {
    if (argc > 1) {
        long p = syscall6(222, 0, 131072, 3, 0x22, -1, 0); /* anonymous private mmap */
        if (p < 0 || syscall6(226, p + 65536, 65536, 0, 0, 0, 0) != 0) exit_witness(125);
        copy((void *)(p + 65536 - 8), dst + 1);
        exit_witness(124); /* the second half-load must not return */
    }
    copy(src, dst + 1);
    unsigned long rc = dst[0] != 91 || dst[17] != 83;
    for (int i = 0; i < 16; ++i) rc |= src[i] != dst[i + 1];
    exit_witness(rc);
}
C
clang=${CLANG:-clang}
"$clang" --target=aarch64-linux-gnu -O2 -ffreestanding -fno-builtin -fno-stack-protector \
  -c "$d/start.c" -o "$d/start.o"
"$clang" --target=aarch64-linux-gnu -c "$d/region.s" -o "$d/copy.o"
rust-lld -flavor gnu -m aarch64elf -static -e _start "$d/start.o" "$d/copy.o" -o "$d/copy.elf"

symbol() { local hex; hex=$(nm "$d/copy.elf" | awk -v name="$1" '$3 == name {print $1}'); printf '%d' "0x$hex"; }
awk '/^function %copy_shim/ {exit} {sub(/function %copy/, "function u0:0");
  if ($0 ~ /fn0 = %copy_shim/) {print "    sig0 = (i64) system_v"; print "    fn0 = u0:1 sig0"} else print}' \
  "$d/copy.clif" > "$d/copy.dump.clif"
awk '/^target/ {print} /^function %copy_shim/ {body=1; sub(/%copy_shim/, "u0:1")} body {print}' \
  "$d/copy.clif" > "$d/shim.dump.clif"
for dump in "$d/copy.dump.clif" "$d/shim.dump.clif"; do
  printf '; clifv-extnames 1\n; decl u0:0 func export "copy"\n; decl u0:1 func export "copy_shim"\n; end clifv-extnames\n' >> "$dump"
done
printf '[]\n' > "$d/spill.json"
touch "$d/data.clif"
jq -n --arg d "$d" --argjson entry "$(symbol _start)" --argjson copy "$(symbol copy)" \
  --argjson shim "$(symbol copy_shim)" '
  {format:"clifv-frontend-bundle", version:2, exe:($d+"/copy.elf"),
   units:[{tag:"copy", functions:[
     {name:"copy", dump:($d+"/copy.dump.clif"), ra:($d+"/spill.json")},
     {name:"copy_shim", dump:($d+"/shim.dump.clif"), ra:($d+"/spill.json")}],
     data:($d+"/data.clif"), locals:[], names:{}, local_addrs:[]}],
   symbols:[["_start",$entry]], markers:[["copy",$copy],["copy_shim",$shim]], skipped:[]}' > "$d/bundle.json"
lean_run FVTest/Link/LeanLinkMain.lean "$d" --verified | tee "$d/link.log"
grep -F 'the original bundle through checked vector retyping: Link.SemanticCompilerWith.attemptT_correct_sourceVec128' "$d/link.log"
"${CLIF_NATIVE_QEMU:-qemu-aarch64}" "$d/copy.elf"
printf '%s\n' 'Verified AArch64 ELF copied bytes 00..0f without modifying either adjacent byte.'
qemu=${CLIF_NATIVE_QEMU:-qemu-aarch64}
status=0
(ulimit -c 0; "$qemu" "$d/copy.elf" guard-page) || status=$?
if [[ $status != 139 ]]; then
  printf 'Expected a guest segmentation fault for the boundary-crossing load, got %s.\n' "$status" >&2
  exit 1
fi
printf '%s\n' 'Verified ELF faulted on the tested boundary-crossing load (runtime witness only).'

cat > "$d/escape.clif" <<'CLIF'
target aarch64
function %escape(i64) -> i8x16 {
block0(v0: i64):
    v1 = load.i8x16 v0
    return v1
}
CLIF
if lean_run FVTest/Backend/Main.lean "$d/escape.clif" "$d/escape.s" --regalloc spill \
    > "$d/escape.log" 2>&1; then
  if grep -F 'compiled, verified by' "$d/escape.log"; then
    echo 'Escaping vector was verified by the backend.' >&2
    exit 1
  fi
fi
grep -Ei 'escape.*unsupported' "$d/escape.log"
