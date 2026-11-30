#!/usr/bin/env python3
"""Opt-in allocator-numbering experiment; never changes compiler defaults.

The saved Stock schedule is a candidate model, not a captured stock allocator.
Physical allocations returned by the oracle remain checked by the original Lean pipeline.
"""
import argparse,copy,hashlib,importlib.util,json,os,pathlib,re,shlex,subprocess,sys

def digest(x):return hashlib.sha256(json.dumps(x,sort_keys=True,separators=(',',':')).encode()).hexdigest()

def load_comparison():
 spec=importlib.util.spec_from_file_location('comparison',pathlib.Path(__file__).with_name('stock-compiler-compare.py'))
 stock=importlib.util.module_from_spec(spec);spec.loader.exec_module(stock)
 return stock

def compile_settings(stock,backend,source,dest,env,variant=None):
 input_path=source/'input.clif';settings=source/'stock-config.json'
 request=json.loads(settings.read_text())
 if not isinstance(request,dict) or 'input_sha256' not in request:
  raise ValueError(f'invalid settings request: {settings}')
 if variant is not None and request!=stock.request_for(variant,input_path.read_bytes()):
  raise ValueError(f'settings request does not match the archived variant: {settings}')
 dest.mkdir()
 receipt_path=dest/'settings-receipt.json'
 proc=subprocess.run([str(backend),str(input_path),str(dest/'program.o'),'--settings',str(settings),
                      '--settings-receipt',str(receipt_path),'--dump',str(dest/'dump')],
                     env=env,capture_output=True,text=True)
 (dest/'lean.stderr').write_text(proc.stderr)
 try:receipt=json.loads(receipt_path.read_text())
 except (OSError,ValueError):return proc.returncode,{},'missing or invalid settings receipt'
 if not isinstance(receipt,dict):return proc.returncode,{},'invalid settings receipt'
 error=stock.verify_receipt(request,receipt,input_path.read_bytes())
 if error is None and receipt.get('configuration_accepted') is not True:
  error='invalid settings acceptance verdict'
 if error is None and receipt.get('mode')!='proved':
  error='settings receipt is not from proved mode'
 functions=stock.proved_functions(receipt)
 if error is None and functions is None:error='invalid per-function settings verdicts'
 if error is None and proc.returncode!=0:error=f'compiler exited with {proc.returncode}'
 return proc.returncode,functions or {},error

def function_error(functions,name):
 verdict=functions.get(name.removeprefix('%'))
 if verdict is None:return 'missing per-function settings verdict'
 if 'setting_rejection' in verdict:return verdict['setting_rejection'] or 'unsupported setting'
 if verdict.get('compiled') is not True:return verdict.get('unsupported') or 'function was not compiled'
 if verdict.get('backend_correct') is not True:
  return verdict.get('unverified') or verdict.get('unvalidated') or 'function is not covered by backend_correct'

def reg(s):return int(re.search(r'vreg (\d+)',s)[1])
def write(p,x):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2)+'\n')
def remap(f,m):
 n=len(f['vregs']);assert set(m)==set(range(n));assert len(set(m.values()))==n and all(type(x)==int and x>=0 for x in m.values())
 g=copy.deepcopy(f);classes=['i']*(max(m.values(),default=-1)+1)
 for old,new in m.items():classes[new]=f['vregs'][old]
 g['vregs']=''.join(classes)
 for b in g['blocks']:b['params']=[m[v] for v in b['params']]
 for i in g['insts']:
  for o in i['ops']:o['v']=m[o['v']]
  if 'args' in i:i['args']=[[m[v] for v in args] for args in i['args']]
 return g

def shape_map(old,new):
 mapping={};inverse={}
 def bind(a,b):
  if old['vregs'][a]!=new['vregs'][b] or mapping.get(a,b)!=b or inverse.get(b,a)!=a:raise ValueError('alias/class relation differs')
  mapping[a]=b;inverse[b]=a
 def visit(a,b):
  if isinstance(a,dict):
   if set(a)!=set(b):raise ValueError('allocator fields differ')
   for k in a:
    if k=='v':bind(a[k],b[k])
    elif k in ('params','args'):
     def refs(x,y):
      if len(x)!=len(y):raise ValueError('argument counts differ')
      for i,j in zip(x,y):
       if isinstance(i,list):refs(i,j)
       else:bind(i,j)
     refs(a[k],b[k])
    elif k!='vregs':visit(a[k],b[k])
  elif isinstance(a,list):
   if len(a)!=len(b):raise ValueError('instruction/operand counts differ')
   for x,y in zip(a,b):visit(x,y)
  elif a!=b:raise ValueError('instruction order/constraints/preferences differ')
 visit(old,new)
 nxt=len(new['vregs'])
 for v in range(len(old['vregs'])):
  if v not in mapping:mapping[v]=nxt;nxt+=1
 return mapping

def dense_map(old,trace):
 mapping={reg(x['reg']):reg(next(y['reg'] for y in trace['stock_schedule']['value_regs'] if y['value']==x['value'])) for x in trace['value_regs']}
 boundary=trace['initial_next_vreg'];base=trace['stock_schedule']['initial_next_vreg']
 for v in range(boundary,len(old['vregs'])):mapping[v]=base+v-boundary
 nxt=max(mapping.values(),default=191)+1
 for v in range(len(old['vregs'])):
  if v not in mapping:mapping[v]=nxt;nxt+=1
 return mapping

def reverse_map(f):
 source=set(v for b in f['blocks'] for v in b['params'])
 source.update(o['v'] for o in f['insts'][0]['ops'] if o['k']=='def')
 defs=[o['v'] for i in f['insts'] for o in i['ops'] if o['k']=='def' and o['v'] not in source]
 boundary=min(defs,default=len(f['vregs']))
 return {v:(v if v<boundary else boundary+len(f['vregs'])-1-v) for v in range(len(f['vregs']))}

def oracle():
 p=pathlib.Path(sys.argv[2]);request=json.loads(p.read_text());maps=json.loads(pathlib.Path(os.environ['ALIGNMENT_MAP']).read_text()) if os.environ.get('ALIGNMENT_MAP') else {}
 traces={}
 if os.environ.get('ALIGNMENT_TRACE_JSON'):
  traces={x['name'].lstrip('%'):x['lowering'] for x in json.loads(pathlib.Path(os.environ['ALIGNMENT_TRACE_JSON']).read_text()).get('functions',[]) if x.get('status')=='lowered'}
 for f in request['functions']:
  entry=maps.get(f['name'])
  if os.environ.get('ALIGNMENT_MODE')=='reverse_temps':entry={'input_sha256':digest(f),'mapping':reverse_map(f)}
  if os.environ.get('ALIGNMENT_MODE')=='schedule':
   try:entry={'input_sha256':digest(f),'mapping':shape_map(f,traces[f['name']]['stock_schedule']['allocator_input'])}
   except (KeyError,ValueError,IndexError,AssertionError):entry=None
  if entry:
   assert digest(f)==entry['input_sha256'],'request differs from measured baseline'
   f.update(remap(f,{int(k):v for k,v in entry['mapping'].items()}))
 out=subprocess.run([os.environ['ALIGNMENT_ORACLE']],input=json.dumps(request),text=True,capture_output=True)
 sys.stdout.write(out.stdout);sys.stderr.write(out.stderr);return out.returncode

def main():
 a=argparse.ArgumentParser();a.add_argument('--evidence',type=pathlib.Path,required=True);a.add_argument('--comparison',type=pathlib.Path,required=True);a.add_argument('--backend',type=pathlib.Path,required=True);a.add_argument('--tracer',type=pathlib.Path,required=True);a.add_argument('--oracle',type=pathlib.Path,required=True);a.add_argument('--output',type=pathlib.Path,required=True);args=a.parse_args();args.output=args.output.resolve()
 stock=load_comparison()
 classified=json.loads((args.evidence/'classification.json').read_text());manifest=json.loads((args.evidence/'manifest.json').read_text());numbers={x['number'] for x in classified['cases'] if x['primary']=='register_assignment'};rows=[]
 wrapper=args.output/'oracle';wrapper.parent.mkdir(parents=True,exist_ok=True);wrapper.write_text('#!/bin/sh\nexec '+shlex.quote(sys.executable)+' '+shlex.quote(str(pathlib.Path(__file__).resolve()))+' --oracle "$@"\n');wrapper.chmod(0o755)
 for e in manifest['selected']:
  if e['number'] not in numbers:continue
  data=json.loads((args.evidence/e['evidence']).read_text());folder=args.output/f"{e['number']:02}";folder.mkdir(exist_ok=True);group=(args.comparison/data['artifact_paths']['lean']).parent.parent.parent
  for fn in ['input.clif','stock-config.json']:(folder/fn).write_bytes((group/fn).read_bytes())
  def compile(mode,oracle_bin,extra=None):
   dest=folder/mode
   env={**os.environ,'LEAN_REGALLOC':str(oracle_bin),'LEAN_REGALLOC_KEEP':str(dest/'allocator-request.json'),**(extra or {})}
   exit_code,functions,error=compile_settings(stock,args.backend,folder,dest,env)
   error=error or function_error(functions,e['function'])
   p=dest/'dump'/(e['function'].lstrip('%')+'.bin')
   if error is None and not p.is_file():error='proved function artifact is missing'
   code=p.read_bytes().hex() if error is None else None
   return {'exit':exit_code,'produced':code is not None,'code_exact':code is not None and code==data['stock_code_hex'],
           'baseline_equal':code is not None and code==data['lean_code_hex'],'error':error}
  row={'number':e['number'],'test':e['test'],'function':e['function'],'baseline':compile('baseline',args.oracle),'variants':{}}
  if row['baseline']['error'] is not None:
   rows.append(row);write(args.output/'results.json',{'schema':1,'scope':'numbering-only; original compiler/checkers; stock schedule is candidate model','rows':rows})
   print(e['number'],row['baseline']['error'],flush=True);continue
  subprocess.run([str(args.tracer),str(folder/'input.clif'),str(folder/'trace.json'),'--stock-schedule'],check=True,capture_output=True)
  traced=json.loads((folder/'trace.json').read_text());traces={x['name'].lstrip('%'):x['lowering'] for x in traced['functions'] if x['status']=='lowered'};request=json.loads((folder/'baseline'/'allocator-request.json').read_text())
  for mode,make in [('dense',lambda f,t:dense_map(f,t)),('schedule',lambda f,t:shape_map(f,t['stock_schedule']['allocator_input'])),('reverse_temps',lambda f,t:reverse_map(f))]:
   maps={};errors={}
   for f in request['functions']:
    try:
     t=traces[f['name']];m=make(f,t);remap(f,m);maps[f['name']]={'input_sha256':digest(f),'mapping':m}
    except (ValueError,KeyError,StopIteration,AssertionError,IndexError) as exc:errors[f['name']]=str(exc) or type(exc).__name__
   write(folder/(mode+'-maps.json'),maps)
   row['variants'][mode]={**compile(mode,wrapper,{'ALIGNMENT_MAP':str(folder/(mode+'-maps.json')),'ALIGNMENT_ORACLE':str(args.oracle)}),'mapping_applied':e['function'].lstrip('%') in maps,'mapping_errors':errors}
  rows.append(row);print(e['number'],{k:v['code_exact'] for k,v in row['variants'].items()},flush=True);write(args.output/'results.json',{'schema':1,'scope':'numbering-only; original compiler/checkers; stock schedule is candidate model','rows':rows})
 if len(rows)!=33:raise RuntimeError('expected33 focused cases')
 print('SUMMARY',json.dumps({mode:sum(r['variants'].get(mode,{}).get('code_exact',False) for r in rows) for mode in ['dense','schedule','reverse_temps']}))
if __name__=='__main__':sys.exit(oracle() if len(sys.argv)>1 and sys.argv[1]=='--oracle' else main())
