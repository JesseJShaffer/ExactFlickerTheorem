#!/usr/bin/env python3
from pathlib import Path
from math import isqrt
import subprocess,json,hashlib,argparse,tempfile
D=Path(__file__).resolve().parent
p=argparse.ArgumentParser();p.add_argument('--out',type=Path,default=D/'forecasts/adaptive');p.add_argument('--timeout',type=int,default=90);p.add_argument('--scales',nargs='+',type=int,default=[1000000,2000000,5000000,10000000]);p.add_argument('--theta',nargs='+',type=int,default=[43,61,79,97,127]);a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
def wr(p,x):p.write_text(json.dumps(x,sort_keys=True,indent=2)+'\n')
with tempfile.TemporaryDirectory() as td:
 exe=Path(td)/'rank';subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra','-Werror',str(D/'39_adaptive_ordinal.cpp'),'-o',str(exe)],check=True);R=[]
 for N in a.scales:
  T=N*(N+1);h=2*isqrt(N);z=4*isqrt(N)+1
  for th in a.theta:
   row=[f'N{N}_theta{th}',T-h,T+h,z,th,4];inp=f'{T+h} 1\n'+ ' '.join(map(str,row))+'\n'
   name=f'N{N}_theta{th}'
   try:
    r=json.loads(subprocess.run([str(exe)],input=inp,text=True,capture_output=True,check=True,timeout=a.timeout).stdout);r['scheduled_input']=[row];r['source_sha256']=hashlib.sha256((D/'39_adaptive_ordinal.cpp').read_bytes()).hexdigest();f=a.out/(name+'_FORECAST.json');wr(f,r);c=r['cases'][0];R.append({'name':name,'status':'COMPLETE','cap':c['raw_coarse_cap'],'floor':c['prime_floor'],'sha256':hashlib.sha256(f.read_bytes()).hexdigest()});print(name,c['raw_coarse_cap'],c['prime_floor'],flush=True)
   except (subprocess.TimeoutExpired,subprocess.CalledProcessError) as e:R.append({'name':name,'status':'UNRESOLVED_RESOURCE_OR_EXECUTION','detail':str(e)[:150]});print(name,R[-1]['status'],flush=True)
   wr(a.out/'RUN_INDEX.json',{'scales':a.scales,'theta_schedule':a.theta,'timeout':a.timeout,'results':R})
