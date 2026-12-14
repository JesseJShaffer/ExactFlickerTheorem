#!/usr/bin/env python3
"""PG6 predetermined population and capacity forecasts, isolated per physical scale.
No destination primality oracle. Exact finite source bank, set ranks and cuts.
Write each successful forecast immediately; resource stops remain unresolved.
"""
from pathlib import Path
from math import isqrt
import argparse, hashlib, json, subprocess, tempfile
D=Path(__file__).resolve().parent
SCALES=(1000,5000,10000,25000,50000,100000,104300,112707,262144,518400,1000000,2000000,5000000,10000000)
def write(p,o):p.write_text(json.dumps(o,indent=2,sort_keys=True)+'\n')
def hsh(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(exe,case_rows,timeout):
    B=max(r[2] for r in case_rows);args=f'{B} {len(case_rows)}\n'+''.join(' '.join(map(str,r))+'\n' for r in case_rows)
    out=subprocess.run([str(exe)],input=args,text=True,capture_output=True,timeout=timeout,check=True)
    return json.loads(out.stdout)
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--lane',choices=['scales','nested','matched','controls','local_frames'],required=True);p.add_argument('--out',type=Path,required=True);p.add_argument('--timeout',type=int,default=120);p.add_argument('--max-N',type=int,default=10_000_000);a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'rank';subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra','-Werror',str(D/'37_grouped_species_rank.cpp'),'-o',str(exe)],check=True)
        groups=[]
        if a.lane=='scales':
            for N in SCALES:
                if N>a.max_N:continue
                T=N*(N+1);h=2*isqrt(N);z=4*isqrt(N)+1
                groups.append((f'N{N}',[(f'N{N}',T-h,T+h,z,'ordinal_one_delta'),(f'N{N}_exact_clip',T-h,T+h,z,'clip')]))
        elif a.lane=='nested':
            N=1_000_000;T=N*(N+1);z=4001
            # Independent physical windows at one source scale, same head.
            for h in (64,125,250,500,1000,1500,2000,3000,4000):
                groups.append((f'h{h}',[(f'h{h}',T-h,T+h,z,'ordinal_one_delta'),(f'h{h}_exact',T-h,T+h,z,'clip')]))
        elif a.lane=='matched':
            N=1_000_000;T=N*(N+1);z=4001;h=2000
            # Freeze upper-cap forecasts separately, before exact species comparison.
            groups=[('matched_ordinal', [('matched_ordinal',T-h,T+h,z,'ordinal')]),('matched_phase_relax',[('matched_phase_relax',T-h,T+h,z,'ordinal_relax')]),('matched_prefix',[('matched_prefix',T-h,T+h,z,'prefix')]),('matched_clipped',[('matched_clipped',T-h,T+h,z,'clip')])]
        elif a.lane=='local_frames':
            # Not a replay of PG5's 128-frame band. Predetermined overlapping
            # variable windows and an aggregate whole-band rank comparison only.
            A=1680;l=1024;u=1151;L=A*l;U=A*(u+1)-1;T=(L+U)//2
            # Core fully inside a wave centered at T; smaller widths independent.
            rows=[]
            for h in (64,128,256,512,840):
                z=max(4*isqrt(isqrt(T+h))+1,h+1,43)
                rows.append((f'core{h}',T-h,T+h,z,'ordinal_one'))
                rows.append((f'core{h}_exact',T-h,T+h,z,'clip'))
            # Full band for aggregate rank and nonlocality control, no per-frame scan.
            rows.append(('whole_128_frame_band',L,U,isqrt(isqrt(U)),'clip_prefix'))
            groups=[('local_variable_windows',rows)]
        else:
            # Small exact counts and species guard checks (no target label query).
            groups=[]
            for B in (400,1000,10000,100000):
                z=isqrt(isqrt(B));z=max(z,3)
                rows=[]
                for d in (1,2,7,17,31,127):
                    L=max(z+1,B-d+1)
                    for mode in ('prefix','delta','clip_prefix','clip'):
                        rows.append((f'{B}_{d}_{mode}',L,B,z,mode))
                groups.append((f'controls{B}',rows))
        summary=[]
        for name,rows in groups:
            try:
                result=run(exe,rows,a.timeout);result['source_sha256']=hsh(D/'37_grouped_species_rank.cpp');result['scheduled_input']=rows
                path=a.out/(name+'_FORECAST.json');write(path,result);summary.append({'name':name,'status':'COMPLETE','sha256':hsh(path),'result':[{'id':c['id'],'rank_or_floor':c.get('prime_rank',c.get('prime_floor')),'rough_rank':c['rough_rank'],'cap':c.get('composite_cap',c.get('best_cap'))} for c in result['cases']]})
                print(name,summary[-1]['result'],flush=True)
            except (subprocess.TimeoutExpired,subprocess.CalledProcessError) as e:
                summary.append({'name':name,'status':'UNRESOLVED_RESOURCE_OR_EXECUTION','error':str(e)[:300]});print(name,summary[-1]['status'],flush=True)
            write(a.out/'RUN_INDEX.json',{'lane':a.lane,'configured_max_N':a.max_N,'timeout_per_process':a.timeout,'runs':summary})
if __name__=='__main__':main()
