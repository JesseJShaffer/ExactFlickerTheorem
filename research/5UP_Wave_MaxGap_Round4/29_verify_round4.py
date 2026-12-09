#!/usr/bin/env python3
"""Independent post-open row containment and forecast custody checks.
Optional representative replay uses exact supplied settings and checks bytes.
"""
from pathlib import Path
from collections import Counter
from importlib.util import spec_from_file_location,module_from_spec
from math import isqrt
import argparse,hashlib,json,subprocess,sys,tempfile
D=Path(__file__).resolve().parent
sp=spec_from_file_location('r4',D/'25_species_coupled_macro.py');M=module_from_spec(sp);sp.loader.exec_module(M)
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def verify_custody():
    n=0
    for f in sorted(D.glob('*_FORECAST.json')):
        r=D/f.name.replace('_FORECAST','');x=json.loads(r.read_text());assert x['forecast_sha256']==digest(f);n+=1
    return n

def independent_lpf_depth(x):
    for p in range(2,isqrt(x)+1):
        if x%p==0:
            e=0;m=x
            while m%p==0:e+=1;m//=p
            return p,e,m
    return None

def check_rows():
    cells=pairs=bands=0
    # Deliberate edge/control bands, not used to select or adjust forecasts.
    for A in (6,12,24,30,60,120,210,420,720,840,1260):
        for d in (0,1,2):
            for l,u in ((1,7),(8,15),(max(1,A-3),A+3)):
                for mode in ('strict','signed'):
                    H,rows,*_=M.make_rows(A,d,l,u,Counter(),mode);bands+=1
                    for j in range(l,u+1):
                        actual=[]
                        for a in H:
                            v=independent_lpf_depth(j*A+d+a)
                            if v is None:continue
                            p,e,m=v;hits=[r for r in rows[a] if r[0]==p and r[1]==e and r[2]<=j<=r[3] and j%r[4]==r[5] and r[6]==('pure' if m==1 else 'mixed')]
                            assert hits,(A,d,j,a,p,e,m,mode);cells+=1;actual.append((a,hits[0]))
                        for (a,x),(b,y) in zip(actual,actual[1:]):
                            assert M.compat(a,x,b,y,Counter());pairs+=1
    return dict(control_macro_bands=bands,actual_composite_rows_contained=cells,actual_adjacent_owner_pair_compatibilities=pairs,all_pass=True)

def replay():
    # Selected replay, deliberately not described as a replay of every stretch case.
    names=[]
    with tempfile.TemporaryDirectory() as d:
        tmp=Path(d)
        x=json.loads((D/'STRICT_RECEIPT_FORECAST.json').read_text());s=x['settings']
        p=tmp/'STRICT_RECEIPT.json'
        subprocess.run([sys.executable,'-B',str(D/'25_species_coupled_macro.py'),'--mode','strict','--graph-budget',str(s['graph_budget']),'--cases',*s['cases'],'--out',str(p)],cwd=D,check=True,stdout=subprocess.DEVNULL)
        for q in (p,p.with_name(p.stem+'_FORECAST.json')):assert digest(q)==digest(D/q.name);names.append(q.name)
        p=tmp/'GUARD_RECEIPT.json';subprocess.run([sys.executable,'-B',str(D/'26_ablation_and_guards.py'),'--controls-only','--out',str(p)],cwd=D,check=True,stdout=subprocess.DEVNULL);assert digest(p)==digest(D/p.name);names.append(p.name)
        p=tmp/'HANDOFF_RECEIPT.json';f=json.loads((D/'HANDOFF_RECEIPT_FORECAST.json').read_text());ps=list(f['source_forecast_sha256'])
        subprocess.run([sys.executable,'-B',str(D/'28_square_phase_handoff.py'),'--forecasts',*ps,'--out',str(p)],cwd=D,check=True,stdout=subprocess.DEVNULL)
        for q in (p,p.with_name(p.stem+'_FORECAST.json')):assert digest(q)==digest(D/q.name);names.append(q.name)
    return dict(selected_replay_byte_identical=names,full_replay=False)

def main():
    p=argparse.ArgumentParser();p.add_argument('--replay',action='store_true');p.add_argument('--out',type=Path,default=D/'FORENSIC_RECEIPT.json');a=p.parse_args();o=dict(schema='ROUND4_FORENSIC_RECEIPT',verified_forecast_pairs=verify_custody(),row_checks=check_rows());o.update(replay() if a.replay else {'full_replay':False});M.dump(a.out,o);print(o)
if __name__=='__main__':main()
