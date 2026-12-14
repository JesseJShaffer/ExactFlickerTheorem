#!/usr/bin/env python3
"""Transfer source-only live-prefix forecasts into certified shell intervals.
All-square residues are built by prime-power CRT, including nonunits. No
individual shell or destination prime labels in the producer. Separate post-
open audit checks full-frame placement and primes in the resulting intervals.
"""
import argparse,hashlib,json
from math import isqrt
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
D=Path(__file__).resolve().parent
sp=spec_from_file_location('macro22',D/'22_symbolic_macro_wave.py');M=module_from_spec(sp);sp.loader.exec_module(M)

def square_phases(A):
    # Complete prime-power factorization of the anchor only. Enumerate local
    # residue TYPES (not N or shell indices). Do not use unit-only squares.
    n=A; factors=[]
    for p in M.primes(isqrt(A)):
        if p*p>n:break
        if n%p:continue
        e=0;pe=1
        while n%p==0:n//=p;e+=1;pe*=p
        factors.append((p,e,pe))
    if n>1:factors.append((n,1,n))
    m=1;R={0};local=[]
    for p,e,pe in factors:
        S={a*a%pe for a in range(pe)}
        local.append({'p':p,'e':e,'modulus':pe,'square_residue_count':len(S),'residue_types_visited':pe})
        inv=pow(m,-1,pe)
        R={r+m*((s-r)*inv%pe) for r in R for s in S};m*=pe
    assert m==A
    return sorted(R),local

def collect(paths):
    out={}
    for path in paths:
        x=json.loads(path.read_text())
        for c in x['cases']:
            A,d,K=c['A'],c['delta'],c['K']
            if not K:continue
            assert A>=6 and A%2==0 and 0<=d<A
            lo=1
            for b in c['accepted']:
                assert b['l']==lo and b['u']>=lo
                assert b.get('rank_floor', b['head_slots']-b.get('cap',b['head_slots']))>=1
                lo=b['u']+1
            assert lo==K+1
            h=A*K+d
            if (A,d) not in out or out[A,d]['last_start']<h:
                out[A,d]={'delta':d,'K':K,'last_start':h,'min_survivors':c['min_survivors'],'source':path.name}
    return out

def interval_family(data):
    all_intervals=[];sq_info=[]
    for A in sorted({a for a,d in data}):
        Q,local=square_phases(A)
        sq_info.append({'A':A,'square_residues':Q,'local':local})
        P=[c for (a,d),c in sorted(data.items()) if a==A]
        for h in sorted({p['last_start'] for p in P}):
            active=[p for p in P if p['last_start']>=h];S=[p['delta'] for p in active]
            Dmax=max([A+S[0]-S[-1]]+[b-a for a,b in zip(S,S[1:])])
            Dsq=max(min((d-r-1)%A+1 for d in S) for r in Q)
            assert 1<=Dsq<=Dmax
            lower=(A+Dsq)//2;generic_lower=(A+Dmax)//2;upper=isqrt(h-1)
            if upper<lower:continue
            all_intervals.append({'A':A,'N_min':lower,'N_max':upper,'generic_N_min':generic_lower,'D_phase':Dmax,'D_square':Dsq,'last_start_floor':h,'active_phases':active})
    return all_intervals,sq_info

def merged(intervals):
    out=[]
    for a,b in sorted((x['N_min'],x['N_max']) for x in intervals):
        if out and a<=out[-1][1]+1:out[-1][1]=max(out[-1][1],b)
        else:out.append([a,b])
    return out

def audit(f):
    # This reference opens after forecast persistence. Includes all N in each
    # interval and verifies the geometric receiving frame, then primality.
    B=max((r['N_max']+1)**2 for k in ('strict','combined') for r in f[k]['intervals'])
    C=bytearray(B);C[:2]=b'\1\1'
    for d in range(2,isqrt(B-1)+1):C[d*d:B:d]=b'\1'*((B-1-d*d)//d+1)
    result={}
    for lane in ('strict','combined'):
        k=0;residue_checks=0
        for s in f[lane]['square_residue_types']:
            A=s['A'];assert set(s['square_residues'])=={n*n%A for n in range(A)};residue_checks+=A
        for r in f[lane]['intervals']:
            A=r['A'];S=r['active_phases']
            for N in range(r['N_min'],r['N_max']+1):
                start,p=min((M.ceildiv(N*N+1-x['delta'],A)*A+x['delta'],x['delta']) for x in S)
                j=(start-p)//A;K=next(x['K'] for x in S if x['delta']==p)
                assert 1<=j<=K and N*N<start and start+A<=(N+1)**2
                assert 0 in C[start:start+A];k+=1
        result[lane]={'receiving_shell_interval_checks':k,'square_residue_type_checks':residue_checks,'distinct_shells_in_certified_union':sum(b-a+1 for a,b in f[lane]['merged_shell_intervals'])}
    return result

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--strict',type=Path,default=D/'MACRO_WAVE_ROUND3_RECEIPT_FORECAST.json');p.add_argument('--extra',nargs='*',type=Path,default=[D/'SUBSET_CRT_ROUND3_RECEIPT_FORECAST.json',D/'SUBSET_CRT_HANDOFF_STRETCH_RECEIPT_FORECAST.json']);p.add_argument('--out',type=Path,default=D/'WAVE_SHELL_LADDER_ROUND3_RECEIPT.json');a=p.parse_args()
    f={'schema':'WAVE_SHELL_LADDER_ROUND3_V1','producer_destination_label_queries':0,'producer_shell_index_enumeration':0,'uses_all_square_residue_types_not_only_units':True}
    for lane,paths in [('strict',[a.strict]),('combined',[a.strict]+a.extra)]:
        data=collect(paths);intervals,info=interval_family(data)
        f[lane]={'evidence':('NO_SINGLETON_CONDITIONED_MACRO_CAPACITY' if lane=='strict' else 'INCLUDES_EXACT_CRT_SINGLETON_SUPPORTED_WORK'),'source_forecast_sha256':{x.name:hashlib.sha256(x.read_bytes()).hexdigest() for x in paths},'intervals':intervals,'square_residue_types':info,'merged_shell_intervals':merged(intervals)}
        print(lane,f[lane]['merged_shell_intervals'],flush=True)
    fp=a.out.with_name(a.out.stem+'_FORECAST.json');M.write(fp,f);f['forecast_sha256']=hashlib.sha256(fp.read_bytes()).hexdigest();f['post_open']=audit(f);M.write(a.out,f);print(f['post_open'],flush=True)
if __name__=='__main__':main()
