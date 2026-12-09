#!/usr/bin/env python3
"""Round 4 live-prefix to square-shell handoff. Symbolic residue-type producer."""
from pathlib import Path
from math import isqrt
import json,hashlib,argparse
import round3_capacity as R
D=Path(__file__).resolve().parent

def collect(paths):
    rows={}
    for p in paths:
        f=json.loads(p.read_text());assert f['destination_label_queries_in_producer']==0
        for c in f['cases']:
            A,d,K=c['A'],c['delta'],c['K'];lo=1
            if not K:continue
            for b in c['accepted']:
                assert b['l']==lo and b['u']-b['l']+1>=4 and b['rank_floor']>=1;lo=b['u']+1
            assert lo==K+1
            if (A,d) not in rows or rows[A,d]['K']<K:
                rows[A,d]=dict(A=A,delta=d,K=K,lower_J=K+1,last_start=A*K+d,rank=c['min_survivors'],source=p.name)
    return rows

def square_phases(A):
    # Complete factorization of anchor only; include NON-unit square classes.
    n=A;factors=[]
    for p in R.primes(isqrt(A)):
        if p*p>n:break
        if n%p:continue
        pe=1
        while n%p==0:n//=p;pe*=p
        factors.append(pe)
    if n>1:factors.append(n)
    m=1;S={0};work=0
    for pe in factors:
        T={a*a%pe for a in range(pe)};work+=pe
        S={r+m*((s-r)*pow(m,-1,pe)%pe) for r in S for s in T};m*=pe
    assert m==A
    return sorted(S),factors,work

def make_intervals(data):
    intervals=[];types=[]
    for A in sorted({a for a,d in data}):
        Q,fac,work=square_phases(A);types.append(dict(A=A,residues=Q,prime_power_moduli=fac,local_square_residue_types_visited=work))
        P=[v for (a,d),v in sorted(data.items()) if a==A]
        for h in sorted({p['last_start'] for p in P}):
            active=[p for p in P if p['last_start']>=h];S=[p['delta'] for p in active]
            Dsq=max(min((d-r-1)%A+1 for d in S) for r in Q)
            Dgen=max([A+S[0]-S[-1]]+[b-a for a,b in zip(S,S[1:])]);assert 1<=Dsq<=Dgen
            # d+A-1<=2N; and N^2+1<=h -> next aligned start <= certified last start.
            # Also ensure first aligned index >=1 for every selected phase.
            min_start=max(A+d for d in S);t=isqrt(max(0,min_start-1));t+=int(t*t<min_start-1)
            lower=max((A+Dsq)//2,t,2);upper=isqrt(h-1)
            if lower<=upper:intervals.append(dict(A=A,N_min=lower,N_max=upper,D_square=Dsq,D_general=Dgen,last_start_floor=h,active_phases=active))
    return intervals,types

def merge(intervals):
    out=[]
    for a,b in sorted((v['N_min'],v['N_max']) for v in intervals):
        if out and a<=out[-1][1]+1:out[-1][1]=max(out[-1][1],b)
        else:out.append([a,b])
    return out

def handoffs(intervals):
    # Greedy cover of the first connected component by closed integer intervals.
    # No shell enumeration; choose farthest endpoint among available intervals.
    if not intervals:return []
    start=min(v['N_min'] for v in intervals);cover=start-1;chain=[]
    while True:
        eligible=[v for v in intervals if v['N_min']<=cover+1 and v['N_max']>cover]
        if not eligible:break
        v=max(eligible,key=lambda x:(x['N_max'],-x['A'],x['last_start_floor']))
        chain.append(dict(A=v['A'],N_start=cover+1,N_end=v['N_max'],available_from=v['N_min'],D_square=v['D_square'],last_start_floor=v['last_start_floor'],active_phases=[x['delta'] for x in v['active_phases']]))
        cover=v['N_max']
    for i,x in enumerate(chain[:-1]):
        B=chain[i+1]['A'];next_min=chain[i+1]['available_from'];x['next_width']=B;x['next_usable_N']=next_min
        x['handoff_rhs']=(next_min-1)**2+1;x['handoff_pass']=x['last_start_floor']>=x['handoff_rhs'];assert x['handoff_pass']
    return chain

def audit(f):
    B=max((r['N_max']+1)**2 for r in f['intervals']);flags=bytearray(B);flags[:2]=b'\1\1'
    for q in range(2,isqrt(B-1)+1):flags[q*q:B:q]=b'\1'*((B-1-q*q)//q+1)
    checked=squarechecks=0
    for t in f['square_residue_types']:
        assert set(t['residues'])=={x*x%t['A'] for x in range(t['A'])};squarechecks+=t['A']
    for r in f['intervals']:
        A=r['A'];S=r['active_phases']
        for N in range(r['N_min'],r['N_max']+1):
            start,d=min((R.ceildiv(N*N+1-x['delta'],A)*A+x['delta'],x['delta']) for x in S)
            j=(start-d)//A;K=next(x['K'] for x in S if x['delta']==d)
            assert 1<=j<=K and N*N<start and start+A<=(N+1)**2 and 0 in flags[start:start+A],(A,N,j,K)
            checked+=1
    return dict(shell_receiving_checks=checked,square_residue_checks=squarechecks,distinct_shells=sum(b-a+1 for a,b in f['merged_shell_intervals']),all_pass=True,reference_limit_exclusive=B)

def main():
    p=argparse.ArgumentParser();p.add_argument('--forecasts',nargs='+',type=Path,required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args();data=collect(a.forecasts);I,Q=make_intervals(data)
    f=dict(schema='ROUND4_SQUARE_PHASE_HANDOFF_V1',destination_label_queries_in_producer=0,shell_index_enumeration_in_producer=0,source_forecast_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in a.forecasts},intervals=I,square_residue_types=Q,merged_shell_intervals=merge(I),handoff_chain=handoffs(I))
    fc=a.out.with_name(a.out.stem+'_FORECAST.json');R.write(fc,f);f['forecast_sha256']=hashlib.sha256(fc.read_bytes()).hexdigest();f['post_open']=audit(f);R.write(a.out,f)
    print('merged:',f['merged_shell_intervals']);print('handoff:',f['handoff_chain']);print('audit:',f['post_open'])
if __name__=='__main__':main()
