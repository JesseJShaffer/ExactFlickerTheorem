#!/usr/bin/env python3
"""Gap ceiling from certified rank and witness-subset locations. No target labels in producer."""
from pathlib import Path
from math import isqrt
import argparse,hashlib,json
import round3_capacity as R
D=Path(__file__).resolve().parent

def produce(paths):
    out=[]
    for f in paths:
        for c in json.loads(f.read_text())['cases']:
            A,d=c['A'],c['delta'];B=c['accepted'];H=[a for a in range(A) if all((d+a)%p for p in R.primes(A) if A%p==0)]
            h=len(H);Z=[]
            for z in B:
                k=z['rank_floor'];assert 1<=k<=h
                F=H[h-k];L=H[k-1];S=z['witness_subsets']
                if S:
                    F=min(F,min(max(s) for s in S));L=max(L,max(min(s) for s in S))
                if h<2:internal=0
                else:
                    k2=max(2,k);step=h-k2+1
                    internal=max(H[i+step]-H[i] for i in range(h-step))
                Z.append((z,F,L,internal))
            for i,(b,F,L,G) in enumerate(Z):
                l,u=b['l'],b['u']
                if l<u:
                    out.append(dict(A=A,delta=d,lo=l*A+d,hi=u*A+d-1,cap=max(G,A+F-L),source=f.name,method='within_macro_band'))
                if i+1<len(Z):
                    b2,F2,L2,G2=Z[i+1];assert b2['l']==u+1
                    out.append(dict(A=A,delta=d,lo=u*A+d,hi=(u+1)*A+d-1,cap=max(G,A+F2-L),source=f.name,method='macro_band_seam'))
    return out

def envelope(rows):
    # Sweep only certificate interval boundaries, not integer target positions.
    starts=sorted({x['lo'] for x in rows}|{x['hi']+1 for x in rows});result=[]
    for a,b in zip(starts,starts[1:]):
        candidates=[x for x in rows if x['lo']<=a and b-1<=x['hi']]
        if not candidates:continue
        x=min(candidates,key=lambda z:(z['cap'],z['A'],z['delta'],z['source']))
        rec=dict(lo=a,hi=b-1,cap=x['cap'],A=x['A'],delta=x['delta'])
        if result and result[-1]['hi']+1==a and all(result[-1][k]==rec[k] for k in ['cap','A','delta']):result[-1]['hi']=b-1
        else:result.append(rec)
    return result

def audit(rows):
    # Destination data opened only after forecast hash; receiving next-prime guard included.
    B=max(x['hi']+x['cap']+1 for x in rows);C=bytearray(B);C[:2]=b'\1\1'
    for d in range(2,isqrt(B-1)+1):C[d*d:B:d]=b'\1'*((B-1-d*d)//d+1)
    P=[n for n in range(2,B) if not C[n]];j=0;checks=0
    for p,q in zip(P,P[1:]):
        while j<len(rows) and p>rows[j]['hi']:j+=1
        if j==len(rows):break
        if rows[j]['lo']<=p<=rows[j]['hi']:
            assert q-p<=rows[j]['cap'],(p,q,rows[j]);checks+=1
            rows[j]['observed_max']=max(rows[j].get('observed_max',0),q-p)
    return dict(consecutive_prime_gap_checks=checks,all_pass=True,reference_limit_exclusive=B)

def main():
    p=argparse.ArgumentParser();p.add_argument('--forecasts',nargs='+',type=Path,required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args()
    bands=produce(a.forecasts);r=envelope(bands);f=dict(schema='ROUND4_SUBSET_SEAM_RECEIVER_V1',destination_label_queries_in_producer=0,producer_physical_index_enumeration=0,source_forecast_sha256={x.name:hashlib.sha256(x.read_bytes()).hexdigest() for x in a.forecasts},source_bands=bands,envelope=r)
    fc=a.out.with_name(a.out.stem+'_FORECAST.json');R.write(fc,f);f['forecast_sha256']=hashlib.sha256(fc.read_bytes()).hexdigest();f['post_open']=audit(r);R.write(a.out,f);print('envelope',len(r),'range',r[0]['lo'],r[-1]['hi'],f['post_open']);print('last',r[-1])
if __name__=='__main__':main()
