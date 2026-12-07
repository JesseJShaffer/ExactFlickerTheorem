#!/usr/bin/env python3
"""Memory-bounded native physical set construction. No fixed prime table, no
reciprocal approximation, no machine-word ceiling. Source primes are generated
in blocks; destination labels are never inputs. Optional complete RSC ledger.
"""
import argparse,collections,hashlib,json,pathlib
from math import isqrt
from set_audit import primes,geom,root,euclid

def segmented_sources(limit,block=1<<20):
    if limit<2:return
    base=primes(isqrt(limit))
    for lo in range(2,limit+1,block):
        hi=min(limit,lo+block-1);b=bytearray(b'\1')*(hi-lo+1)
        for p in base:
            if p*p>hi:break
            first=max(p*p,lo+(-lo)%p);j=first-lo
            if j<len(b):b[j::p]=bytes((len(b)-1-j)//p+1)
        j=b.find(1)
        while j>=0:
            yield lo+j;j=b.find(1,j+1)

def rsc(n,fac):
    R=S=C=1
    for p,e in fac:
        if e==1:R*=p
        elif e%2:C*=p;S*=p**((e-3)//2)
        else:S*=p**(e//2)
    A=R*C;T=S*C;assert n==R*S*S*C**3==A*T*T and euclid(A,T)==C
    return R,S,C,A,T

def evaluate(N,theta=0,block=1<<20,ledger=True):
    assert N>=2 and block>0;a,L=geom(N,theta);U=a+L-1;horizon=isqrt(U);assert horizon==N
    carrier=set(range(a,U+1));live=carrier.copy();medium=None;owner=collections.Counter();owner_of={};tail=collections.Counter();source_count=0
    if ledger:rem=list(range(a,U+1));factors=[[] for _ in rem]
    for q in segmented_sources(horizon,block):
        source_count+=1
        if medium is None and q>L:medium=len(live)
        lo=max(a,q*q);u=(lo+q-1)//q;hits=range(q*u,U+1,q)
        # First-hit owner fibers are disjoint by construction.
        first=live.intersection(hits);live.difference_update(first)
        if first:
            owner[q]=len(first);owner_of.update((x,q) for x in first)
            if q>L:tail[q]=len(first)
        if ledger:
            for x in hits:
                j=x-a;e=0
                while rem[j]%q==0:rem[j]//=q;e+=1
                assert e>0;factors[j].append((q,e))
    if medium is None:medium=len(live)
    assert len(carrier)==sum(owner.values())+len(live) and medium==sum(tail.values())+len(live)
    out=dict(N=N,a=a,L=L,theta=theta,generated_source_horizon=horizon,source_count=source_count,medium=medium,tail_first_owner_count=sum(tail.values()),prime_count=len(live),first_owner_buckets=len(owner),source_block=block,head38=root(N**3,8))
    if ledger:
        sha=hashlib.sha256();A=60;zones=collections.Counter();species=collections.Counter()
        for j,n in enumerate(range(a,U+1)):
            f=factors[j]
            if rem[j]>1:f.append((rem[j],1))
            assert f and (f[0][0]==owner_of.get(n,n))
            R,S,C,As,T=rsc(n,f);t,r=divmod(n,A);q=f[0][0];u,v=divmod(n,q);assert A*t+r==q*u+v==n
            zone=int(r>=A//2);zones[zone]+=1;species[(len(f),sum(e for p,e in f))]+=1
            sha.update((','.join(map(str,(n,t,r,q,u,v,R,S,C,As,T,f[-1][0],zone)))+'\n').encode())
        out.update(physical_RSC_sha256=sha.hexdigest(),anchor=A,anchor_half_counts=dict(zones),species_contributor_multiplicity_counts={f'{k[0]}/{k[1]}':v for k,v in species.items()})
    return out

def main():
    p=argparse.ArgumentParser();p.add_argument('--N',nargs='+',type=int,default=[846564,120000000]);p.add_argument('--block',type=int,default=1<<20);p.add_argument('--out',type=pathlib.Path,default=pathlib.Path('results/streaming.json'));a=p.parse_args();rows=[evaluate(n,block=a.block) for n in a.N];a.out.write_text(json.dumps(rows,indent=2,sort_keys=True)+'\n');print('streaming complete',flush=True)
if __name__=='__main__':main()
