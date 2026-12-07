#!/usr/bin/env python3
"""Additional scale tests, generated prime horizons and exact reciprocal pricing."""
import argparse,json,pathlib
from math import isqrt
from set_audit import primes,pronic,root,chi,read_archive

def high(n):
    ps=primes(n);r=pronic(n,ps);a,w=r['a'],r['L'];bad=hit_bad=0;examples=[];m64=(1<<64)-1
    # Reproduce the inherited reciprocal expression outside its stated safe range,
    # only as a diagnostic. The reconstructed results use exact quotient arithmetic.
    for q in ps:
        if q<=w:continue
        true=(a-1)//q+1;approx=((a-1)*(m64//q+1)>>64)+1
        if true!=approx:
            bad+=1
            if (q*true<a+w)!=(q*approx<a+w):
                hit_bad+=1
                if len(examples)<10:examples.append([q,true,approx,q*true,q*approx])
    return dict(row=r,legacy_reciprocal_quotient_errors=bad,legacy_reciprocal_hit_errors=hit_bad,examples=examples,legacy_root_clamped=199,legacy_prime997_budget=r['R']-r['raw997'])

def harmonic(D,width,block=1<<21):
    base=D*D;end=base+width;ps=primes(isqrt(end));rails=(1,5,7,11);tot=[0]*4;count=[0]*4;Q=1<<96;check_at=1<<26;mid=None
    # For the prime conductor -D, quadratic residue membership is exact.
    # chi_{-D}(p)=(p/D) when D is prime 3 mod 4.
    assert D%4==3 and D in primes(D)
    qr={i*i%D for i in range(1,(D+1)//2)}
    for L in range(base+1,end+1,block):
        H=min(end,L+block-1);a=L+(L%2==0);m=(H-a)//2+1
        b=bytearray(b'\1')*m
        for p in ps:
            if p==2:continue
            first=max(a,p*p);first+=(-first)%p
            if first%2==0:first+=p
            j=(first-a)//2
            if j<m:b[j::p]=bytes((m-1-j)//p+1)
        # Sorted disjoint set of surviving indices; skip struck physical addresses.
        j=b.find(1)
        while j>=0:
            p=a+2*j
            if p%D in qr:
                idx=rails.index(p%12);count[idx]+=1;tot[idx]+=Q//p
            j=b.find(1,j+1)
        if H==base+check_at:mid=dict(count=count.copy(),ticks=[sum(tot),sum(tot)+sum(count)])
    return dict(D=D,range_open_closed=[base,end],width=width,Q=Q,counts=count,reciprocal_mass_ticks=[sum(tot),sum(tot)+sum(count)],original_width_control=mid,generated_source_horizon=isqrt(end))

def main():
    p=argparse.ArgumentParser();p.add_argument('archive');p.add_argument('--N',type=int,default=120000000);p.add_argument('--width',type=int,default=1<<27);p.add_argument('--section',choices=['high','harmonic'],required=True);p.add_argument('--out',type=pathlib.Path,default=pathlib.Path('results'));a=p.parse_args()
    if a.section=='high':r=high(a.N)
    else:
        r=harmonic(100003,a.width);_,obj=read_archive(a.archive);old=obj('w3_primeex/receipt.json')['harmonic_slices'][0];m=r['original_width_control'];assert m['ticks']==old['mass_full_slice'];assert m['count']==[x+y for x,y in zip(old['rail_count_head'],old['rail_count_tail'])]
    (a.out/(a.section+'.json')).write_text(json.dumps(r,indent=2,sort_keys=True)+'\n');print(a.section,'complete',flush=True)
if __name__=='__main__':main()
