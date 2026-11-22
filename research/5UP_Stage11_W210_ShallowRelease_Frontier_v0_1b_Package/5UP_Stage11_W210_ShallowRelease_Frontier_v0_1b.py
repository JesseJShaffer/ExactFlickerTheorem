#!/usr/bin/env python3
"""Independent Stage-11 W210 frontier and ordered shallow-release audit.

No input primality labels: generate prime-owner sources with an independent
Eratosthenes sieve; initial rough-void set by proper source strikes; prospective
capacity by cofactor arithmetic + W210 coprimality; advance actual shadow
strikes only when initial capacity is inconclusive. Prime witnesses are NOT
used in obtaining any positive margin. This is finite research, not G6 proof.
"""
import argparse
import csv
import json
from math import gcd
from pathlib import Path

W = 210

def primes_through(N):
    a = bytearray(b'\x01') * (N+1)
    a[:2]=b'\x00\x00'
    for i in range(2, int(N**0.5)+1):
        if a[i]:
            a[i*i:N+1:i] = b'\x00' * ((N-i*i)//i+1)
    return [i for i in range(N+1) if a[i]]

PREFIX=[0]
for x in range(W):
    PREFIX.append(PREFIX[-1] + int(gcd(x,W)==1))
PHI=PREFIX[-1]

def wheel_through(x):
    if x < 0: return 0
    q,r=divmod(x+1,W)
    return q*PHI+PREFIX[r]

def wheel_count(lo,hi):
    return 0 if hi<lo else wheel_through(hi)-wheel_through(lo-1)

def icbrt(x):
    lo,hi=0,1
    while hi**3<=x: hi*=2
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**3<=x:lo=mid
        else:hi=mid
    return lo

def owner_cap(S,A,B,q):
    lo=max(S+1,(A+q-1)//q)
    return wheel_count(lo,B//q)

def analyze(S,primes):
    A=S*S+1
    B=(S+1)**2-1
    z=icbrt(B)
    if z < 7:
        raise ValueError('W210 is only an admissible cofactor wheel if z >= 7')
    mask=bytearray(b'\x01')*(B-A+1)
    for q in primes:
        if q>z:break
        lo=max(q*q, ((A+q-1)//q)*q)
        if lo<=B:
            mask[lo-A::q]=b'\x00'*((B-lo)//q+1)
    R=mask.count(1)
    owners=[q for q in primes if z<q<=S]
    # This U is computed from candidate r positions, NOT primality of r.
    U=sum(owner_cap(S,A,B,q) for q in owners)
    margin=R-U
    original_margin=margin
    steps=0
    release=0
    closed=0
    last_owner=z if margin>0 else None
    first_event=None
    for q in owners:
        if margin>0:break
        steps+=1
        cap=owner_cap(S,A,B,q)
        lo=max(q*q, ((A+q-1)//q)*q)
        d=0
        for n in range(lo,B+1,q):
            if mask[n-A]:
                mask[n-A]=0
                d+=1
        if cap<d:raise AssertionError(f'cap inadequate at S={S},q={q}')
        credit=cap-d
        margin+=credit
        release+=credit
        closed+=d
        if steps==1:
            first_event={'q':q,'cap':cap,'closed':d,'unused':credit,'margin_after':margin}
        if margin>0:last_owner=q
    return {'S':S,'z':z,'Rz':R,'U210':U,'initial_margin':original_margin,
            'first_positive_cutoff':last_owner,'steps_to_positive':steps if last_owner is not None else None,
            'released_capacity':release,'actual_closed_before_positive':closed,
            'certified_margin':margin if last_owner is not None else None,
            'first_event':first_event}

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--start',type=int,default=5001)
    ap.add_argument('--end',type=int,default=10000)
    ap.add_argument('--out-dir',type=Path,default=Path('stage11_w210_frontier_v0_1b'))
    args=ap.parse_args()
    if not (33<=args.start<=args.end):ap.error('require 33<=start<=end')
    ps=primes_through(args.end)
    rows=[analyze(S,ps) for S in range(args.start,args.end+1)]
    failures=[x for x in rows if x['initial_margin']<=0]
    unresolved=[x for x in rows if x['first_positive_cutoff'] is None]
    dist={}
    for x in failures:
        k=x['steps_to_positive']
        dist[str(k)]=dist.get(str(k),0)+1
    summary={'range':[args.start,args.end], 'total_shells':len(rows),
        'initially_positive':len(rows)-len(failures),'initially_inconclusive':len(failures),
        'first_inconclusive':failures[0] if failures else None,
        'most_negative':min(rows,key=lambda r:r['initial_margin']),
        'release_depth_histogram_for_inconclusive':dist,
        'still_unresolved':len(unresolved),
        'note':'Finite independent arithmetic; no unconditional G6 producer or Lean build.'}
    args.out_dir.mkdir(parents=True,exist_ok=True)
    csv_path=args.out_dir/'w210_frontier_all_shells.csv'
    with csv_path.open('w',newline='',encoding='utf-8') as h:
        keys=[k for k in rows[0] if k!='first_event']
        w=csv.DictWriter(h,fieldnames=keys);w.writeheader()
        for r in rows:w.writerow({k:r[k] for k in keys})
    (args.out_dir/'frontier_summary.json').write_text(json.dumps(summary,indent=2),encoding='utf-8')
    print(json.dumps(summary,indent=2))
    print('Results:',args.out_dir)

if __name__=='__main__':main()
