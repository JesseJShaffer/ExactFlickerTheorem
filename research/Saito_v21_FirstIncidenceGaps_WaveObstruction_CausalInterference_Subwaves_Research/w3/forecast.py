"""Prospective wave intervals, exact offset counts, and source-cone bounds."""
from math import gcd
from pathlib import Path
import json
import sys

ANCHORS = (6,12,24,30,36,60,120,210,360,420,720,840,900,2310,5040)
LADDERS = {
    'primorial':[6,30,210,2310], 'factorial':[6,24,120,720,5040],
    'half_and_chiral':[12,60,360,420,840], 'squarorial':[36,900],
}

def interval(a,w,conv):
    first=w*a+(conv=='1idx')
    return first, first+a-1

def wave(x,a,conv):
    return (x-(conv=='1idx'))//a

def count_offsets(width,a):
    return min(a,max(0,width-a))

def deltas(left,right,a,conv):
    # Starts are x=left+1,...,right-a. One-based framing starts at tA+1+delta.
    return sorted({(x-(conv=='1idx'))%a for x in range(left+1,right-a+1)})

def next_source(a):
    # First prime not dividing the anchor, including the small-prime prefix.
    p=2
    while a%p==0 or any(p%k==0 for k in range(2,p) if k*k<=p):
        p+=1
    return p

def cone(a,k,w,conv):
    lo,hi=interval(a,w,conv)
    return [wave(k*lo,a,conv),wave(k*hi,a,conv)]

def make():
    f3 = dict(anchors=list(ANCHORS),ladders=LADDERS,
        fixed_end=10**9, square_shell_last_N=31622, square_owner_last_prime=31607,
        square_boundary='all requested last shells are also tested in full, with targeted endpoint extension if needed',
        offset_range_g=list(range(1,542)),offset_counts={str(a):[count_offsets(g,a) for g in range(1,542)] for a in ANCHORS},
        formula='min(A,max(0,right-left-A))',
        conventions={'1idx':'[t*A+1,(t+1)*A]','0idx':'[t*A,(t+1)*A-1]'},
        benchmarks={f'{a}_{p}_{q}':{conv:deltas(p,q,a,conv) for conv in ('1idx','0idx')}
                    for a,p,q in ((6,23,29),(6,89,97),(30,1327,1361))},
        named_gap_condition='a1: width>=A; a2: width>A; c: width>=2A',
        dead_aligned='ceil((left+1-convention_shift)/A)*A+convention_shift+A-1 < right',
        fib_pockets='all complete ordered pockets with n>=3; equal endpoints are marked degenerate',
        lucas_square='all nonempty open (F_n^2,F_(n+4)^2) within X including n=0')
    f4 = dict(waves_per_anchor=100000, anchors=list(ANCHORS),
        conventions=['0idx','1idx'], source_waves=[1,100000],prefix_wave=0,
        exact_multiplication_cone='k*w <= wave(k*x) <= k*w+k-1 for x in wave w',
        square_cone='if p is the least prime factor of composite x, p*p<=x and wave(x)>=A*wave(p)^2',
        source_bound='wave(p)<=isqrt((wave(x)+1)//A)',
        next_rough_source={str(a):next_source(a) for a in ANCHORS},
        envelope_checks={str(a):{conv:{str(k):[cone(a,k,w,conv) for w in (1,2,3,4,100000)]
            for k in (2,3,next_source(a))} for conv in ('0idx','1idx')} for a in ANCHORS},
        bootstrap_anchors=[6,30,210,720,2310],
        bootstrap_steps=[1,2,3,4,8,16,32],
        bootstrap_interval='[w+1,w*w*A-1]; earlier waves determine all composite owners; prime supply is evaluated after opening')
    return f3,f4

if __name__=='__main__':
    dest=Path(sys.argv[1])
    for i,row in enumerate(make(),3):
        row.update(evidence_class='PROSPECTIVE_SEALED',target_label_queries=0)
        (dest/f'F{i}.json').write_text(json.dumps(row,sort_keys=True,separators=(',',':'))+'\n')
