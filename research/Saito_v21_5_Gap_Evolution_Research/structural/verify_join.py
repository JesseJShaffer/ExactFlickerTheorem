"""Independent Boolean prime census and interval-exclusion check for joined waves."""
import argparse
import csv
import json
from math import isqrt, prod
from pathlib import Path
import numpy as np


def primes(limit):
    bits=np.ones(limit+1,dtype=bool)
    bits[:2]=False
    for p in range(2,isqrt(limit)+1):
        if bits[p]:
            bits[p*p::p]=False
    return bits


def check(directory, head, wave_count, widths):
    widths=np.array(sorted(set(widths)),dtype=np.int64)
    head_bank=[int(p) for p in np.flatnonzero(primes(40)) if p<=head]
    w=prod(head_bank)
    unit=np.ones(w,dtype=bool)
    for p in head_bank: unit[::p]=False
    rr=np.flatnonzero(unit)
    phi=len(rr)
    max_g=int(widths.max())
    length=(wave_count+1)*w
    # This verifier intentionally opens physical primality, independently of
    # the bound producer, which only paints proper products q*c.
    census=primes(length-1)
    K=[1,2,4,8,16,32]
    positive_composite=np.empty((wave_count+1,phi),dtype=bool)
    for t in range(wave_count+1):
        positive_composite[t]=~census[t*w+rr]
    positive_composite[0,0]=False  # 1 is neither prime nor composite.
    del census
    linear=positive_composite.reshape(-1)
    boolean_blocks=linear.copy()
    onsets=[]
    for k in K:
        if k>1:
            h=k//2
            boolean_blocks[:-h]&=boolean_blocks[h:].copy()
            boolean_blocks[-h:]=False
        observed=boolean_blocks[:wave_count*phi].reshape(wave_count,phi)
        # Store earliest t for this k at each unit address.
        first=observed.argmax(axis=0).astype(np.int64)
        first[~observed.any(axis=0)]=wave_count
        onsets.append(first)
    del boolean_blocks, positive_composite, linear, observed
    # Invert the producer's minimum-wave calculation. Start with physical
    # waves, find the earliest unavailable block after EACH left residue,
    # then ask whether its last address is strictly before the right endpoint.
    subset=set(widths)
    with open(directory/f'join{head}.csv',newline='') as f:
        gt={(int(r['g']),int(r['k_max'])): int(r['floor']) for r in csv.DictReader(f) if int(r['g']) in subset}
    expected=np.array([[gt[g,k] for g in widths] for k in K],dtype=np.int64)
    best=np.full_like(expected,np.iinfo(np.int64).max)
    for a,b in zip(head_bank,head_bank[1:]+[int(np.flatnonzero(primes(40))[len(head_bank)])]):
        mask=widths==b-a
        best[:,mask]=np.minimum(best[:,mask],a)
    radius=int(np.searchsorted(rr,max_g+1000))+33
    # The second period extension needs only enough nominal slots to reach
    # max_g from the final left residue and to complete its 32-ray block.
    assert rr[min(len(rr)-1,radius-33)]>=max_g
    ext=np.r_[rr,w+rr[:radius],w+rr[radius:radius+33]]
    ids=np.arange(phi+radius,dtype=np.int64)
    ix=np.r_[np.arange(phi),np.arange(radius)]
    sig=np.r_[np.zeros(phi,dtype=np.int64),np.ones(radius,dtype=np.int64)]
    cap=np.zeros(phi,dtype=np.int64)
    work=np.empty(phi+radius+1,dtype=np.int64)
    work[-1]=phi+radius
    end_eligible=np.ones(w,dtype=bool)
    for t in range(int(expected.max())//w+1):
        x=t*w+rr
        left_ok=(x>head)&~((onsets[0]<wave_count)&(t==onsets[0]))
        cap.fill(w+1)
        for ki,(k,first) in enumerate(zip(K,onsets)):
            missing=first[ix]>t+sig
            work[:-1]=np.where(missing,ids,work[-1])
            np.minimum.accumulate(work[::-1],out=work[::-1])
            next_bad=work[1:phi+1]
            # If no unactivated block is present on the extended vector, the
            # sentinel is beyond every queried endpoint, so no exclusion there.
            np.minimum(cap,ext[next_bad+k-1]-rr,out=cap)
            for j,g in enumerate(widths):
                if best[ki,j]<=t*w: continue
                if g==1: continue
                endpoint=x+g
                wave,right=np.divmod(endpoint,w)
                valid=left_ok & (cap>=g) & unit[right]
                # Guard the right endpoint at its one known singleton onset.
                # Build the exact equality mask in physical addresses.
                end_eligible[:]=True
                lo=onsets[0]
                deny=(lo<wave_count)&(lo==t)
                end_eligible[rr[deny]]=False
                valid &= (wave!=t) | end_eligible[right]
                end_eligible[:]=True
                deny=(lo<wave_count)&(lo==t+1)
                end_eligible[rr[deny]]=False
                valid &= (wave!=t+1) | end_eligible[right]
                hits=np.flatnonzero(valid)
                if len(hits): best[ki,j]=min(best[ki,j],x[hits[0]])
    if not np.array_equal(expected,best):
        bad=[(int(widths[j]),K[k],int(expected[k,j]),int(best[k,j])) for k,j in zip(*np.where(best!=expected))]
        raise ValueError(bad[:10])
    return {'head':head,'W':w,'source_waves':wave_count,'g':widths.tolist(),
            'checked_widths':len(widths),'checked_floor_entries':len(widths)*len(K),'differences':0}


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('directory',type=Path)
    args=p.parse_args()
    tests=[]
    # Reprice the published landmarks at all six join lengths. The largest
    # wheel includes each of the three primary comparison widths.
    for h,t,g in [(13,256,[2,4,6,8,12,20,154,210,540,1586]),
                  (17,64,[154,210,540,1586]),(19,16,[210,540,1586])]:
        tests.append(check(args.directory,h,t,g))
    print(json.dumps(tests,sort_keys=True,indent=2))
