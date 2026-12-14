#!/usr/bin/env python3
"""Exact finite EFT Wave expiry and coupled seam certificates (Round 2).

Prospective producer: source primes only through complete square horizon;
proper-strike arithmetic progressions on the *quotient index* as integer sets.
No target primality or known gap labels are queried. This is a finite bitset
calculation (not sublinear or singleton-free in the information represented).
Independent all-integer-divisor reference runs only after forecasts are fixed.
All arithmetic is integral. Zero-phase even composite anchors, half-open waves.
"""
from math import isqrt
from pathlib import Path
from collections import Counter
import argparse, json, hashlib


def ceildiv(x,y): return -((-x)//y)

def source_bank(n):
    out=[]
    for q in range(2,n+1):
        if all(q%p for p in out if p*p<=q):out.append(q)
    return out

def first_bit(x):
    return (x&-x).bit_length()-1 if x else None

def ladders(limit):
    # Predeclared width ceiling, dynamically generate both anchor families.
    P=[]; W=1; q=2; bank=[]
    while True:
        if all(q%p for p in bank if p*p<=q):
            bank.append(q); W*=q
            if W>limit:break
            if W>=6:P.append(W)
        q+=1
    F=[]; W=1; n=1
    while W<=limit:
        if W>=6:F.append(W)
        n+=1; W*=n
    return {'primorial':P,'factorial':F}

def quotient_masks(W,limit):
    assert W>=6 and W%2==0
    J=limit//W-1
    assert J>=2
    B=(J+1)*W-1
    Q=source_bank(isqrt(B))
    # The head is dynamically factored by the source bank. Require W's
    # full prime alphabet to be present (true for tested anchors).
    hd=[q for q in Q if W%q==0]
    rem=W
    for q in hd:
        while rem%q==0:rem//=q
    assert rem==1 and max(hd)<W
    offsets=[a for a in range(1,W,2) if all(a%q for q in hd)]
    assert offsets
    full=(1<<J)-1
    rows=[]
    for q in Q:
        if W%q==0:continue
        # Periodic bits for indices i=j-1, i=0,...,J-1.
        k=ceildiv(J,q)
        base=((1<<(q*k))-1)//((1<<q)-1)
        rows.append((q,pow(W%q,q-2,q),q*q,base))
    masks=[];live=0;stats=Counter()
    for a in offsets:
        blocked=0
        for q,inv,sq,base in rows:
            stats['source_offset_rows']+=1
            onset=max(0,ceildiv(sq-a,W)-1)
            r=(-a*inv-1)%q
            first=onset+(r-onset)%q
            if first>=J:continue
            stats['active_source_phase_rows']+=1
            blocked |= ((base<<r)&full) & ~((1<<onset)-1)
        S=full^blocked
        masks.append(S);live|=S
    return J,B,Q,hd,offsets,masks,live,stats

def coupled_seam(W,offsets,masks,live_count):
    """Max gap across adjacent live frames in the contiguous prefix.
    Frame i=0 means j=1. The receiving seam i+1 must also be in prefix.
    For each last offset a, find greatest feasible next-first offset b
    using exact common-index intersections and a monotone prefix search.
    No traversal of individual j in this receiver.
    """
    assert live_count>=2
    prefix_full=(1<<live_count)-1
    pair_domain=(1<<(live_count-1))-1
    M=[x&prefix_full for x in masks]
    pref=[0]
    for x in M:pref.append(pref[-1]|x)
    assert pref[-1]==prefix_full
    later=0; best=0; arg=None;tests=0
    for i in range(len(M)-1,-1,-1):
        last=(M[i]&~later)&pair_domain
        later|=M[i]
        if not last:continue
        # first offset >= offsets[k] iff no earlier-offset prime.
        lo,hi=0,len(M)
        while lo+1<hi:
            k=(lo+hi)//2;tests+=1
            if last & ~(pref[k]>>1):lo=k
            else:hi=k
        both=last & ~(pref[lo]>>1)
        assert both and (lo+1==len(M) or not (last & ~(pref[lo+1]>>1)))
        g=W+offsets[lo]-offsets[i]
        if g>best:
            j=first_bit(both)+1
            best=g;arg={'j':j,'last_offset':offsets[i],'next_first_offset':offsets[lo]}
    assert best>0 and arg is not None
    return best,arg,tests

def marginal_edges(W,offsets,masks,live_count):
    """Independent last/first universal offset bounds; valid but looser."""
    prefix=(1<<live_count)-1
    early=0;f=None
    for a,x in zip(offsets,masks):
        early|=x
        if early&prefix==prefix:f=a;break
    late=0;l=None
    for a,x in reversed(list(zip(offsets,masks))):
        late|=x
        if late&prefix==prefix:l=a;break
    assert f is not None and l is not None
    return W+f-l, f,l

def minimum_supply(masks,live_count):
    """Bit-sliced integer addition over a common frame-index set.
    Return the minimum supply and its multiplicity, without scanning j.
    """
    full=(1<<live_count)-1;planes=[];ops=0
    for x in masks:
        carry=x&full;i=0
        while carry:
            ops+=1
            if i==len(planes):planes.append(carry);break
            carry,planes[i]=planes[i]&carry,planes[i]^carry;i+=1
    k=0;chosen=full
    for i in reversed(range(len(planes))):
        zero=chosen&~planes[i]
        if zero:chosen=zero
        else:k|=1<<i
    return k,chosen.bit_count(),ops

def produce(W,limit):
    J,B,Q,hd,off,M,live,stats=quotient_masks(W,limit)
    full=(1<<J)-1
    dead=full^live
    idx=first_bit(dead)
    first_dead=None if idx is None else idx+1
    nlive=J if idx is None else idx # frames 1..nlive
    first_revival=None
    if idx is not None:
        bit=first_bit(live&~((1<<(idx+1))-1))
        if bit is not None:first_revival=bit+1
    row={'W':W,'last_complete_index':J,'physical_upper_inclusive':B,
         'source_bank_size':len(Q),'source_max':Q[-1], 'head':hd,'head_slots':len(off),
         'first_dead_index':first_dead,'first_dead_start':None if idx is None else first_dead*W,
         'first_revival_index':first_revival,'dead_count_in_test':dead.bit_count(),
         'live_prefix_frames':nlive,'first_unexcluded_index':nlive+1,
         'certified_p_interval_half_open': [W,nlive*W] if nlive>=2 else None,
         'two_wave_bound':2*W-2,'same_wave_bound':off[-1]-off[0],
         'source_offset_rows':stats['source_offset_rows'],
         'active_source_phase_rows':stats['active_source_phase_rows'],
         'represented_slot_frame_bits':len(off)*J}
    if nlive>=2:
        marginal,f,l=marginal_edges(W,off,M,nlive)
        seam,arg,tests=coupled_seam(W,off,M,nlive)
        k,mult,addops=minimum_supply(M,nlive)
        h=len(off);assert 1<=k<=h
        # At least k occupied head slots leave at most h-k omitted slots.
        # Any two consecutive occupied offsets differ by at most h-k+1 ranks.
        step=min(h-1,h-k+1)
        internal=max(off[i+step]-off[i] for i in range(h-step))
        rankseam=W+off[h-k]-off[k-1]
        assert seam<=rankseam and internal<=row['same_wave_bound']
        row.update(minimum_live_supply=k,minimum_supply_frame_count=mult,bit_slice_add_steps=addops,
                   rank_same_wave_bound=internal,rank_seam_bound=rankseam,
                   rank_only_gap_bound=max(internal,rankseam),
                   marginal_seam_bound=marginal,latest_guaranteed_first_offset=f,
                   earliest_guaranteed_last_offset=l,exact_coupled_seam_max=seam,
                   seam_witness=arg,seam_intersection_tests=tests,
                   hardened_bound=max(internal,seam))
        assert seam<=marginal<=2*W-2
    return row

def envelope(rows,limit):
    # Interval endpoints all refer to possible starting primes, not clipped
    # gaps. The next frame is included before accepting each interval.
    cuts=sorted({x for r in rows if r['certified_p_interval_half_open'] for x in r['certified_p_interval_half_open']})
    out=[]
    for a,b in zip(cuts,cuts[1:]):
        elig=[r for r in rows if r['certified_p_interval_half_open'] and r['W']<=a and b<=r['live_prefix_frames']*r['W']]
        if not elig:continue
        lowest=min(elig,key=lambda r:r['W']); best=min(elig,key=lambda r:(r['hardened_bound'],r['W']))
        d={'p_start':a,'p_stop_exclusive':b,'lowest_live_width':lowest['W'],
           'lowest_wave_bound':lowest['two_wave_bound'],'best_width':best['W'],'hardened_bound':best['hardened_bound']}
        if out and out[-1]['p_stop_exclusive']==a and all(out[-1][k]==d[k] for k in ('lowest_live_width','lowest_wave_bound','best_width','hardened_bound')):
            out[-1]['p_stop_exclusive']=b
        else:out.append(d)
    return out

def audit(forecast,limit):
    # Independently mark ALL integer divisors, not the source-prime bank.
    C=bytearray(limit);C[:2]=b'\1\1'
    for d in range(2,isqrt(limit-1)+1):
        C[d*d:limit:d]=b'\1'*((limit-1-d*d)//d+1)
    audits=[]
    for r in forecast['rows']:
        W=r['W']; J=r['last_complete_index']; nd=0; fd=None; rev=None; prev=None; seam=0; minrank=None; minmult=0
        for j in range(1,J+1):
            l=j*W; h=l+W
            f=C.find(b'\0',l,h); last=C.rfind(b'\0',l,h)
            if f<0:
                nd+=1
                if fd is None:fd=j
            elif fd is not None and rev is None:rev=j
            if j<=r['live_prefix_frames']:
                assert f>=l and last>=f
                if prev is not None:seam=max(seam,f-prev)
                prev=last
                count=C.count(0,l,h)
                if minrank is None or count<minrank:minrank=count;minmult=1
                elif count==minrank:minmult+=1
        assert (nd,fd,rev)==(r['dead_count_in_test'],r['first_dead_index'],r['first_revival_index'])
        if r['live_prefix_frames']>=2:
            assert seam==r['exact_coupled_seam_max']
            assert (minrank,minmult)==(r['minimum_live_supply'],r['minimum_supply_frame_count'])
        audits.append({'W':W,'expiry_dead_count_revival_match':True,'seam_max_match':True,'minimum_supply_match':True})
    # Independent gap maxima in the exact intervals of the producer's envelope.
    env=forecast['envelope']; maxima=[0]*len(env); counts=[0]*len(env)
    i=0;p=C.find(b'\0',2)
    while p!=-1:
        q=C.find(b'\0',p+1)
        if q<0:break
        while i<len(env) and p>=env[i]['p_stop_exclusive']:i+=1
        if i==len(env):break
        if p>=env[i]['p_start']:
            g=q-p;assert g<=env[i]['hardened_bound']
            maxima[i]=max(maxima[i],g);counts[i]+=1
        p=q
    return {'method':'all-integer divisor mask, after forecast persisted','width_checks':audits,
            'envelope_checks':[dict(p_start=r['p_start'],p_stop_exclusive=r['p_stop_exclusive'],actual_max_gap=g,prime_starts=n,pass_bound=g<=r['hardened_bound']) for r,g,n in zip(env,maxima,counts)]}

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--limit',type=int,default=10_000_000);ap.add_argument('--width-limit',type=int,default=5040);ap.add_argument('--out',type=Path,default=Path(__file__).with_name('LOWEST_LIVE_WAVE_ROUND2_RECEIPT.json'));args=ap.parse_args()
    assert args.width_limit>=6 and args.limit>3*args.width_limit
    L=ladders(args.width_limit);widths=sorted(set(L['primorial']+L['factorial']))
    rows=[]
    for W in widths:
        r=produce(W,args.limit);rows.append(r)
        print('W',W,'death',r['first_dead_index'],'prefix',r['live_prefix_frames'],'cap',r.get('hardened_bound'),flush=True)
    f=dict(schema='LOWEST_LIVE_WAVE_ROUND2_V1',limit_exclusive=args.limit,width_limit=args.width_limit,ladders=L,
           convention='I_j=[jW,(j+1)W), j>=1; complete frames only',destination_prime_label_queries_in_producer=0,
           finite_quotient_index_bitsets=True,source_bank='dynamic complete square horizon',rows=rows,envelope=envelope(rows,args.limit))
    # Commit before opening independent audit. Deterministic bytes, no timings.
    forecast_bytes=(json.dumps(f,indent=2,sort_keys=True)+'\n').encode()
    forecast_path=args.out.with_name(args.out.stem+'_FORECAST.json');forecast_path.write_bytes(forecast_bytes)
    f['forecast_sha256']=hashlib.sha256(forecast_bytes).hexdigest()
    f['post_open']=audit(f,args.limit)
    args.out.write_text(json.dumps(f,indent=2,sort_keys=True)+'\n')
    print('verified',len(rows),'widths',len(f['envelope']),'envelope bands',flush=True)

if __name__=='__main__':main()
