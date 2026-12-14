#!/usr/bin/env python3
"""Exact finite phase expiry and staggered live-Wave bound.

Reuses source-only quotient masks from sibling Script 20. All canonical even
phases are obtained from two adjacent zero-phase frames. No destination prime
queries in the producer. This is a finite bitset approach, not an asymptotic
bound on all future prime gaps. The reference opens only after forecast save.
"""
from bisect import bisect_left
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from math import isqrt
import argparse,json,hashlib
P=Path(__file__).resolve().parent
spec=spec_from_file_location('wave20',P/'20_lowest_live_wave_seam.py')
M=module_from_spec(spec);spec.loader.exec_module(M)


def phase_spectrum(W,limit):
    J,B,Q,head,off,masks,live,stats=M.quotient_masks(W,limit)
    prefix=[0]
    for x in masks:prefix.append(prefix[-1]|x)
    suffix=[0]*(len(masks)+1)
    for i in range(len(masks)-1,-1,-1):suffix[i]=suffix[i+1]|masks[i]
    out=[]
    for delta in range(0,W,2):
        n=J if delta==0 else J-1
        full=(1<<n)-1
        k=bisect_left(off,delta)
        # Same physical positions: current-frame suffix, next-frame prefix.
        live_d=(suffix[k]|(prefix[k]>>1))&full
        first=M.first_bit(full^live_d)
        K=n if first is None else first
        out.append({'delta':delta,'last_complete_index':n,'live_prefix_frames':K,
                    'first_dead_index':None if first is None else first+1,
                    'first_dead_start':None if first is None else (first+1)*W+delta})
    return {'W':W,'physical_upper_exclusive':(J+1)*W,
            'source_offset_rows':stats['source_offset_rows'],
            'represented_slot_frame_bits':len(off)*J,'phase_count':len(out),'phases':out}


def cap_for_phases(W,S):
    # S sorted, even starts. Largest physical spacing between selected starts.
    assert S and all(s%2==0 and 0<=s<W for s in S)
    D=max([S[0]+W-S[-1]]+[b-a for a,b in zip(S,S[1:])])
    return W+D-2,D


def envelope(spectra,old):
    # For phase delta with live prefix K, use W <= p < KW.
    # For each target band, keep ALL phases whose prefix covers it. Use min
    # across widths, and independently keep the Script 20 seam certificate.
    cuts=sorted({x for s in spectra for x in [s['W']]+[p['live_prefix_frames']*s['W'] for p in s['phases'] if p['live_prefix_frames']>=2]}|
                {x for r in old for x in (r['p_start'],r['p_stop_exclusive'])})
    out=[]
    for a,b in zip(cuts,cuts[1:]):
        choices=[]
        for s in spectra:
            W=s['W']
            if W>a:continue
            S=[p['delta'] for p in s['phases'] if p['live_prefix_frames']*W>=b]
            if not S:continue
            cap,D=cap_for_phases(W,S)
            choices.append((cap,W,'staggered',len(S),D,S))
        for r in old:
            if r['p_start']<=a and b<=r['p_stop_exclusive']:
                choices.append((r['hardened_bound'],r['best_width'],'coupled_zero_phase_seam',1,None,[0]))
        if not choices:continue
        cap,W,kind,ns,D,S=min(choices,key=lambda c:(c[0],c[1],c[2]))
        row={'p_start':a,'p_stop_exclusive':b,'gap_cap':cap,'width':W,'method':kind,'phase_count':ns,'max_cyclic_start_spacing':D,'phases':S}
        if out and out[-1]['p_stop_exclusive']==a and all(out[-1][k]==row[k] for k in row if k not in ('p_start','p_stop_exclusive')):
            out[-1]['p_stop_exclusive']=b
        else:out.append(row)
    return out


def audit(forecast,limit):
    # All-integer-divisor mask constructed independently of source bank.
    C=bytearray(limit);C[:2]=b'\1\1'
    for d in range(2,isqrt(limit-1)+1):C[d*d:limit:d]=b'\1'*((limit-1-d*d)//d+1)
    specs=forecast['spectra'];refs={s['W']:[None]*(s['W']//2) for s in specs}
    p=C.find(b'\0',2);env=forecast['combined_envelope'];pos=0
    counts=[0]*len(env);maxg=[0]*len(env);gaps=0
    while p!=-1:
        nxt=C.find(b'\0',p+1);q=limit if nxt==-1 else nxt
        for s in specs:
            W=s['W']
            if q-p<=W:break
            # Earliest even start in the actual open gap. At most W/2
            # successive even starts needed to assign every possible phase.
            lo=max(W,p+1);lo+=lo%2
            hi=min(q-W,s['physical_upper_exclusive']-W)
            for t in range(lo,min(hi+1,lo+W),2):
                j,d=divmod(t,W);k=d//2
                if refs[W][k] is None:refs[W][k]=j
        if nxt!=-1:
            gaps+=1
            while pos<len(env) and p>=env[pos]['p_stop_exclusive']:pos+=1
            if pos<len(env) and p>=env[pos]['p_start']:
                g=q-p;assert g<=env[pos]['gap_cap'];counts[pos]+=1;maxg[pos]=max(maxg[pos],g)
        p=nxt
    for s in specs:
        assert refs[s['W']]==[r['first_dead_index'] for r in s['phases']],s['W']
    return {'all_phase_expiry_match':True,'phase_checks':sum(s['phase_count'] for s in specs),
            'consecutive_gap_pairs_in_reference':gaps,
            'combined_envelope_checks':[{'p_start':r['p_start'],'p_stop_exclusive':r['p_stop_exclusive'],
                 'actual_max_gap':g,'prime_starts':n,'pass':g<=r['gap_cap']} for r,g,n in zip(env,maxg,counts)]}


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--limit',type=int,default=10_000_000);ap.add_argument('--width-limit',type=int,default=5040);ap.add_argument('--base',type=Path,default=P/'LOWEST_LIVE_WAVE_ROUND2_RECEIPT_FORECAST.json');ap.add_argument('--out',type=Path,default=P/'STAGGERED_WAVE_ROUND2_RECEIPT.json');a=ap.parse_args()
    base=json.loads(a.base.read_text());assert base['limit_exclusive']==a.limit and base['width_limit']==a.width_limit
    spectra=[]
    for W in sorted(set(base['ladders']['primorial']+base['ladders']['factorial'])):
        s=phase_spectrum(W,a.limit);spectra.append(s)
        print('W',W,'phases',len(s['phases']),'earliest',min((x['first_dead_start'] for x in s['phases'] if x['first_dead_start'] is not None),default=None),'last prefix end',max(x['live_prefix_frames']*W for x in s['phases']),flush=True)
    f={'schema':'STAGGERED_WAVE_ROUND2_V1','limit_exclusive':a.limit,'width_limit':a.width_limit,'destination_prime_label_queries_in_producer':0,'finite_quotient_index_bitsets':True,'spectra':spectra,'combined_envelope':envelope(spectra,base['envelope'])}
    forecast=(json.dumps(f,sort_keys=True,indent=2)+'\n').encode();a.out.with_name(a.out.stem+'_FORECAST.json').write_bytes(forecast)
    f['forecast_sha256']=hashlib.sha256(forecast).hexdigest();f['post_open']=audit(f,a.limit);a.out.write_text(json.dumps(f,sort_keys=True,indent=2)+'\n')
    print('verified',f['post_open']['phase_checks'],'phases;',len(f['combined_envelope']),'bands',flush=True)
if __name__=='__main__':main()
