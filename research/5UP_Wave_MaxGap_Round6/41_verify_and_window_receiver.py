#!/usr/bin/env python3
"""Post-forecast independent segmented reference plus source-only variable-window receiver.
The receiver is computed before reference arrays are constructed. Reference enumeration
is isolated to verification, not part of the capacity producer.
"""
from pathlib import Path
from math import isqrt
from collections import Counter
from bisect import bisect_right
import json,hashlib,argparse
D=Path(__file__).resolve().parent

def read(p):return json.loads(p.read_text())
def dump(p,o):p.write_text(json.dumps(o,sort_keys=True,indent=2)+'\n')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def odd_rank(l,u):return 0 if l>u else (u+1)//2-l//2

def receiver():
    # Containment and deletion depend only on previously frozen cap certificates.
    f=read(D/'forecasts/nested/h125_FORECAST.json');c=f['cases'][0];h=125;k=c['prime_floor'];T=(c['L']+c['U'])//2;R=2000;assert k>0 and c['L']==T-h and c['U']==T+h
    n=R-h+1;allow=2*(k-1)
    F=dict(schema='PG6_VARIABLE_WINDOW_RECEIVER_V1',center=T,core=[c['L'],c['U']],core_prime_floor=k,radius_range=[h,R],containment_family_size=n*n,containment_shift_rule='abs(s) <= r-h',deletion_allowance_odd_slots=k-1,extra_center_shift=allow,deletion_family_size=n*n+2*allow*n,deletion_shift_rule='abs(s) <= r-h+2*(k-1)',deletion_family_prime_floor=1,source_forecast_sha256=sha(D/'forecasts/nested/h125_FORECAST.json'),producer_parameter_pairs_enumerated=0)
    # Every radius/shift in the reported family stays inside the same Legendre shell.
    N=1_000_000;maxradius=R;maxshift=R-h+allow;assert N*N<T-maxradius-maxshift and T+maxradius+maxshift<(N+1)**2
    # 128 disjoint PG5 frame band: aggregate alone cannot certify each frame.
    p=D/'forecasts/local_frames/local_variable_windows_FORECAST.json';f=read(p);c=next(x for x in f['cases'] if x['id']=='whole_128_frame_band');s=next(x for x in f['cases'] if x['id']=='core64');assert s['prime_floor']>0
    A=1680;head=384;J=128;rank=c['prime_rank'];live=(rank+head-1)//head
    F['disjoint_frame_control']=dict(A=A,j_range=[1024,1151],frames=J,head_slots_per_frame=head,aggregate_prime_rank=rank,aggregate_live_frame_lower=live,aggregate_dead_frame_upper=J-live,all_frames_certified=False,source_sha256=sha(p),sliding_core=[s['L'],s['U']],sliding_core_floor=s['prime_floor'],sliding_start_range=[s['U']-A+1,s['L']],sliding_windows_count=A-(s['U']-s['L']+1)+1,sliding_width=A)
    return F

def source_bank(B):
    c=bytearray(B+1);c[:2]=b'\1\1'
    for p in range(2,isqrt(B)+1):
        if not c[p]:c[p*p:B+1:p]=b'\1'*((B-p*p)//p+1)
    return [n for n in range(2,B+1) if not c[n]]

def reference(l,u,z,P):
    n=u-l+1;head=bytearray(n);lpf=[0]*n
    for p in P:
        if p*p>u:break
        start=max(p*p,((l+p-1)//p)*p)
        if p<=z:
            t=((l+p-1)//p)*p
            if t<=u:head[t-l:n:p]=b'\1'*((u-t)//p+1)
        for t in range(start,u+1,p):
            if not lpf[t-l]:lpf[t-l]=p
    H=sum(not c for c in head);pr=0;sp=Counter()
    for i in range(n):
        if head[i]:continue
        x=l+i;p=lpf[i]
        if not p:pr+=1;continue
        factors=[p];y=x//p
        for q in P:
            if q*q>y:break
            while y%q==0:factors.append(q);y//=q
            if y==1:break
        if y>1:factors.append(y)
        factors.sort();assert 2<=len(factors)<=3 and min(factors)>z
        if len(factors)==2:k='SQ_A' if factors[0]==factors[1] else 'P_2'
        elif factors[0]==factors[2]:k='C_A'
        elif factors[0]==factors[1]:k='SQ_P_LPF_repeated'
        elif factors[1]==factors[2]:k='P_SQ_GPF_repeated'
        else:k='P_3'
        sp[k]+=1
    assert H==pr+sum(sp.values());return H,pr,sp,lpf

def main():
    a=argparse.ArgumentParser();a.add_argument('--out',type=Path,default=D);args=a.parse_args();F=receiver();dump(args.out/'WINDOW_RECEIVER_FORECAST.json',F)
    paths=sorted((D/'forecasts').rglob('*_FORECAST.json'));hashes={str(p.relative_to(D)):sha(p) for p in paths};hashes['WINDOW_RECEIVER_FORECAST.json']=sha(args.out/'WINDOW_RECEIVER_FORECAST.json');dump(args.out/'FROZEN_FORECAST_SHA256.json',hashes)
    allcases=[]
    for p in paths:
        f=read(p);source=D/('39_adaptive_ordinal.cpp' if f['schema']=='PG6_ADAPTIVE_ORDINAL_V1' else '37_grouped_species_rank.cpp');assert f['source_sha256']==sha(source)
        for c in f['cases']:allcases.append((p,c))
    P=source_bank(isqrt(max(c['U'] for _,c in allcases)));cache={};counts=Counter();records=[];allprofiles=Counter()
    for p,c in allcases:
        key=(c['L'],c['U'],c['z']);
        if key not in cache:cache[key]=reference(*key,P);counts['reference_unique_windows']+=1;counts['reference_positions']+=key[1]-key[0]+1
        H,pr,sp,_=cache[key];assert H==c['rough_rank'];counts['rough_count_checks']+=1
        if 'prime_rank' in c:
            assert c['prime_rank']==pr and c['composite_cap']==H-pr
            assert all(v==sp[k] for k,v in c['species'].items());counts['species_count_checks']+=6;counts['exact_prime_rank_checks']+=1;allprofiles.update(sp)
        else:
            assert c['prime_floor']<=pr and c['best_cap']>=H-pr;counts['grouped_capacity_checks']+=1
            for b in c.get('coarse_caps',[]):
                assert b['cap']>=H-pr and b['floor']<=pr;counts['grouped_variant_checks']+=1
                if b['ordinal_bins'] and b['operations']['coarse_bins']:
                    assert b['operations']['coarse_min_bin_support']>=b['bin_size'];counts['minimum_support_guards']+=1
            if 'raw_coarse_cap' in c:
                assert c['raw_coarse_cap']>=H-pr and c['operations']['coarse_min_bin_support']>=c['bin_size'];counts['minimum_support_guards']+=1
        records.append(dict(file=str(p.relative_to(D)),id=c['id'],rough=H,reference_prime_rank=pr,reference_species=dict(sp),pass_all=True))
    # Check the receiver's entire geometric family algebraically at every radius
    # extremal center only (no enumeration of the millions of pairs).
    T=F['center'];l,u=F['core'];k=F['core_prime_floor'];pr=next(v[1] for key,v in cache.items() if key[:2]==(l,u));assert pr>=k
    cnt0=cnt1=0
    for r in range(F['radius_range'][0],F['radius_range'][1]+1):
        h=(u-l)//2;s0=r-h;s1=s0+F['extra_center_shift'];cnt0+=2*s0+1;cnt1+=2*s1+1
        for s in (-s1,s1):
            L=T+s-r;U=T+s+r;removed=odd_rank(l,min(u,L-1))+odd_rank(max(l,U+1),u);assert removed<=k-1;counts['window_family_extremal_geometry_checks']+=1
    assert (cnt0,cnt1)==(F['containment_family_size'],F['deletion_family_size'])
    control=F['disjoint_frame_control'];key=next(k for k in cache if k[:2]==(1024*1680,1152*1680-1));lpf=cache[key][3]
    live=sum(any(not x for x in lpf[i:i+1680]) for i in range(0,len(lpf),1680));assert live>=control['aggregate_live_frame_lower'];counts['disjoint_frame_reference_checks']=128
    for p in paths:assert sha(p)==hashes[str(p.relative_to(D))]
    o=dict(schema='PG6_POST_OPEN_VERIFICATION',all_pass=True,counts=dict(counts),forecasts=len(paths),source_reference_bank_size=len(P),reference_species_occurrences_across_exact_controls=dict(allprofiles),observed_live_frames_in_disjoint_control=live,records=records,forecast_hashes=hashes);dump(args.out/'VERIFICATION_RECEIPT.json',o);print(dict(counts));print('window receiver:',F);print('live frames in reference:',live)
if __name__=='__main__':main()
