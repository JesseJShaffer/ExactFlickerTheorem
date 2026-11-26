"""H1 dense-edge, Legendre-shell and stitched prefix certificates."""
import hashlib
from fractions import Fraction
from math import isqrt

import numpy as np

from b2_common import (CARRIERS, SOURCE, audit_sieve, band_geometry, bip, cube_root,
                       ls, m4, prefix, ray, run, slab_field)

SEGMENT = 8_000_000


def digest(bits):
    return hashlib.sha256(np.packbits(bits).tobytes()).hexdigest()


def field_sha(field):
    return [digest(field[k:k+SEGMENT//2]) for k in range(0,len(field),SEGMENT//2)]


def crossover(c, kind):
    lo,hi = band_geometry(c) if kind=='wide' else (c**3+1,(c+1)**3-1)
    first,val,rough,a,b = bip(lo,hi,isqrt(isqrt(hi)),c)
    assert val.min()>=0 and val.max()<=1
    width=hi-lo+1
    z=isqrt(isqrt(hi))
    roots=[p for p in SOURCE(isqrt(hi)) if p>2]
    mid=[p for p in roots if z<p<=c]
    from bisect import bisect_right
    high=[p for p in roots if p>max(z,c)]
    rm=int(rough.sum())
    raw=int(np.sum((a+b)*rough,dtype=np.int64))
    total=int(np.sum(a*b*rough,dtype=np.int64))
    count=0; dense=0; raw_onset_period_lower=0; raw_unclipped_period_lower=0; first_absent=None
    for p in mid:
        for q in high[:bisect_right(high,width//p)]:
            onset=q*q
            step=p*q
            count+=1
            raw_unclipped_period_lower+=width//step
            raw_onset_period_lower+=max(0,hi-max(lo,onset)+1)//(2*step)
            hits=int(np.count_nonzero(rough[ray(first,hi,step,onset)]))
            dense+=hits
            if hits==0 and first_absent is None:
                first_absent=[p,q,onset,step]
    # Odd base prime 2, if the open physical band includes it.
    two=int(lo<=2<=hi)
    floor=rm-raw+dense+two
    exact=rm-raw+total+two
    assert exact==int(val.sum())+two
    return {'experiment':'B2-T2A','kind':kind,'c':c,'lo':lo,'hi':hi,'width':width,
            'dense_edges':count,'sparse_edges':len(mid)*len(high)-count,
            'dense_mass':dense,'sparse_mass':total-dense,'total_mass':total,
            'raw_unguarded_floor':raw_unclipped_period_lower,
            'raw_onset_odd_period_floor':raw_onset_period_lower,
            'first_dense_edge_with_zero_guarded_hits':first_absent,
            'Tz_lo':rm+two,'S1_hi':raw,'exact':exact,'floor':floor,
            'certificate_fraction':str(Fraction(max(0,floor),exact)) if exact else None,
            'native_odd_sha':digest(val)}


def legendre_band(center):
    c=cube_root((center+1)**2-1)
    lo,hi=band_geometry(c)
    assert lo<=center**2+1 and (center+1)**2-1<=hi
    z=isqrt(isqrt(hi))
    shell_data=[]; pieces=[]
    for s in range(isqrt(lo-1),isqrt(hi)+1):
        left=max(lo,s*s+1)
        right=min(hi,(s+1)**2-1)
        if left<=right:
            shell_data.append({'S':s,'lo':left,'hi':right,'whole':left==s*s+1 and right==(s+1)**2-1,
                               'H1':0,'rough':0,'raw_strikes':0,'bip_edges':0})
    for low in range(lo,hi+1,SEGMENT):
        top=min(low+SEGMENT-1,hi)
        first,val,rough,a,b=bip(low,top,z,c)
        pieces.append(digest(val))
        assert val.min()>=0 and val.max()<=1
        for row in shell_data:
            left=max(first,row['lo'])|1
            right=min(top,row['hi'])
            if left<=right:
                seg=slice((left-first)//2,(right-first)//2+1)
                rr=rough[seg]
                row['H1']+=int(val[seg].sum())
                row['rough']+=int(rr.sum())
                row['raw_strikes']+=int(((a[seg]+b[seg])*rr).sum())
                row['bip_edges']+=int((a[seg]*b[seg]*rr).sum())
    primes=SOURCE(isqrt(hi))
    all_saw=np.asarray(primes,dtype=np.int64)
    jumps=[]
    for p in primes:
        k=2
        power=p*p
        while power<=hi+1:
            if power>=lo:
                jumps.append((power,p,k))
            power*=p
            k+=1
    jumps.sort()
    for row in shell_data:
        s=row['S']
        l=s*s
        h=(s+1)**2-1
        p=all_saw[all_saw<=isqrt(row['hi'])]
        ap=h//p-l//p
        residual=l%p-h%p
        assert np.array_equal(p*ap,2*s+residual)
        assert row['H1']==row['rough']-row['raw_strikes']+row['bip_edges']
        # A checksum over exact residual numerators in increasing conductor order.
        row['sawtooth_conductors']=len(p)
        row['sawtooth_residue_sha']=hashlib.sha256(residual.astype('<i8').tobytes()).hexdigest()
        row['sawtooth_raw_total']=int(ap.sum())
        row['sawtooth_residue_min']=int(residual.min())
        row['sawtooth_residue_max']=int(residual.max())
        ps=[(v,q,k) for v,q,k in jumps if row['lo']<=v<=row['hi']]
        even=[q for _,q,k in ps if k%2==0]
        odd=[q for _,q,k in ps if k%2==1]
        # L_sqrt jumps at exponent 2j, and all open whole shells remove those squares.
        assert not even
        row['anchor_jump']={'primorial_product_over_guarded_sites':[row['lo'],row['hi']],
                            'prime_exponents_are_one':True,'primorial_factors':row['H1'],
                            'sqrt_factor':1,'odd_ge_three_factors':odd,'proper_power_events':ps}
    complete=[row['H1'] for row in shell_data if row['whole']]
    return {'experiment':'B2-T2B','center':center,'c':c,'lo':lo,'hi':hi,
            'whole_shells':len(complete),'clipped_shells':len(shell_data)-len(complete),
            'square_seams':isqrt(hi)-isqrt(lo-1),'minimum':min(complete),
            'ls2':ls(complete),'m4':m4(complete),'sawtooth_checks':sum(x['sawtooth_conductors'] for x in shell_data),
            'segments_sha':pieces,'shells':shell_data}


def gap_metrics(field, seams, hi):
    out=[]
    wheel=np.gcd(np.arange(30030),30030)==1
    for name,step,phase in CARRIERS:
        start=3+(phase-3)%step
        mask=field[(start-3)//2::step//2]
        ix=np.flatnonzero(mask)
        steps=np.diff(ix)
        left=start+step*ix[:-1]
        right=start+step*ix[1:]
        # Assign every seam to the at-most-one gap whose half-open span contains it.
        idx=np.searchsorted(left,seams,side='left')-1
        valid=(idx>=0)
        idx=idx[valid]
        coords=np.asarray(seams)[valid]
        idx=np.unique(idx[right[idx]>=coords])
        crossing=steps[idx]
        local=steps.copy()
        local[idx]=0
        widths, positions=np.unique(steps,return_index=True)
        candidates=0; remaining=0; guarded_remaining=0
        high_tests=0; high_remaining=0
        for w,j in zip(widths,positions):
            stop=int(ix[j])
            high=start+step*stop>100_000
            high_tests+=int(high)
            for off in range(0,stop,1_000_000):
                end=min(stop,off+1_000_000)
                site=start+step*np.arange(off,end,dtype=np.int64)
                lower_endpoint=wheel[site%30030] | ((site<=13)&mask[off:end].astype(bool))
                upper_site=site+step*w
                upper_endpoint=wheel[upper_site%30030] | ((upper_site<=13)&mask[off+w:end+w].astype(bool))
                eligible=lower_endpoint & upper_endpoint
                offsets=np.flatnonzero(eligible)+off
                candidates+=len(offsets)
                next_index=np.searchsorted(ix,offsets,side='right')
                clean=ix[next_index]>=offsets+w
                clean_count=int(np.count_nonzero(clean))
                remaining+=clean_count
                high_remaining+=clean_count*int(high)
                guarded_remaining+=int(np.count_nonzero(clean & mask[offsets] & mask[offsets+w]))
        maxgap=int(steps.max())*step
        boundary=max(int(ix[0]),len(mask)-1-int(ix[-1]))+1
        out.append({'experiment':'B2-T2C','carrier':name,'stride':step,'X':hi,'seams':len(seams),
                    'crossing_gaps':len(idx),'crossing_max':int(crossing.max(initial=0))*step,
                    'interior_max':int(local.max())*step,'exact_max':maxgap,
                    'first_max_pair':[int(left[steps.argmax()]),int(right[steps.argmax()])],
                    'cap_ticks_with_boundaries':max(maxgap//step,boundary),
                    'FI_widths':len(widths),'FI_earlier_wheel_candidates':candidates,'FI_remaining':remaining,
                    'FI_widths_with_first_start_gt_100000':high_tests,
                    'FI_remaining_with_first_start_gt_100000':high_remaining,
                    'FI_remaining_after_guarding_both_endpoints':guarded_remaining})
    return out


def build(config):
    rows=[]
    # Cover every requested wide-band interior scale plus the seven handoff checkpoints.
    wide=[crossover(c,'wide') for c in config['wide']]
    cubic=[crossover(c,'cubic') for c in config['cubic']]
    legendre=[legendre_band(s) for s in config['legendre']]
    field,slabs=slab_field(config['X'])
    # The lower physical slab boundaries may be even. An odd-index boundary is
    # the first retained site at or above it and gives equivalent crossing gaps.
    seams=sorted(r[0] for r in slabs if r[0]>3)
    stitched=gap_metrics(field,seams,config['X'])
    rows.extend({k:v for k,v in r.items() if k not in ('native_odd_sha','first_dense_edge_with_zero_guarded_hits')}
                for r in wide+cubic)
    rows.extend({k:v for k,v in r.items() if k not in ('shells','segments_sha')} for r in legendre)
    rows.extend(stitched)
    return {'wide':wide,'cubic':cubic,'legendre':legendre,'stitched':stitched,
            'seam_coordinates':seams,'slab_segments':slabs,'prefix_sha':field_sha(field)},rows,config


def audit(config,result):
    errors=0
    for r in result['wide']+result['cubic']:
        lo,hi=r['lo'],r['hi']
        truth=audit_sieve(lo,hi)
        s=int(truth.sum())
        errors+=int(r['exact']!=s or r['floor']>s or digest(truth[(lo|1)-lo::2])!=r['native_odd_sha'])
    shell_checks=0
    for r in result['legendre']:
        tallies=[0]*len(r['shells'])
        for i,lo in enumerate(range(r['lo'],r['hi']+1,SEGMENT)):
            hi=min(lo+SEGMENT-1,r['hi'])
            truth=audit_sieve(lo,hi)
            errors+=int(digest(truth[(lo|1)-lo::2])!=r['segments_sha'][i])
            for j,s in enumerate(r['shells']):
                a,b=max(lo,s['lo']),min(hi,s['hi'])
                if a<=b:
                    tallies[j]+=int(truth[a-lo:b-lo+1].sum())
        errors+=sum(t!=s['H1'] for t,s in zip(tallies,r['shells']))
        shell_checks+=len(tallies)
    size=config['X']
    field=np.empty((size-1)//2,dtype=bool)
    for lo in range(3,size+1,SEGMENT):
        hi=min(lo+SEGMENT-1,size)
        f=audit_sieve(lo,hi)[::2]
        field[(lo-3)//2:(lo-3)//2+len(f)]=f
    errors+=int(field_sha(field)!=result['prefix_sha'])
    other=gap_metrics(field,result['seam_coordinates'],size)
    errors+=sum(x!=y or x['FI_remaining_after_guarding_both_endpoints']!=0
                for x,y in zip(other,result['stitched']))
    return {'audited_dense_domains':len(result['wide'])+len(result['cubic']),
            'audited_shells':shell_checks,'audited_prefix':size,'audited_carriers':len(other),
            'soundness_violations':errors}


if __name__=='__main__':
    run('b2_t2',build,audit,{'wide':list(range(20,465)),'cubic':list(range(1,201))+[300,464,1000],
                            'legendre':[11,1000,10561,50000,100000,1000000],'X':100_000_000},
        {'wide':[20,50],'cubic':[1,2,3,20],'legendre':[1000],'X':250_000})
