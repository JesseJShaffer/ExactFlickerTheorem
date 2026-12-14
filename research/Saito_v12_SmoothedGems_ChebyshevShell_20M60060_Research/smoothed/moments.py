"""Per-degree weighted discrepancies, independently checked divisor-set transpose."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import isqrt,prod
from hashlib import sha256
from windows import FACES, WINDOWS, coordinates, fracstr, primes_to, progression, window

BASE=(100,250,500,1000,2000,5000,10000)
DUAL=(120,250,500,1000)
HEAD=primes_to(53)
COMMON=prod(HEAD)
PRODUCTS=tuple(tuple(prod(a) for a in combinations(HEAD,k)) for k in range(8))


def stats(n,name,dual):
    blocks,w=window(n,name); L=2*n; low=n*n; top=low+L
    mass=sum(w); assert progression(blocks,1,0)==mass
    columns=[]; max_int=0; fingerprint=sha256()
    for D in range(1,L+1):
        s=progression(blocks,D,-low); first=1+(-low-1)%D
        assert s==sum(w[first::D]); columns.append(s)
        tick=abs(D*s-mass); assert tick<=D*((tick+D-1)//D)
        max_int=max(max_int,(tick+D-1)//D)
        fingerprint.update(f'{D},{s},{tick}\n'.encode())
    # Each cell records cardinality, actual, expected, and unsigned discrepancy.
    aggregate=[[[0,0,0,0] for _ in range(4)] for k in range(8)]
    sliced=defaultdict(lambda:[0,0,0,0,0])
    for k,bank in enumerate(PRODUCTS):
        for D in bank:
            q=top//D; u=q*D-low; zone=0 if D<=L else 1 if D*D<=n**3 else 2 if q else 3
            if D<=L: actual=columns[D-1]
            elif u>0:
                assert u<=L and q; actual=w[u]; coordinates(low+u,D)
            else: actual=0
            expected=mass*(COMMON//D); gap=actual*COMMON-expected
            a=aggregate[k][zone];a[0]+=1;a[1]+=actual*COMMON;a[2]+=expected;a[3]+=abs(gap)
            if dual and zone and k<=5:
                for idx,label in enumerate(('G3','G5')):
                    c=FACES[label][k] if k<len(FACES[label]) else 0
                    if not c: continue
                    s=sliced[label,zone,q];s[0]+=c*actual*COMMON;s[1]+=c*expected;s[2]+=abs(c*gap);s[3]+=1;s[4]+=(c*gap)**2
    results={}; dualrows={}
    for label,coeff in FACES.items():
        unit=coeff[0]*mass*COMMON; zones=[]
        for zone in range(4):
            actual=sum(c*aggregate[k][zone][1] for k,c in enumerate(coeff))
            main=sum(c*aggregate[k][zone][2] for k,c in enumerate(coeff))
            loss=sum(abs(c)*aggregate[k][zone][3] for k,c in enumerate(coeff))
            zones.append((actual,main,actual-main,loss))
        norm_main=sum(a[1] for a in zones); assert norm_main>0
        total_actual=sum(a[0] for a in zones)
        byrank=0; integer_rough=0
        for u in range(1,L+1):
            rank=sum((low+u)%p==0 for p in HEAD);x=1; value=coeff[0]
            for j in range(1,min(rank,len(coeff)-1)+1):
                x=x*(rank-j+1)//j; value+=x*coeff[j]
            byrank+=w[u]*value; integer_rough+=w[u]*(rank==0)
        assert byrank*COMMON==total_actual and byrank<=coeff[0]*integer_rough
        results[label]={'small_L1_over_main':fracstr(zones[0][3],norm_main),
             'small_margin_over_unit':fracstr(norm_main-zones[0][3],unit),
             'small_signed_over_unit':fracstr(zones[0][2],unit),
             'large_signed_over_unit':fracstr(sum(a[2] for a in zones[1:]),unit),
             'large_L1_over_unit':fracstr(sum(a[3] for a in zones[1:]),unit),
             'canonical_main_over_unit':fracstr(norm_main,unit),
             'actual_over_unit':fracstr(total_actual,unit),'rough_weight':integer_rough}
        if dual and label in ('G3','G5'):
            ds=[]; pairs={}
            for zone in (1,2,3):
                items=sorted((q,s) for (lbl,z,q),s in sliced.items() if z==zone and lbl==label)
                sub=sum((s[0]-s[1] for q,s in items),0); assert sub==zones[zone][2]
                # Independent transpose, using only actual physical small-cofactor intervals.
                hit=0
                for q in range(1,top//(L+1)+1):
                    for D in range(max(L+1,low//q+1),top//q+1):
                        if (1 if D*D<=n**3 else 2)!=zone:continue
                        rem=D;k=0
                        for p in HEAD:
                            if rem%p==0:rem//=p;k+=1
                        if rem==1 and k<len(coeff): hit+=coeff[k]*w[q*D-low]
                assert hit*COMMON==zones[zone][0]
                ds.append({'zone':zone+1,'impossible':zone==3,'term_L1':str(zones[zone][3]),
                           'after_within_q_L1':str(sum(abs(s[0]-s[1]) for _,s in items)),
                           'signed':str(sub),'dual_weighted_hit':str(hit),'slices':len(items),
                           'by_q':[[q,*map(str,s[:3]),s[3],str(s[4])] for q,s in items]})
            terms=[s for (lbl,zone,q),s in sliced.items() if lbl==label]
            signed=sum(s[0]-s[1] for s in terms);square=sum(s[4] for s in terms)
            unsigned=sum(s[2] for s in terms);hits=sum(s[3] for s in terms)
            q_scores=defaultdict(int)
            for (lbl,zone,q),s in sliced.items():
                if lbl==label:q_scores[q]+=s[0]-s[1]
            q_square=sum(v*v for v in q_scores.values())
            assert signed==sum(q_scores.values())
            dualrows[label]={'common_normalizer':str(unit),'zones':ds,
                'root_scale':{'term_count':hits,'signed_over_unit':fracstr(signed,unit),
                  'signed_square_over_sum_term_squares':fracstr(signed**2,square),
                  'signed_square_over_sum_q_squares':fracstr(signed**2,q_square),
                  'signed_square_over_equal_amplitude_reference':fracstr(hits*signed**2,unsigned**2),
                  'shell_width_times_normalized_signed_square':fracstr(2*n*signed**2,unit**2)}}
    species=defaultdict(lambda:[0,0])
    for u in range(1,L+1):
        m=low+u; owner=next((p for p in HEAD if m%p==0),0)
        half='lower' if u<n else 'seam' if u==n else 'upper'
        ch=0 if m%2==0 else (1 if m%4==1 else -1)
        k=f'{half}/{ch}/{owner}';species[k][0]+=1;species[k][1]+=w[u]
        if owner:coordinates(m,owner)
    assert sum(v[0] for v in species.values())==L and sum(v[1] for v in species.values())==mass
    return {'evidence_class':'CERTIFIED_FINITE','pronic_chiral_first_owner':dict(species),'weight_mass':mass,'checked_progressions':L,
            'max_integer_error_bound':max_int,'progression_sha256':fingerprint.hexdigest(),
            'faces':results,'dual':dualrows}

def run():
    cases={}; choices={}
    for n in sorted(set(BASE+DUAL)):
        rows={name:stats(n,name,n in DUAL) for name in WINDOWS};cases[str(n)]=rows
        for f in FACES:
            box=rows['W0']['faces'][f]; factors={}
            for family in ('FT1','FT2'):
                opts=[(F(r['faces'][f]['small_L1_over_main']), abs(F(r['faces'][f]['large_signed_over_unit'])),F(r['faces'][f]['large_L1_over_unit']),name) for name,r in rows.items() if name.startswith(family)]
                pareto=[v[-1] for v in opts if not any(all(a<=b for a,b in zip(z[:3],v[:3])) and z[:3]!=v[:3] for z in opts)]
                safe_signed=[v for v in opts if v[1]<=abs(F(box['large_signed_over_unit']))]
                safe_l1=[v for v in safe_signed if v[2]<=F(box['large_L1_over_unit'])]
                factors[family]={'all_three_objectives_pareto':pareto,'minimum_small':min(opts)[-1],
                    'minimum_small_subject_to_signed':min(safe_signed)[-1] if safe_signed else None,
                    'minimum_small_subject_to_both':min(safe_l1)[-1] if safe_l1 else None}
            choices[f'{n}/{f}']=factors
    return {'evidence_class':'CERTIFIED_FINITE','head':HEAD,'physical_cases':cases,'choices':choices}
