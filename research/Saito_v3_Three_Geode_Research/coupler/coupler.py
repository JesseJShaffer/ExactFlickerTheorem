"""Finite matching of three separate sections on the fourth-root rough carrier."""
from argparse import ArgumentParser
from array import array
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import gcd, isqrt, prod
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
SCALE = 10**55
CONDUCTORS = (163,427,907,1483,2683,5923)
MODELS = ('chi','lambda')

def factors(n):
    answer = []
    p = 2
    while p*p <= n:
        while n%p == 0:
            answer.append(p)
            n //= p
        p = 3 if p==2 else p+2
    if n>1:
        answer.append(n)
    return answer

def next_primes(x,k):
    out=[]
    p = x+1 if x%2==0 else x+2
    while len(out)<k:
        if all(p%q for q in range(3,isqrt(p)+1,2)):
            out.append(p)
        p+=2
    return out

def alphabet(d):
    y = d*d
    return sorted({p for low in (y,2*y,d*y,2*d*y) for p in next_primes(low,4)})

def subset_records(seed,y,z):
    for count in range(1,4):
        for fs in combinations_with_replacement(seed,count):
            n=prod(fs)
            yield fs,n,y<n<=z

def complete_records(d):
    y,z=d*d,d**8
    least = array('I',range(z+2))
    for p in range(2,isqrt(z+1)+1):
        if least[p]==p:
            for n in range(p*p,z+2,p):
                if least[n]==n:
                    least[n]=p
    liou = array('b',[0,1])
    for n in range(2,z+2):
        liou.append(-liou[n//least[n]])
    def records():
        for n in range(y+1,z+1):
            if least[n]<=y:
                continue
            fs=[]
            k=n
            while k>1:
                p=least[k]
                fs.append(p)
                k//=p
            yield tuple(fs),n,True
    return records(),liou

def ticks_add(cell,a,b):
    lo,rem=divmod(a*SCALE,b)
    cell[0]+=lo
    cell[1]+=lo+(rem!=0)

def margin(masses):
    """Outward tick bounds for min_i 2 min(L_i,R_i)/(L_i+R_i)."""
    lows=[]; highs=[]
    for l,r in masses:
        if l[1]+r[1]==0:
            continue
        lows.append(2*min(l[0],r[0])*SCALE//(l[1]+r[1]))
        t=2*min(l[1],r[1])*SCALE
        highs.append(min(SCALE,-((-t)//(l[0]+r[0]))) if l[0]+r[0] else SCALE)
    return [min(lows),min(highs)] if lows else None

def px(factors0,chi):
    coeff=raw=1
    for p,e in factors0.items():
        s=chi(p)
        u=sum(s**j for j in range(e+1))
        v=sum(s**j for j in range(e-1)) if e>=2 else 0
        raw*=u
        coeff*=u-v
    direct=(2**len(factors0) if all(chi(p)==1 for p in factors0) else 0)
    assert coeff==direct
    return raw,coeff

def right_section(a, r1_num, rad, liou_model, chi, signed_shift):
    control=2
    shifted=1+(signed_shift(a) if liou_model else chi((a-1)*(a+1)))
    return r1_num*control, r1_num*shifted, rad

def face(fs):
    if len(fs)==1: return 'P-A'
    if len(fs)==2: return 'SQ-A' if fs[0]==fs[1] else 'P-2'
    if fs[0]==fs[-1]: return 'cube'
    return 'Q_sq' if fs[0]==fs[1] or fs[-2]==fs[-1] else 'P-3'

def classify(d,full=False):
    y,z=d*d,d**8
    d_primes=factors(d)
    assert d%4==3 and len(d_primes)==len(set(d_primes))
    tables = [{x*x%p for x in range(1,p)} for p in d_primes]
    def chi(n):
        sign=1
        for p,table in zip(d_primes,tables):
            r=n%p
            if r==0: return 0
            sign*=1 if r in table else -1
        return sign
    seed=[] if full else alphabet(d)
    if full:
        records,liou=complete_records(d)
        signed_shift = lambda a: liou[a-1]*liou[a+1]
    else:
        records=subset_records(seed,y,z)
        @lru_cache(None)
        def signed_shift(a):
            return (-1)**(len(factors(a-1))+len(factors(a+1)))
    factorials = [1]
    while factorials[-1]<=z:
        factorials.append(factorials[-1]*(len(factorials)+1))
    incidence=Counter()
    q3=Counter()
    excluded=Counter()
    overlaps=defaultdict(lambda: [0,0,0])
    money=defaultdict(lambda: [0,0])
    exact=defaultdict(Fraction)
    digest=hashlib.sha256()
    rank1_split=[]
    n_full=sum(1 for p in seed if chi(p)==1)
    for fs,n,inside in records:
        label=face(fs)
        if not inside:
            excluded[label]+=1
            continue
        a,b=fs[0],fs[-1]
        delta=bisect_right(factorials,b)-bisect_right(factorials,a)
        sector=0 if n%12 in (1,11) else 1
        # Native full FLog is log on positives. b/a encodes its offset injectively.
        g=gcd(a,b)
        offset=(b//g,a//g)
        delta_bin=0 if offset==(1,1) else (1 if delta==0 else 2)
        incidence[label]+=1
        incidence['total']+=1
        incidence['strict_square']+=int(n<=y*y)
        incidence['offdiag_same_band']+=int(a<b and not delta)
        incidence['offdiag_cross_band']+=int(a<b and delta>0)
        digest.update((str(n)+' '+','.join(map(str,fs))+' '+str(offset)+'\n').encode())
        f=Counter(fs)
        rad=prod(f)
        u1=prod(p-1 for p in f)
        u2=prod((p-1)*(p+1) for p in f)
        if chi(a)==-1 and chi(n//a)==-1:
            q3['total']+=1
            q3['strict_square']+=int(n<=y*y)
        if not full and label=='P-A' and chi(a)==1:
            rank1_split.append(a)
        for model in MODELS:
            liou_model=model=='lambda'
            raw,left=px(f,(lambda p:-1) if liou_model else chi)
            rc,rs,rd = right_section(a,u1,rad,liou_model,chi,signed_shift)
            shift = rs//u1
            assert rd==rad
            # The left section carries true primitive coefficients; the right section
            # carries the two kFlexp Euler marks and control/shifted sources.
            # A shared mark u2/rad^2 may be lifted or divided out at every address.
            key=(model,label,sector,delta,delta_bin)
            pair=overlaps[key]
            pair[0]+=int(left>0)
            pair[1]+=int(shift>0)
            pair[2]+=int(left>0 and shift>0)
            ticks_add(money[model,'all','raw'],raw,n)
            ticks_add(money[model,'all','mobius_debit'],raw-left,n)
            ticks_add(money[model,'all','left'],left,n)
            ticks_add(money[model,'all','marked_left'],u2*left,rad*rad*n)
            ticks_add(money[model,'all','marked_right'],u1*u2*shift,rad**3*n)
            ticks_add(money[model,'all','right'],u1*shift,rad*n)
            ticks_add(money[model,'all','control'],rc,rad*n)
            by_species=(model,'species',label)
            for op,num,den in (('L',left,n),('R',rs,rd*n)):
                ticks_add(money[by_species+(op,)],num,den)
                if n<=y*y:
                    ticks_add(money[model,'strict_square',op],num,den)
            if n<=y*y and rs:
                q3[model+'_right_active_in_strict_square']+=1
            if label=='Q_sq':
                ticks_add(money[model,'qsq','left'],left,n)
                ticks_add(money[model,'qsq','right'],u1*shift,rad*n)
                continue
            for axis,val,den in (('L',left,n),('square',rc,rad*n),
                                 ('shift',u1*shift,rad*n)):
                ticks_add(money[model,'sectors',sector,delta_bin,axis],val,den)
                if not full:
                    exact[model,sector,delta_bin,axis]+=Fraction(val,den)
    assert q3['strict_square']==0
    def combined(m,i,j,axis):
        if j is not None:
            return money[m,'sectors',i,j,axis]
        return [sum(money[m,'sectors',i,k,axis][t] for k in range(3)) for t in range(2)]
    out={}
    for model in MODELS:
        m=model
        joint=[v for k,v in overlaps.items() if k[0]==m]
        out[m]={'coarse_cartesian_pairs':sum(l*r for l,r,w in joint),
                'matched_positive_addresses':sum(w for l,r,w in joint),
                'deleted_incompatible_pairs':sum(l*r-w for l,r,w in joint),
                'full_ticks':{k:money[m,'all',k] for k in ('raw','mobius_debit','left','right','control','marked_left','marked_right')},
                'deleted_Qsq_ticks':{k:money[m,'qsq',k] for k in ('left','right')}}
        out[m]['species_mass_ticks']={lab:{axis:money[m,'species',lab,axis] for axis in ('L','R')}
                                       for lab in ('P-A','P-2','SQ-A','P-3','Q_sq','cube')}
        out[m]['strict_square_mass_ticks']={axis:money[m,'strict_square',axis] for axis in ('L','R')}
        lm,rm=(money[m,'all',side] for side in ('left','right'))
        dl,dr=(money[m,'qsq',side] for side in ('left','right'))
        out[m]['excised_signed_discrepancy_ticks']=[lm[0]-rm[1]-dl[1]+dr[0],lm[1]-rm[0]-dl[0]+dr[1]]
        for axis in ('square','shift'):
            pairs=[(combined(m,i,None,'L'),combined(m,i,None,axis)) for i in range(2)]
            refined=[(combined(m,i,j,'L'),combined(m,i,j,axis)) for i in range(2) for j in range(3)]
            projected=out[m][axis]={'margin_ticks':margin(pairs),'flog_refined_margin_ticks':margin(refined),
                                    'flog_sector_mass_ticks':refined}
            if not full:
                eq=[(exact[m,i,j,'L'],exact[m,i,j,axis]) for i in range(2) for j in range(3)]
                coarse=[tuple(sum(pair[s] for pair in eq[3*i:3*i+3]) for s in range(2)) for i in range(2)]
                for name,channels in (('margin',coarse),('flog_refined_margin',eq)):
                    q=min(2*min(l,r)/(l+r) for l,r in channels if l+r)
                    bounds=projected[name+'_ticks']
                    assert bounds[0] <= q*SCALE <= bounds[1]
                    projected[name+'_rational']=[q.numerator,q.denominator]
        # Independently re-multiply Euler coefficients over the selected split alphabet.
        if not full:
            seq=rank1_split if m=='chi' else []
            assert m!='chi' or len(seq)==n_full
            remass=[0,0]
            count=0
            for fs,n,inside in subset_records(seq,y,z):
                if inside:
                    ticks_add(remass,2**len(set(fs)),n)
                    count+=1
            assert remass==money[m,'all','left']
            out[m]['re_multiplied_left_mass_ticks']=remass
            out[m]['split_monomials_inside_clip']=count
    return {'D':d,'Y':y,'Z':z,'coverage':'entire fourth-root rough window' if full else 'generated subsemigroup, all ranks within clip',
            'seed_primes':seed,'counts':dict(incidence),'excluded_above_Z':dict(excluded),
            'Q3_character_counts':dict(q3),'physical_address_sha256':digest.hexdigest(),'sections':out}

def run():
    return {'tick_scale':SCALE,'coordinate':'a=LPF(n), b=GPF(n); native FLog offset log(b/a) encoded by reduced b/a; factorial-band step separate; upper endpoint inclusive',
            'six_conductors':[classify(d) for d in CONDUCTORS],
            'small_complete':classify(7,True)}

if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    opts=parser.parse_args()
    encoded=json.dumps(run(),indent=2)+'\n'
    path=ROOT/'coupler_receipt.json'
    if opts.write: path.write_text(encoded)
    else:
        assert encoded==path.read_text()
        print('Physical three-Geode coupler, six subsemigroups and complete D=7: PASS')
