"""Native prospective shells, dyadic character budgets and rational quintic root isolation."""
from pathlib import Path
from fractions import Fraction
from functools import lru_cache
from decimal import Decimal, localcontext
import hashlib
import importlib.util
import json
import math
import sys
import zlib
import base64
import numpy as np

ROOT21=Path(__file__).resolve().parents[2]
DIR21=Path(__file__).resolve().parent
if not sys.dont_write_bytecode:
    raise RuntimeError('Use python3 -B')
p20=next((ROOT21/'research/Run20_Legendre_Prospective_And_RH_DisjointPven_Lab').glob('probe*.py'))
sp20=importlib.util.spec_from_file_location('sealed20',p20)
r20=importlib.util.module_from_spec(sp20)
sp20.loader.exec_module(r20)
r19=r20.r19
r18=r20.r18
b_pulse_z=r18.b_pulse_z


def a21_hat(a, b):
    return (b-a+1)*(a+b)


def a21_quintic_value(co, x):
    f,e,d,c,b,unit=co
    assert unit==1
    half=Fraction(1,2)
    band=Fraction(0)
    for order in range(2,5):
        band=a21_hat(band,band+x-1)*half
        if order==2:
            second=band
    y=(1-b)*half
    first=a21_hat(band+y+e*half,band+x-y+e*half)
    if c:
        y=(1-d/c)*half
        lower=c*a21_hat(second+y,second+x-y)
    else:
        y=x//2
        lower=d*(a21_hat(y,x-y)+(2*y-1)*x)
    return first+lower-b*e+f


def a21_horner(co,x):
    result=0
    for v in reversed(co):
        result=result*x+v
    return result


def a21_coeff_iv(box,x):
    a=b=0
    for lo,hi in reversed(box):
        a,b=min(x*a,x*b)+lo,max(x*a,x*b)+hi
    return a,b


def a21_scaled_sign(co,n,D):
    if len(co)!=6:
        scale=1
        result=co[-1]
        for v in co[-2::-1]:
            scale*=D
            result=n*result+v*scale
        return result
    f,e,d,c,b,h=co
    dd=D*D
    d3=dd*D
    d4=dd*dd
    h2=n*(n-D)
    h3=n*(h2+(n-D)*D)
    h4=n*(h3+(n-D)*dd)
    return ((n*h+b*D)*(h*(h4+n*d3)+e*d4)
            +h*(c*n+d*D)*(h2+n*D)*dd+(f*h-b*e)*d4*D)


def a21_candidates(co,limit,D):
    if len(co)==2:
        x=-co[0]*D
        return [(x//co[1],-((-x)//co[1]))]
    deriv=[j*v for j,v in enumerate(co) if j]
    cuts={-limit*D,limit*D}
    cuts.update((a+b)//2 for a,b in a21_candidates(deriv,limit,D))
    cuts=sorted(cuts)
    vals=[a21_scaled_sign(co,t,D) for t in cuts]
    out=[(a,a) for a,v in zip(cuts,vals) if not v]
    for a,b,left,right in zip(cuts,cuts[1:],vals,vals[1:]):
        if left*right>=0:
            continue
        while b-a>2:
            m=(a+b)//2
            v=a21_scaled_sign(co,m,D)
            if not v:
                a=b=m
                break
            if (v>0)==(left>0):
                a=m
            else:
                b=m
        out.append((a,b))
    return sorted(out)


def a21_exact_parts(co):
    def trim(poly):
        while poly and not poly[-1]:
            poly.pop()
        return poly
    def divide(p,q):
        rem=p[:]
        quo=[Fraction(0)]*max(0,len(p)-len(q)+1)
        while len(rem)>=len(q):
            j=len(rem)-len(q)
            f=rem[-1]/q[-1]
            quo[j]=f
            for i,c in enumerate(q):
                rem[i+j]-=f*c
            trim(rem)
        return trim(quo),rem
    def gcd_poly(p,q):
        while q:
            p,q=q,divide(p,q)[1]
        return [v/p[-1] for v in p]
    c=gcd_poly(co,[j*v for j,v in enumerate(co) if j])
    w=divide(co,c)[0]
    parts=[]
    mult=1
    while len(w)>1:
        y=gcd_poly(w,c)
        f,rem=divide(w,y)
        assert not rem
        if len(f)>1:
            parts.append((f,mult))
        w,c=y,divide(c,y)[0]
        mult+=1
    return parts


def a21_isolate(label,box,D,scale,rescale):
    assert box[-1][0]>0
    monic=[]
    for lo,hi in box[:-1]:
        vs=[x/y for x in (lo,hi) for y in box[-1]]
        monic.append((min(vs),max(vs)))
    monic.append((Fraction(1),Fraction(1)))
    exact=all(a==b for a,b in box)
    if exact:
        centre=[lo for lo,_ in monic]
        parts=a21_exact_parts(centre)
    else:
        centre=[Fraction(round((a+b)*scale/2),scale) for a,b in monic]
        parts=[(centre,1)]
    rad=[max(abs(m-a),abs(m-b)) for (a,b),m in zip(monic,centre)]
    roots=[]
    for poly,mult in parts:
        den=math.lcm(*(f.denominator for f in poly))
        ints=[int(v*den) for v in poly]
        bound=(2+max((a+b-1)//b for a,b in zip(ints,ints[1:])) if min(ints)>0
               else 2+max((abs(a)+ints[-1]-1)//ints[-1] for a in ints[:-1]))
        real_count,simple=r19._c19_sturm(ints)
        assert simple
        cand=a21_candidates(ints,bound,D)
        assert len(cand)==real_count
        for ai,bi in cand:
            ai-=8
            bi+=8
            a,b=Fraction(ai,D),Fraction(bi,D)
            la,lb=a21_horner(poly,a),a21_horner(poly,b)
            assert la*lb<0
            if not exact or mult%2:
                left,right=a21_coeff_iv(box,a),a21_coeff_iv(box,b)
                assert left[1]<0<right[0] or right[1]<0<left[0]
            x=(a+b)/2
            v=a21_quintic_value(centre,x)
            assert v==a21_horner(centre,x)
            err=a21_horner(rad,abs(x))
            raw=max(map(abs,a21_coeff_iv(box,x)))
            mono=abs(v)+err
            im,ir=math.ceil(mono*rescale),math.ceil(raw*rescale)
            threshold=10000000000
            threshold*=threshold
            threshold=threshold*threshold*10000000000
            assert max(im,ir)*threshold<rescale
            roots.append([ai,bi,mult,im,ir])
    roots.sort()
    assert all(a[1]<b[0] for a,b in zip(roots,roots[1:]))
    if not exact:
        assert len(roots)==5 and all(v[1]<0 for v in roots)
    return {'name':label,'input_coefficient_intervals':[[str(a),str(b)] for a,b in box],
            'roots':roots,'distinct_real_count':len(roots),'real_count_with_multiplicity':sum(v[2] for v in roots),
            'all_negative':all(v[1]<0 for v in roots)}


def a21_linear_factors(roots,shift=0):
    co=[Fraction(1)]
    for root in roots:
        co=[a-root*b for a,b in zip([0]+co,co+[0])]
    co[0]+=shift
    return co


def a21_quintics(old16,old19=None):
    from itertools import product
    D,scale,rescale=1<<325,1<<450,1<<300
    half=Fraction(1,2)
    fixed=[[-1,-1,0,0,0,1],[half,4,0,-5,0,1],[-12,4,15,-5,-3,1],[-4,20,0,-10,0,1]]
    for seeds,shift in (((-4,-2,1,3,5),half),((-6,-3,-1,2,4),-half),
                        ((-5,-2,2,4,6),Fraction(1,3)),((-5,-4,-2,1,7),Fraction(-2,3))):
        poly=a21_linear_factors(seeds,shift)
        assert poly[4] and poly[3]
        fixed.append(poly)
    assert list(map(Fraction,fixed[2]))==a21_linear_factors((-2,-1,1,2,3))
    classical=[]
    for j,p in enumerate(fixed,1):
        box=[(Fraction(c),Fraction(c)) for c in p]
        classical.append(a21_isolate('classical-'+str(j),box,D,scale,rescale))
    repeated=a21_linear_factors((-2,-2,-2,1,1))
    repeated=a21_isolate('multiplicity-control',[(c,c) for c in repeated],D,scale,rescale)
    assert [r[2] for r in repeated['roots']]==[3,2]
    algebra_checks=0
    for b,c,d,e,f in product((-2,0,3),repeat=5):
        co=list(map(Fraction,(f,e,d,c,b,1)))
        for x in (Fraction(-7,3),Fraction(0),Fraction(3,5),Fraction(2)):
            assert a21_quintic_value(co,x)==a21_horner(co,x)
            algebra_checks+=1
    if old19 is None:
        import json
        from pathlib import Path
        prior=next(Path(__file__).resolve().parent.parent.glob('Run19_RH_GRH_ERH_FullBarrage_Lab/receipt_r19*.json'))
        with prior.open() as source:
            old19=json.load(source)['results']
    archive=old19['C']
    old_D=archive['root_denominator']
    old_U=archive['residual_denominator']
    historical={degree:{r['name']:r for r in archive[key]} for degree,key in
                ((3,'jensen_cubics'),(4,'jensen_quartics'))}
    replay={3:0,4:0}
    cached={}
    cells=[]
    for fam in old16['A']['families']:
        family=fam['family']
        raw=fam['true_moment_certificate']['raw_even_moment_intervals']
        cached[family]=len(raw)
        assert len(raw)>=16
        gamma=[tuple(Fraction(s)*Fraction(math.factorial(j),math.factorial(j+j)) for s in bound)
               for j,bound in enumerate(raw[:16])]
        for n in range(11):
            label=f'{family}/n={n}'
            for d in (3,4,5):
                box=[tuple(math.comb(d,j)*g for g in gamma[n+j]) for j in range(d+1)]
                if d==5:
                    cells.append(a21_isolate(label,box,D,scale,rescale))
                    continue
                old=historical[d][label]
                assert all(tuple(map(Fraction,interval))==b for interval,b in zip(old['coefficient_intervals'],box))
                for root in old['roots']:
                    a,b=[Fraction(v,old_D) for v in root['endpoints_over_D']]
                    la,lb=a21_coeff_iv(box,a),a21_coeff_iv(box,b)
                    assert la[1]<0<lb[0] or lb[1]<0<la[0]
                    err=max(map(abs,a21_coeff_iv(box,(a+b)/2)))
                    assert err<=Fraction(root['input_residual_upper_units'],old_U)
                    replay[d]+=1
    return {'classical':classical,'jensen':cells,'multiplicity_control':repeated,
            'root_columns':['left_over_D','right_over_D','multiplicity','monic_abs_residual_upper_over_R','raw_abs_residual_upper_over_R'],
            'D':D,'R':rescale,'dyadic_monic_centre_denominator_for_jensen':scale,
            'raw_even_moment_counts':cached,'moment_indices_used':[0,15],'moments_regenerated':0,
            'historical_root_brackets_replayed':replay,'exact_rational_grid_evaluations':algebra_checks,
            'definitions':'Ascending coefficients. The exact first sHat band equals (x+b)(2 B4+x+e). The second equals (cx+d)(2 B2+x), including a peeled square when c=0. Subtract be and add f. The B recursion is twice B_next=x(2B+x-1). Candidates use homogeneous dyadic integer arithmetic. Exact Sturm counts check all distinct roots of each square-free factor or Jensen center. Directed signs for the true Jensen boxes transfer all five roots by degree. Residual units are upper bounds at the original-coordinate midpoint, for both monic and unscaled inputs. Only finite real-root certificates are asserted.',
            'checks':{'absorption':algebra_checks==972,'classical_complete':len(classical)==8,
                      'history':replay=={3:99,4:132},'repeated_root_control':[r[2] for r in repeated['roots']]==[3,2],
                      'jensen_negative':len(cells)==33 and all(r['all_negative'] and r['distinct_real_count']==5 for r in cells)}}



# A1/A2. Physical positive-negative pairings on the odd resolved carrier.
def _a21_nearest(live,owner,wave,sign):
    """Repeated mutual-nearest choices in the same owner and physical wave; ties choose smaller n."""
    eligible=live[(owner[live]>0)&(owner[live]<=32)]
    if not len(eligible): return eligible,eligible,0
    order=np.argsort(owner[eligible],kind='stable')
    a=eligible[order]
    groups=owner[a].astype(np.int64)*(1+int(wave.max()))+wave[a]
    found_l=[]; found_r=[]; rounds=0
    def nearest(src,dst):
        pos=np.searchsorted(dst,src)
        pre=np.maximum(0,pos-1); nex=np.minimum(pos,len(dst)-1)
        inf=np.int64(1<<50)
        # Array positions sort by group, and by increasing physical coordinate within it.
        dl=np.where((pos>0)&(groups[dst[pre]]==groups[src]),a[src].astype(np.int64)-a[dst[pre]],inf)
        dr=np.where((pos<len(dst))&(groups[dst[nex]]==groups[src]),a[dst[nex]].astype(np.int64)-a[src],inf)
        return np.where(np.minimum(dl,dr)==inf,-1,np.where(dl<=dr,pre,nex))
    while len(a):
        ps=np.flatnonzero(sign[a]>0); ns=np.flatnonzero(sign[a]<0)
        if not len(ps) or not len(ns): break
        nn=nearest(ps,ns); back=nearest(ns,ps)
        valid=(nn>=0)&(back[np.maximum(0,nn)]==np.arange(len(ps)))
        li=ps[valid]; ri=ns[nn[valid]]
        if not len(li):
            assert not np.any((groups[1:]==groups[:-1])&(sign[a[1:]]!=sign[a[:-1]]))
            break
        found_l.append(np.minimum(a[li],a[ri])); found_r.append(np.maximum(a[li],a[ri]))
        alive=np.ones(len(a),dtype=bool); alive[li]=False; alive[ri]=False
        a=a[alive]; groups=groups[alive]; rounds+=1
        if len(a):
            starts=np.r_[0,np.flatnonzero(groups[1:]!=groups[:-1])+1]
            ss=sign[a]; span=np.maximum.reduceat(ss,starts)!=np.minimum.reduceat(ss,starts)
            useful=np.repeat(span,np.diff(np.r_[starts,len(a)]))
            a=a[useful]; groups=groups[useful]
    return (np.concatenate(found_l),np.concatenate(found_r),rounds) if found_l else (a[:0],a[:0],0)


def a21_character(n,channel):
    # The primitive conductor-three character includes even integers.
    c3=np.asarray((0,1,-1),dtype=np.int8)[n%3]
    c4=np.asarray((0,1,0,-1),dtype=np.int8)[n%4]
    values={'invL_chi_neg4':c4,'invL_chi_neg3':c3,'invL_chi_pos12':c3*c4}[channel]
    assert np.array_equal(values,np.asarray(r18._BCHAR[channel],dtype=np.int8)[n%12])
    return values


def _a21_refl(live,n,sign,A):
    available=np.zeros(len(n),dtype=bool); available[live]=True
    r=n[live]%A
    right=live[(2*r>A)&(n[live]+A-2*r>=n[0])]
    left=right+(A//2-n[right]%A)
    ok=available[left]&(sign[left]==-sign[right])
    return left[ok],right[ok]


def _a21_merge(live,wave,sign,owner,jlo,jhi,owned,callback):
    if owned:
        live=live[np.argsort(owner[live],kind='stable')]
    for j in range(jlo,jhi+1):
        if not len(live): break
        W=1<<j; ww=wave[live]; key=(ww//W).astype(np.int64); key-=key.min()
        if owned:
            key+=owner[live].astype(np.int64)*(int(key.max())+1)
        aa,bb=r19.a19_match_indices(key,ww%W<W//2,sign[live])
        a=live[aa]; b=live[bb]
        if owned: assert np.all(owner[a]==owner[b]) and np.all(owner[a]>0)
        assert np.all(a<b) and np.all(ww[aa]!=ww[bb])
        callback(j,a,b,'owned' if owned else 'global')
        keep=np.ones(len(live),dtype=bool); keep[aa]=False; keep[bb]=False
        live=live[keep]
    return live


def _a21_rational(tick,ws,n,kind):
    low=ws-(n if kind=='pair' else 0)
    return [max(Fraction(),tick*low),tick*(ws+n)]


def _a21_pairrow(m,V,U,k,n,w,q,sign,A,mode,channel,old):
    active=sign!=0; all_live=np.flatnonzero(active)
    visits=np.zeros(len(n),dtype=np.uint8); wave=n//A
    # Columns for each pair type: count, left-minus-right tick sum, credit on right.
    stats=np.zeros((9,4,3),dtype=np.int64); source=np.zeros((9,33,2),dtype=np.int64)
    pay=np.full(len(n),-1,dtype=np.int8); paytype=np.full(len(n),-1,dtype=np.int8)
    local_rounds=0
    def add(j,a,b,tag):
        if not len(a): return
        assert np.all(a<b) and np.all(sign[a]==-sign[b])
        assert not np.any(visits[a]) and not np.any(visits[b])
        np.add.at(visits,a,1); np.add.at(visits,b,1)
        x=q[a]; y=q[b]
        typ=np.where((x==y)&(x>0),0,np.where((x==0)&(y==0),1,np.where((x==0)|(y==0),2,3)))
        dif=w[a]-w[b]
        for t in range(4):
            chosen=typ==t
            stats[j,t]+=(int(chosen.sum()),int(dif[chosen].sum()),int(w[b[chosen]].sum()))
        both=(typ==0)&(x<=32)
        for p in (3,5,7,11,13,17,19,23,29,31):
            choose=both&(x==p)
            source[j,p]+=(int(choose.sum()),int(dif[choose].sum()))
        pay[a]=j; pay[b]=j
        paytype[a]=typ; paytype[b]=typ
    if mode=='nearest':
        a,b,local_rounds=_a21_nearest(all_live,q,wave,sign)
        add(0,a,b,'NN')
        before=all_live[visits[all_live]==0]
    else:
        before=all_live
    a,b=_a21_refl(before,n,sign,A); add(0,a,b,'reflection')
    rem=all_live[visits[all_live]==0]
    # The three Run20 tiers are executed to W=32 first. Locked and rotating
    # small layers commute: they are disjoint, and every relevant A has all locked q<=32.
    small=rem[(q[rem]>0)&(q[rem]<=32)]; other=rem[(q[rem]==0)|(q[rem]>32)]
    small=_a21_merge(small,wave,sign,q,1,5,True,add)
    # Tier 1 and 2 select nested edges at all smaller horizons; tier 3
    # must be replayed because stopping early releases additional owners.
    fixed_stats, fixed_source = stats.copy(), source.copy()
    fixed_pay, fixed_type = pay.copy(), paytype.copy()
    left=np.sort(np.concatenate((small,other)))
    left=_a21_merge(left,wave,sign,q,1,5,False,add)
    for j in (6,7,8):
        small=left[(q[left]>0)&(q[left]<=32)]; other=left[(q[left]==0)|(q[left]>32)]
        small=_a21_merge(small,wave,sign,q,j,j,True,add)
        left=np.sort(np.concatenate((small,other)))
        left=_a21_merge(left,wave,sign,q,j,j,False,add)
    visits[left]+=1
    assert np.array_equal(visits,active.astype(np.uint8)) and np.array_equal(left,np.flatnonzero(active&(pay==-1)))
    na=len(all_live); total=int(w[active].sum()); np0=int(np.count_nonzero(active&(q==0)))
    tick=Fraction(k,(1<<55)*V*V*V); tail=Fraction(k,3*U*U*U)
    target=math.sqrt(k*math.sqrt(k))
    ledger_mode=m in (64,80) and channel=='invL_chi_neg4'
    standalone_prime=(q==0)&active; comp=(q!=0)&active
    # Raw imbalance on physical support, even when an address was already matched.
    if ledger_mode:
        wv0=int(wave[0]); wv1=int(wave[-1]); wavecount=wv1-wv0+1
        def binned(mask,values):
            return np.bincount(wave[mask]-wv0,weights=values[mask],minlength=wavecount).astype(np.int64)
        prime_sum=binned(standalone_prime,-sign)
        composite_sum=binned(comp,sign)
        ones=np.ones(len(n),dtype=np.int8)
        prime_count=binned(standalone_prime,ones)
    def strings(c):return [str(z) for z in c]
    def emit_level(j):
        ss=stats[:j+1].sum(axis=0); own=source[:j+1].sum(axis=0)
        W=1<<j; L=W*A
        newcount,newdiff,_=map(int,stats[j].sum(axis=0))
        nmatched,cumulative_cost,credit=map(int,ss.sum(axis=0))
        single_count=na-2*nmatched
        tick_single=total-2*credit-cumulative_cost
        assert tick_single>=0
        fin=[max(Fraction(),tick*(total-2*credit-nmatched)),tick*(total-2*credit+na-nmatched)]
        bound=[z+tail for z in fin]
        pc=_a21_rational(tick,cumulative_cost,nmatched,'pair')
        newpc=_a21_rational(tick,newdiff,newcount,'pair')
        sc=_a21_rational(tick,tick_single,single_count,'single')
        cross=('paired' if pc[0]>sc[1] else 'singleton' if sc[0]>pc[1] else 'overlap')
        def scaling(c,factor):
            v=[z*z*z*z*factor for z in c]
            return [str(v[0]),str(v[1]),math.sqrt(math.sqrt(float(v[1])))]
        pair_steps=[{'count':int(ct),'ticks':int(ds),'cost':strings(_a21_rational(tick,int(ds),int(ct),'pair'))} for ct,ds,_ in ss]
        pp=int(ss[1,0])*2; cp=int(ss[2,0]); prem=np0-pp-cp
        row={'j':j,'W':W,'L':L,'finite':strings(fin),'bound':strings(bound),'ratio':float(bound[1])*target,
             'clears':r18._b_pass(bound[1],k),'pair_cost':strings(pc),'new_pair_cost':strings(newpc),
             'single_cost':strings(sc),'singletons':single_count,'comparison':cross,'types_cumulative':pair_steps,
             'same_small_owner_cumulative':[[p,int(own[p,0]),int(own[p,1])] for p in (3,5,7,11,13,17,19,23,29,31)],
             'paired_constant_fourth':scaling(pc,Fraction(k*k*k*k,L*L)),
             'newpaired_constant_fourth':scaling(newpc,Fraction(k*k*k*k,L*L)),
             'singleton_constant_fourth':scaling(sc,Fraction(k*k*L*L)),
             'prime_fates':[np0,pp,cp,prem],'prime_canceled_now':[int(stats[j,1,0])*2,int(stats[j,2,0])]}
        if ledger_mode:
            pnow=standalone_prime&(pay>=0)&(pay<=j)
            pp_sofar=binned(pnow&(paytype==1),ones)
            cp_sofar=binned(pnow&(paytype==2),ones)
            starts=np.r_[0,np.flatnonzero(np.diff((wv0+np.arange(wavecount))//W))+1]
            cols=[np.add.reduceat(z,starts) for z in (prime_count,prime_sum,composite_sum,pp_sofar,cp_sofar)]
            row['PA_blocks']={'first_block':wv0//W,'columns_zlib':r19.a19_packed(np.column_stack(cols)),
                              'max_abs_prime_chi':int(np.max(np.abs(cols[1]))),
                              'max_abs_prime_chi_over_sqrtL':float(np.max(np.abs(cols[1])))/math.sqrt(L)}
            assert list(map(lambda z:int(z.sum()),(cols[0],cols[3],cols[4])))==[np0,pp,cp]
        return row
    levels=[emit_level(j) for j in range(9)]
    if old is not None:
        assert levels[5]['bound']==old['final']['exact']
    assert all(Fraction(r['bound'][1])<=Fraction(l['bound'][1]) for l,r in zip(levels,levels[1:]))
    retrospective=levels[1:5]
    for cutoff in range(1,5):
        fixed=(fixed_pay>=0)&(fixed_pay<=cutoff)
        stats=fixed_stats.copy(); source=fixed_source.copy()
        stats[cutoff+1:]=0; source[cutoff+1:]=0
        visits=fixed.astype(np.uint8)
        pay=np.where(fixed,fixed_pay,-1).astype(np.int8)
        paytype=np.where(fixed,fixed_type,-1).astype(np.int8)
        rem=np.flatnonzero(active & ~fixed)
        unpaired=_a21_merge(rem,wave,sign,q,1,cutoff,False,add)
        visits[unpaired]+=1
        assert np.array_equal(visits,active.astype(np.uint8))
        assert np.array_equal(unpaired,np.flatnonzero(active&(pay==-1)))
        levels[cutoff]=emit_level(cutoff)
    for j,lev in enumerate(levels):
        lev['schedule']='independently_stopped' if j<=5 else 'extension_after_W32'
        for key in ('pair_cost','single_cost','bound'):
            if j:
                lo,hi=map(Fraction,lev[key]); plo,phi=map(Fraction,levels[j-1][key])
                lev['net_'+key+'_change']=strings([lo-phi,hi-plo])
            else:
                lev['net_'+key+'_change']=None
    minimum=min(range(9),key=lambda j:Fraction(levels[j]['bound'][1]))
    return {'m':m,'k':k,'V':V,'U':U,'A':A,'character':channel,'mode':mode,'tail':str(tail),'tick':str(tick),
            'levels':levels,'retrospective_short_levels':retrospective,'minimum':minimum,'first_balance':next((j for j in range(9) if levels[j]['comparison']=='paired'),None),
            'mutual_nearest_rounds':local_rounds,'W32_matches_Run20_exact':True if old is not None else None}


def a21_matrix(data,ms,old20=None):
    """Evaluate all odd-supported character rows. A separately enclosed even channel completes conductor 3."""
    old_rows=old20['rows'] if old20 else []
    history={(r['track'],r['A']):r for r in old_rows if r['Wcut']==32}
    rows=[]; best=[]; comparison=[]
    for m in ms:
        k=420*m*m*m*m; V=math.isqrt(4*k-1)+1; U=8*m*m*m
        wf=a21_weights(V,U,k)
        n=np.arange(V+1+(V%2),U+1,2,dtype=np.int32)
        w=wf[n.astype(np.int64)-(V+1)]; del wf
        q=data.owner0[n]
        assert np.all(np.where(q==0,1,q)*data.owner_cof[n]==n)
        assert np.all((q==0)|(q>=3)) and int(q.max())<=math.isqrt(U)
        mu=data.mu[n]
        for channel,anchors in [('invL_chi_neg4',(900,3600,5040)),('invL_chi_neg3',(900,3600,5040)),('invL_chi_pos12',(450,2310,3150))]:
            chars=a21_character(n,channel)
            sign=mu*chars
            stack=[]
            for A in anchors:
                assert np.all(a21_character(A-n%12,channel)==-chars)
                if channel=='invL_chi_neg4':
                    assert np.array_equal(sign[q==3]!=0,mu[q==3]!=0)
                else:
                    assert not np.any(sign[q==3])
                modes=('baseline','nearest')
                for mode in modes:
                    ref=history.get(('quartic-'+str(m),A)) if mode=='baseline' and channel=='invL_chi_neg4' else None
                    row=_a21_pairrow(m,V,U,k,n,w,q,sign,A,mode,channel,ref)
                    rows.append(row); stack.append(row)
                if len(modes)==2:
                    l,r=stack[-2:]; comp=[]
                    for j in range(9):
                        old=l['levels'][j]['types_cumulative'][0]['cost']; new=r['levels'][j]['types_cumulative'][0]['cost']
                        old=list(map(Fraction,old)); new=list(map(Fraction,new))
                        comp.append(None if new[0]==0 else [str(old[0]/new[1]),str(old[1]/new[0])])
                    comparison.append({'m':m,'A':A,'character':channel,'same_owner_cost_baseline_over_nearest':comp})
            win=min(stack,key=lambda r:Fraction(r['levels'][r['minimum']]['bound'][1]))
            j=win['minimum']; endpoint=win['levels'][j]
            best.append({'m':m,'character':channel,'mode':win['mode'],'A':win['A'],'j':j,'W':1<<j,
                         'ratio':endpoint['ratio'],'finite':endpoint['finite'],'bound':endpoint['bound'],
                         'clears':endpoint['clears'],'first_balance':win['first_balance']})
    subtests=[(Fraction(x['bound'][1]),420*x['m']*x['m']*x['m']*x['m']) for x in best if x['m'] in (64,80) and x['character']=='invL_chi_neg4']
    return {'rows':rows,'best':best,'same_owner_comparisons':comparison,
            'gates':{'odd_h1_clear_all':all(x['clears'] for x in best),
                     'neg4_best_sub_004_m64_and_80':all(r18._b_pass(25*v,k) for v,k in subtests) if subtests else None},
            'schema':{'support':'All odd squarefree n in (V,U] with character nonzero. The finite interval is the derivative-based resolved Taylor bound without the unresolved common tail; bound = finite + k/(3U^3). The full conductor-3 channel additionally requires its even part.',
                      'horizon':'W=32 uses the exact Run20 3-tier schedule. For j=6..8, first match opposite-signed small equal LPFs across disjoint sibling blocks, then match the remaining public pool across those blocks. All previously assigned pairs persist. For j=1..4 stop each owner tier at j before the global tier; independently replay the latter on the released addresses. retrospective_short_levels retains the former W32-derived truncations for comparison. new_pair_cost is gross cost of own last-layer edges; net_pair_cost_change, net_single_cost_change, net_bound_change subtract adjoining primary budgets with outward intervals. Rerouting between independent cutoffs can affect earlier layers. The first paired/singleton cost crossover and the level with smallest certified total are distinct definitions. At a tie minimum is the earliest certified equal upper bound.',
                      'nearest':'Mode nearest first matches mutually nearest opposite signs within a fixed small LPF and physical wave, ties by lower address; repeats until each cell is monochromatic. Reflection then acts on remaining support. Both modes retain the five-level Run20 commitment before subsequent larger-wave merges.',
                      'costs':'Type order same LPF, prime-prime, one prime, distinct composite LPFs. Each opposite pair upper-bounds the true remainder by k(a^-4−b^-4). Weighted sums use exact signed integer floors at tick k/(2^55 V^3) and outward Fraction endpoints. Scaling fourth powers are computed on target-normalized costs; paired constants are supplied for both cumulative and newly assigned distances. Singletons use k^(1/4)/sqrt(L). same_small_owner_cumulative stores q,count,floor_difference_ticks; nonempty q>=11 rows can be summed disjointly.',
                      'prime_ledger':'prime_fates lists total initial primes, cumulatively consumed by PA/PA and E(q)/PA, then unmatched primes. At m64 and m80 in neg4 each dyadic block has a lossless integer table [initial primes, standalone sum chi(p), composite signed sum mu(n)chi(n), cumulative primes matched to primes, cumulative primes matched to composites]. Use r19.a19_unpack and consecutive block IDs from first_block. Normalize integer prime imbalance by sqrt(2^j A).'}}

def json21(x):
    return json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False,default=r20.serial20).encode()


def sha21(x):
    return hashlib.sha256(x).hexdigest()


def pack21(x,kind):
    a=np.asarray(x)
    b=a.astype(kind)
    assert np.array_equal(a,b)
    return {'shape':list(b.shape),'dtype':b.dtype.str,'zlib85':base64.b85encode(zlib.compress(b.tobytes(),5)).decode()}


def source21():
    lean=('Topologies/Domains/PvenDomains.lean','LimitsAndBounds/LPFownershipRules.lean',
          'LegendreClosure/LegendreSingleSquareShellCapstone.lean','LegendreClosure/LegendreWaveSumAndPvenFreeWindow.lean',
          'Goldbach/Research/PairedContinuation/GCircuitDiodeAndRationalWeierstrassBridge.lean',
          'RiemannHypothesis/Research/LemniscateSpineUnificationAndPrimeOuterVoidBridge.lean')
    hashes={p:sha21(r19.git_blob(r20.PIN20,p)) for p in lean}
    pins={'Run16B':'6e456d5222dc70a2b6c80e46ddd2434565b2099c16cb84c13080b82ceb1f8add',
          'Run18':'3a4789dec950b160ebcbee21105097bf3e859b0b343ef057f3bc9e0000fe7b6d',
          'Run19':'af0ba370ee10e025ac607424231f78065c489b79659159923c801273ab8e413b',
          'Run20':'09af88ad3d6a36d67b169f6d1c12e86ce036232dc9407d1ca397144cd6479997'}
    old={}
    for name,pin in pins.items():
        path,=(ROOT21/'research').glob(name+'*/receipt*.json')
        raw=path.read_bytes()
        assert sha21(raw)==pin
        doc=json.loads(raw)
        hashes[str(path.relative_to(ROOT21))]=[pin,doc['results_sha256']]
        if name=='Run16B':old[name]=doc['results']
        if name=='Run19':old[name]={'C':doc['results']['C']}
        if name=='Run20':old[name]={'B':doc['results']['B'],'A1':doc['results']['A1'],'A2':doc['results']['A2']}
        del doc,raw
    return hashes,old


def a21_weights(V,U,k):
    """Directed derivative ticks derived from Q=T(d-1)+T(d-1)+d."""
    return r20._b20_reciprocal_ruler(V,U,np.arange(V+1,U+1,dtype=np.int64))[1]


def c21_wave(m,data):
    """Full folded-sum evaluation, with two additive limbs past the uint64 cube limit."""
    k=420*m*m*m*m
    U=8*m*m*m
    V=math.isqrt(4*k-1)+1
    bits=58+(k.bit_length()-1)//2
    extra=1<<(bits-r18.DAMP_BITS)
    one=r18.DAMP_ONE
    base=1<<32
    tri=upper=fold=0
    examples=[]
    totals=np.zeros((3,4),dtype=np.int64)
    support=np.zeros(3,dtype=np.int64)
    for first in range(1,U+1,8192):
        d=np.arange(first,min(first+8192,U+1),dtype=np.int64)
        t=tri+np.cumsum(d)
        tri=int(t[-1]); pre=t-d; Q=pre+pre+d; prev=Q-d-d+1
        incU=np.cumsum(prev+prev+Q); incF=np.cumsum(prev+t-1)
        assert int(incU[-1])>0 and int(incF[-1])>=0
        # Each per-chunk cumulative sum fits signed int64 for every scheduled m.
        assert len(d)*3*int(Q[-1])<(1<<63)
        def limbs(origin,delta):
            v=origin%base+delta
            return origin//base+v//base,v%base
        vh,vl=limbs(upper,incU+pre)
        fh,fl=limbs(fold,incF)
        bl=fl+fl; bh=fh+fh+bl//base; bl%=base
        dif=vl-bl
        assert np.all((vh-bh)*base+dif==d)
        # Independent reconstruction after extraction, with no cubic overflow.
        qq=Q%base*d
        assert np.all(qq%base==vl) and np.all(Q//base*d+qq//base==vh)
        upper+=int(incU[-1]); fold+=int(incF[-1])
        inside=d>V
        if not np.any(inside):continue
        d=d[inside]; q=Q[inside].astype(np.uint64)
        lo=one-(one+q-1)//q; hi=one-one//q
        aa=np.full(len(d),one,np.uint64); bb=aa.copy(); steps=k
        while steps:
            if steps&1:
                aa=r18.mul_q62(aa,lo,False);bb=r18.mul_q62(bb,hi,True)
            steps//=2
            if steps:
                lo=r18.mul_q62(lo,lo,False);hi=r18.mul_q62(hi,hi,True)
        def weight(vec,up):
            a,b=np.divmod(vec,q)
            assert int(q.max())*extra+int(q.max())<(1<<64)
            return (a*extra+(b*extra+(q-1 if up else 0))//q).astype(np.int64)
        low=weight(aa,False); high=weight(bb,True)
        a0,b0=divmod(1<<bits,one)
        baseline=(a0*(one//q)+(a0*(one%q)+b0)//q).astype(np.int64)
        maglo=np.maximum(0,baseline-high); maghi=baseline+1-low
        assert np.all(low<=high) and np.all(maglo<=maghi)
        mu=data.mu[d]
        chi4=np.array([0,1,0,-1],np.int8)[d%4]
        chi3=np.array([0,1,-1],np.int8)[d%3]
        for i,c in enumerate((chi4,chi3,chi3*chi4)):
            signs=mu*c; pos=signs>0; neg=signs<0
            support[i]+=int(pos.sum()+neg.sum())
            totals[i]+=[int(low[pos].sum())-int(high[neg].sum()),int(high[pos].sum())-int(low[neg].sum()),
                        int(maglo[neg].sum())-int(maghi[pos].sum()),int(maghi[neg].sum())-int(maglo[pos].sum())]
        if len(examples)<1 or d[-1]==U:
            i=0 if not examples else -1
            examples.append([int(d[i]),int(q[i]),int(low[i]),int(high[i])])
    # Global absolute sum of every unsigned directed tick stays below int64.
    assert (1<<bits)//V+U<(1<<63)
    return {'m':m,'k':k,'V':V,'U':U,'bits':bits,'support_full':support.tolist(),
            'signed_atom_and_h1_ticks':totals.tolist(),'endpoints':examples,'root_checks':U}


@lru_cache(None)
def b21_log(n):
    unit=1<<34
    x=Decimal(int(n)).ln()
    return int(x.next_minus()*unit)-1,int(x.next_plus()*unit)+1


@lru_cache(None)
def b21_mult(h,prime_tuple):
    return math.prod(Fraction(p-1,p) for p in prime_tuple if p<=h)


def b21_gammaconstant():
    # Euler-Maclaurin with its first omitted term for H_n - log(n).
    n=256
    t=sum((Fraction(1,i) for i in range(1,n+1)),Fraction())-Fraction(1,2*n)
    with localcontext() as c:
        c.prec=50
        def eval24(f):
            y=(Decimal(f.numerator)/Decimal(f.denominator)).exp()/Decimal(n)
            return int(y*(1<<24))
        return eval24(t)-1,eval24(t+Fraction(1,12*n*n))+2


@lru_cache(None)
def b21_phasefree(w):
    """Finite inclusion-exclusion upper bound, plus the sharp 13# cyclic slot maximum."""
    w=int(w); ds=[(1,1)]
    best=w
    for p in (2,3,5,7,11,13):
        ds+=[(d*p,-s) for d,s in ds]
        cap=sum((w+d-1)//d if s==1 else -(w//d) for d,s in ds)
        best=min(best,cap)
    prefix=b21_wheel()
    cycles,rem=divmod(w,30030)
    maxslots=cycles*int(prefix[30030])+int(np.max(prefix[rem:rem+30030]-prefix[:30030]))
    return best,maxslots


@lru_cache(None)
def b21_wheel():
    x=np.arange(60060,dtype=np.int64)
    live=np.ones(len(x),bool)
    for p in (2,3,5,7,11,13):live&=(b_pulse_z(x,p)==0)
    return np.r_[0,np.cumsum(live)]


def b21_interval_abs(l,h):
    return max(0,l,-h),max(abs(l),abs(h))


def b21_reaches_u_three(n,h,least_q):
    """Largest u on the nonempty source slice occurs at its least q."""
    return 2*n>=least_q*h*h*h


def b21_discrep(rows,sources):
    # All summands use 2^-24 outward integer ticks. Exact rational terms are
    # recoverable from the source indices, physical counts, and head products.
    ps=tuple(map(int,sources))
    head_limit=max(max(row['z'],*row['heads'].values()) for row in rows)
    small=tuple(p for p in ps if p<=head_limit)
    scales=(1<<24,1<<20)
    S,K=scales
    g0,g1=b21_gammaconstant()
    out=[]; products={}
    logq=np.array([b21_log(q) for q in ps],dtype=np.int64)
    def widest(row):
        least_q=ps[row['q_slice'][0]]
        return (2*row['N']+least_q-1)//least_q
    cap=np.array([b21_phasefree(w) for w in range(max(map(widest,rows))+1)],dtype=np.int64)
    for row in rows:
        n=row['N'];t=row['T']; z=row['z'];i,j=row['q_slice'];q=np.array(ps[i:j],np.int64)
        qlog=logq[i:j]
        l2,h2=b21_log(2*n)
        dl,dh=l2-qlog[:,1],h2-qlog[:,0]
        widths=(2*n+q-1)//q
        pure,cyclic=cap[widths].T
        edges=[r20.split20(n,2,5),r20.split20(n,1,4),r20.split20(n,3,25)]
        idx=2*np.searchsorted(edges,q,side='left')+(q%4==3)
        assert len(q)>0 and q[0]>z and q[-1]<=n
        toprows={}
        for key,h in row['heads'].items():
            h=int(h);prod=b21_mult(h,small);products[str(h)]=str(prod)
            mul=2*n*prod
            M=int(mul*S); top=-(-mul.numerator*S//mul.denominator)
            ml=M//q;mh=(top+q-1)//q
            obs=np.asarray(row['counts'][key],np.int64)
            el=obs*S-mh;eh=obs*S-ml
            absl=np.maximum(0,np.maximum(el,-eh));absh=np.maximum(abs(el),abs(eh))
            def stats(mask):
                return [int(obs[mask].sum()),int(el[mask].sum()),int(eh[mask].sum()),int(absl[mask].sum()),int(absh[mask].sum())]
            groups=[stats(idx==g) for g in range(8)]
            tot=np.sum(groups,axis=0).tolist(); _,l,u,abl,abh=tot
            al,ah=b21_interval_abs(l,u)
            assert abl>0 and abs(tot[0]-row['D'][key])==0
            # 2 exp(gamma) log h / log(2N/q), outward enclosures.
            lh,hh=b21_log(h)
            numeratorlo=(2*g0*lh)//(1<<24)
            numeratorhi=-(-2*g1*hh//(1<<24))
            fl=(numeratorlo*K)//dh;fh=(numeratorhi*K+dl-1)//dl
            assert np.all(fh>=fl) and np.all(dl>0)
            model0=ml*fl; model1=mh*fh
            splits=[]
            for a,b in ((3,20),(1,4),(7,20)):
                cut=r20.split20(n,a,b)
                wide=q<=cut; narrow=~wide
                wide0=int(model0[wide].sum());wide1=int(model1[wide].sum())
                exact=int(obs[narrow].sum());phasefree=int(cyclic[narrow].sum())
                analytic=int(pure[wide].sum());sharp=int(cyclic[wide].sum())
                assert int(obs[wide].sum())<=sharp<=analytic and exact<=phasefree
                splits.append([cut,int(wide.sum()),int(np.count_nonzero(wide&(2*n<h*q))),
                               wide0,wide1,exact,phasefree,analytic,sharp])
            toprows[key]={'sum':tot,'bands':groups,'cancel_upper':str(Fraction(ah,abl)),
                         'cancel_lower':str(Fraction(al,abh)),'rel_upper':str(Fraction(ah,S*t)),
                         'rel_lower':str(Fraction(al,S*t)),'hybrid':splits,
                         'u_minmax':[float(dl.min()/hh),float(dh.max()/lh)]}
        out.append({'N':n,'E_T':str(Fraction(t)-2*n*b21_mult(z,small)),'theta':toprows})
    return {'rows':out,'products':products,'scales':[S,K],'egamma_ticks_24':[g0,g1],
            'band_order':'(z,N^.60], (.60,.75], (.75,.88], (.88,N], each W+ then W-',
            'sum_columns':'D, signed_error_lower, signed_error_upper, sum_abs_lower, sum_abs_upper. Error ticks use 2^-24.',
            'exact_basis':'For each q reconstruct E_q as counts[q] minus (2N/q) times the stored exact product. All signed or absolute sums are sums of these rationals. E_T is explicit.',
            'hybrid_columns':'split q,wide count,wide with u<1,model wide lower & upper (2^-44),exact narrow,cyclic upper narrow,analytic IE upper wide,cyclic upper wide. Divide sum of wide and narrow by physical T. Pure finite caps are integer. F terms are leading models only; areas below u=1 are extrapolations.'}


# B1/B3: source-cofactor prefix forecast and independent post-commit physical W3 raster.
def _l21_pulse(x,q):
    return x//q-(x-1)//q


def _l21_int_product(x,k):
    v=1
    for _ in range(k):
        v*=x
    return v


def _l21_cut(n,a,b):
    from math import isqrt
    if 2*a==b:
        return isqrt(n)
    target=_l21_int_product(n,a)
    lo,hi=0,isqrt(n)+1
    while hi-lo>1:
        mid=(lo+hi)//2
        if _l21_int_product(mid,b)<=target:
            lo=mid
        else:
            hi=mid
    return lo


def _l21_sources(top):
    import numpy as np
    from math import isqrt
    small=[]
    for j in range(3,isqrt(top)+1,2):
        if all(not _l21_pulse(j,p) for p in small if p*p<=j):
            small.append(j)
    x=np.arange(3,top+1,2,dtype=np.int64)
    accepted=[]
    for p in small:
        first=x.searchsorted(p*p)
        accepted.extend(x[:first].tolist())
        x=x[first:]
        x=x[_l21_pulse(x,p)==0]
    return [2]+accepted+x.tolist()


def _l21_rank(pool,x):
    return pool.searchsorted(x,side='right')


def _l21_slots():
    import numpy as np
    x=np.arange(1,30030,2,dtype=np.int64)
    admitted={}
    for p in (3,5,7,11,13):
        strike=_l21_pulse(x,p)>0
        admitted[p]=x[strike]
        x=x[~strike]
    return x,admitted


def _l21_coords(l,u,slots):
    import numpy as np
    k0=(l//30030)*slots.size+int(_l21_rank(slots,l%30030))
    k1=(u//30030)*slots.size+int(_l21_rank(slots,u%30030))
    idx=np.arange(k0,k1,dtype=np.int64)
    return (idx//slots.size)*30030+slots[idx%slots.size]


def _l21_prefix_pools(start,end,qs,heads,src,slots):
    """Only counts in these merged, earlier cofactor clips are ever queried."""
    import numpy as np
    L=start*start
    upper=(end+1)*(end+1)
    assert int(upper//qs[0])<L
    clips=[]
    for p in reversed(qs.tolist()):
        a,b=L//p,upper//p
        if clips and a<=clips[-1][1]:
            clips[-1][1]=b
        else:
            clips.append([a,b])
    x=np.concatenate([_l21_coords(a,b,slots) for a,b in clips])
    pools={}
    prev=13
    for h in sorted(set(heads)):
        assert h>=13
        for p in src[(src>prev)&(src<=h)]:
            x=x[_l21_pulse(x,p)==0]
        pools[h]=x
        prev=h
    return pools,{'clips':len(clips),'max_cofactor':int(upper//qs[0]),'wave_anchor':30030,
                  'max_query_below_block_start':True}


_L21_B=((4000,4063),(10000,10099),(32768,32831),(50000,50063),(65536,65599),(100000,100015))


def b21_forecast(blocks=None):
    from collections import Counter
    import numpy as np
    from math import isqrt
    from fractions import Fraction
    blocks=_L21_B if blocks is None else blocks
    sources=_l21_sources(max(end for start,end in blocks))
    src=np.asarray(sources,dtype=np.int64)
    slots,wave_head=_l21_slots()
    rows=[];tel=[]
    for start,end in blocks:
        L0=start*start; R=(end+1)*(end+1); wl=end-start+1
        z0=isqrt(start); zmax=isqrt(end)
        menu=[{k:_l21_cut(n,a,b) for k,a,b in [('50',1,2),('45',9,20),('40',2,5),('38',19,50)]}
              for n in range(start,end+1)]
        j0=int(_l21_rank(src,z0));j1=int(_l21_rank(src,end))
        allq=src[j0:j1]
        pools,info=_l21_prefix_pools(start,end,allq,[v for h in menu for v in h.values()],src,slots)
        first=np.maximum(allq,start)
        stop=np.minimum(np.maximum(allq*allq,first),end+1)
        phases={}
        for p0 in src[(src>13)&(src<=zmax)]:
            p=int(p0)
            phases[p]=1+(p-L0-1)%(p+p)
        telescopes={}
        for key,h0 in menu[0].items():
            r=pools[h0]
            full=_l21_rank(r,R//allq)-_l21_rank(r,L0//allq)
            pre=_l21_rank(r,first*first//allq)-_l21_rank(r,L0//allq)
            pro=_l21_rank(r,R//allq)-_l21_rank(r,stop*stop//allq)
            telescopes[key]={'joined':int(full.sum()),'prebirth_removed':int(pre.sum()),
                             'promotion_removed':int(pro.sum()),'right_square_seams':0,
                             'head_tightening':0,'active_shell_sum':0}
        first_i=len(rows)
        for n,h in zip(range(start,end+1),menu):
            L=n*n;U=L+n+n;z=h['50']
            x=_l21_coords(L,U,slots)-L
            head_owner={}
            for p,w in wave_head.items():
                head_owner[p]=(U//30030-L//30030)*int(w.size)+int(_l21_rank(w,U%30030))-int(_l21_rank(w,L%30030))
            for p,phase in phases.items():
                if p<=z:
                    hit=_l21_pulse(x-phase,p+p)>0
                    head_owner[p]=int(hit.sum());x=x[~hit]
                phases[p]=1+(phase-(n+n+1)-1)%(p+p)
            T=int(x.size)
            assert sum(head_owner.values())+T==n
            lo,hi=int(_l21_rank(src,z)),int(_l21_rank(src,n))
            q=src[lo:hi];l=L//q;u=U//q
            counts={};total={};floors={}
            for k,hh in h.items():
                pool=pools[hh]
                c=_l21_rank(pool,u)-_l21_rank(pool,l)
                counts[k]=c.tolist();total[k]=int(c.sum());floors[k]=T-total[k]
                h0=menu[0][k]
                t=telescopes[k]
                t['active_shell_sum']+=total[k]
                prior=pools[h0]
                at_seam=q[(n+1)%q==0]
                uu=(U+1)//at_seam
                t['right_square_seams']+=int((_l21_rank(prior,uu)-_l21_rank(prior,uu-1)).sum())
                if hh!=h0:
                    t['head_tightening']+=int((_l21_rank(prior,u)-_l21_rank(prior,l)-c).sum())
            rls=[int(np.sum((x+L)%12==j)) for j in (1,5,7,11)]
            assert sum(rls)==T
            rows.append({'block_start':start,'N':n,'L':L,'U':U,'z':z,'T':T,'heads':h,'counts':counts,
                         'q_slice':[lo,hi],'D':total,'floors':floors,'T_rails':rls,'head_rails':rls,
                         'head_owner_counts':[head_owner[int(p)] for p in src[(src>2)&(src<=z)]]})
        local=rows[first_i:]
        full=(first==start)&(stop==end+1)
        width=stop*stop//allq-first*first//allq
        for k,t in telescopes.items():
            assert t['joined']-t['prebirth_removed']-t['promotion_removed']-t['right_square_seams']-t['head_tightening']==t['active_shell_sum']
        masses=[r['floors']['50'] for r in local]; sum_T=sum(r['T'] for r in local);sum_F=sum(masses)
        changes=[b-a for a,b in zip(masses,masses[1:])]
        worst=max(range(wl),key=lambda i:Fraction(max(sum_F-wl*masses[i],0)*max(sum_F-wl*masses[i],0),local[i]['T']))
        deficit=Fraction(sum_F,wl)-masses[worst]
        ratios=[Fraction(r['D']['50'],r['T']) for r in local]
        tel.append({'block':[start,end],'pool':info,'by_theta':telescopes,'min_joined_width_full_life':int(width[full].min()),
                    'min_joined_width_all':int(width.min()),'joined_width_max':int(width.max()),
                    'full_life_sources':int(full.sum()),'mean_ratio':str(Fraction(sum_T-sum_F,sum_T)),
                    'worst_shell_ratio':str(max(ratios)),'worst_ratio_at':start+ratios.index(max(ratios)),
                    'delta_histogram':dict(sorted(Counter(changes).items())),'delta_sequence':changes,
                    'mean_floor':str(Fraction(sum_F,wl)), 'max_raw_deficit':str(Fraction(sum_F,wl)-min(masses)),
                    'max_standardized_deficit_at':start+worst,
                    'max_standardized_deficit_squared':str(deficit*deficit/local[worst]['T'])})
    return rows,sources,tel


def b21_post(rows,prime_sources):
    """Enumerate source products independently, then sort sparse physical hits on the W3 rough tile."""
    from itertools import groupby
    import numpy as np
    from math import isqrt
    src=np.asarray(prime_sources,dtype=np.int64)
    q_index={int(p):i for i,p in enumerate(src)}
    slots,_=_l21_slots()
    out=[]
    for start,rgroup in groupby(rows,key=lambda v:v['block_start']):
        local=list(rgroup);H=len(local);end=local[-1]['N']
        ns=np.arange(start,end+2,dtype=np.int64);boundaries=ns*ns
        L,R=int(boundaries[0]),int(boundaries[-1]);z=np.array([r['z'] for r in local],dtype=np.int64)
        phys=_l21_coords(L,R-1,slots)
        shell=boundaries.searchsorted(phys,side='right')-1
        internal=phys!=boundaries[shell]
        phys,shell=phys[internal],shell[internal]
        for p in src[(src>13)&(src<=z.max())]:
            live=(p>z[shell])|(_l21_pulse(phys,p)==0)
            phys,shell=phys[live],shell[live]
        assert np.array_equal(np.bincount(shell,minlength=H),[r['T'] for r in local])
        radix=1<<(end+1).bit_length()
        fact=1;j=1
        while fact*(j+1)<=L:
            j+=1;fact*=j
        events=[]
        for p_np in src[(src>z.min())&(src<=end)]:
            p=int(p_np)
            # Explicit square onset excludes sources before their birth.
            lower=max(L,p*p)//p
            co=np.arange(lower+1+lower%2,(R-1)//p+1,2,dtype=np.int64)
            x=p*co
            idx=phys.searchsorted(x)
            good=(idx<phys.size)&(phys[np.minimum(idx,phys.size-1)]==x)
            idx,x,co=idx[good],x[good],co[good]
            if len(idx):
                tw,slot=np.divmod(x,fact)
                a,b=divmod(fact,p);carry,rem=np.divmod(tw*b+slot,p)
                assert not np.any(rem) and np.array_equal(tw*a+carry,co)
                assert np.all(_l21_pulse(x,p)==1)
                events.append(idx*radix+p)
        event=np.sort(np.concatenate(events))
        ix,q=np.divmod(event,radix)
        rank,first,K=np.unique(ix,return_index=True,return_counts=True)
        owner=q[first];x=phys[rank];u=x//owner
        # A triprime either has two distinct divisors <= N, or its least
        # factor repeats (and is the only one below the square cutoff).
        assert np.all((owner>2)&(owner<=u)) and np.all(x==owner*u)
        repeated=np.maximum.reduceat(_l21_pulse(phys[ix]//q,q),first)>0
        triple=(K>=2)|repeated
        excess=np.where(triple,K-1,0)
        assert np.all(K[~triple]==1)
        sig=np.bincount(shell[ix]*len(src)+src.searchsorted(q),minlength=H*len(src)).reshape(H,len(src))
        def per(mask):
            return np.bincount(shell[rank[mask]],minlength=H)
        two=per(~triple);three=per(triple);rep=per(repeated);cube=per(triple&(owner*owner==u))
        sums=np.zeros(H,dtype=np.int64)
        for k in (1,2):
            sums+=k*per(excess==k)
        assert int(sums.sum())==int(excess.sum())
        rails={v:per((owner%12)==v) for v in (1,5,7,11)}
        primes=np.array([r['T'] for r in local])-two-three
        tags={}
        for i in range(H):
            ri=np.searchsorted(shell[rank],i)
            if ri<len(rank) and shell[rank[ri]]==i:
                d,co,n=int(owner[ri]),int(u[ri]),int(x[ri])
                assert 1+n*n-d*d-co*co==(d*d-1)*(co*co-1)>0
                t,r=divmod(n,fact);tags[i]=[n,fact,t,r,d,co]
        for i,r in enumerate(local):
            lo,hi=r['q_slice']
            assert np.array_equal(sig[i,lo:hi],r['counts']['50'])
            assert int(primes[i])==r['floors']['50']+int(sums[i])
            assert sum(r['head_owner_counts'])+int(primes[i])+int(two[i])+int(three[i])==r['N']
            out.append({'N':r['N'],'prime':int(primes[i]),'T':r['T'],'N2':int(two[i]),'N3':int(three[i]),
                        'excess3':int(sums[i]),'three_distinct_repeated_cube':[int(three[i]-rep[i]),int(rep[i]-cube[i]),int(cube[i])],
                        'tail_lpf_rails':[int(rails[v][i]) for v in (1,5,7,11)],
                        'head_nu3':r['head_owner_counts'][0],'outer_lobe_count':int(two[i]+three[i]),
                        'outer_lobe_n_F_t_slot_q_u':tags.get(i,[]),'physical_source_hits':int(sig[i].sum()),
                        'false_head_hits':0,'all_aligned_owner_incidences_equal':True})
    return out


def a21_full3(data,ms,Aodd):
    byrow={(r['m'],r['A'],r['mode']):r for r in Aodd['rows'] if r['character']=='invL_chi_neg3'}
    rows=[];best=[]
    for m in ms:
        k=420*m*m*m*m;V=math.isqrt(4*k-1)+1;U=8*m*m*m
        start=V//2+1
        b=np.arange(start+(1-start%2),U//2+1,2,dtype=np.int32)
        even=b+b
        chi3=np.array([0,1,-1],np.int8)
        sign=data.mu[b]*chi3[b%3]
        assert np.all(sign==data.mu[even]*chi3[even%3])
        assert np.all(data.owner0[even]==2)
        owner=data.owner0[b]
        assert np.all(np.where(owner==0,1,owner)*data.owner_cof[b]==b)
        allw=a21_weights(V,U,k)
        w=allw[even-V-1]; del allw
        for (mm,A,mode),odd in byrow.items():
            if mm!=m:continue
            # Work at b=n/2; halve the physical anchors to keep every wave and
            # reflection at exactly the physical n of the conductor-three arm.
            lift=_a21_pairrow(m,V,U,k,b,w,owner,sign,A//2,mode,'even_lift_neg3',None)
            levs=[];tail=Fraction(odd['tail'])
            for a,e in zip(odd['levels'],lift['levels']):
                def joined(key):
                    return [Fraction(x)+Fraction(y) for x,y in zip(a[key],e[key])]
                cost=joined('finite')
                bound=[x+tail for x in cost]
                pc=joined('pair_cost');sc=joined('single_cost');L=a['L']
                def norm(v,mult):
                    return [str(x*x*x*x*mult) for x in v]
                types=[]
                for x,y in zip(a['types_cumulative'],e['types_cumulative']):
                    types.append([x['count']+y['count']]+[str(Fraction(p)+Fraction(q)) for p,q in zip(x['cost'],y['cost'])])
                # In the full physical integer chart every even supported row
                # has first owner 2. Retain the b-channel labels as a second
                # coordinate so actual primes are confined to odd rows.
                physical=[[x['count']]+list(x['cost']) for x in a['types_cumulative']]
                physical[0][0]+=sum(x['count'] for x in e['types_cumulative'])
                for end in (0,1):
                    physical[0][end+1]=str(Fraction(physical[0][end+1])+Fraction(e['pair_cost'][end]))
                crossing='paired' if pc[0]>sc[1] else 'singleton' if sc[0]>pc[1] else 'overlap'
                levs.append({'j':a['j'],'W':a['W'],'L':L,'bound':list(map(str,bound)),
                             'odd_finite':a['finite'],'lift_finite':e['finite'],'tail':str(tail),
                             'ratio':float(bound[1])*math.sqrt(k*math.sqrt(k)),'clears':r18._b_pass(bound[1],k),
                             'pairs':types,'physical_pair_types':physical,'comparison':crossing,
                             'singletons':[a['singletons']+e['singletons']]+list(map(str,sc)),
                             'paired_constant_fourth':norm(pc,Fraction(k*k*k*k,L*L)),
                             'singleton_constant_fourth':norm(sc,Fraction(k*k*L*L))})
            j=min(range(9),key=lambda i:Fraction(levs[i]['bound'][1]))
            rows.append({'m':m,'A':A,'mode':mode,'levels':levs,'minimum':j,
                         'first_balance':next((l['j'] for l in levs if l['comparison']=='paired'),None),
                         'even_support':int(np.count_nonzero(sign)),'even_chart':A//2})
        mrows=[r for r in rows if r['m']==m]
        win=min(mrows,key=lambda r:Fraction(r['levels'][r['minimum']]['bound'][1]))
        y=win['levels'][win['minimum']]
        best.append({'m':m,'A':win['A'],'mode':win['mode'],'j':y['j'],'W':y['W'],'ratio':y['ratio'],'bound':y['bound'],'clears':y['clears']})
    return {'rows':rows,'best':best,'schema':'Primitive conductor 3 includes even n=2b with odd squarefree b. Both mu(2) and chi(2) are -1. Sources for the lifted rows label b; the physical even owner 2 is separate. Four-divisible rows vanish. Full costs add odd and even finite intervals and exactly one common integral tail.'}


def native21(h):
    data=r18.PhysicalData(h)
    fields=r19.build_species(data)
    census=r19.positional_flicker(data,fields)
    del fields
    spine=r19.bind_spine(data)
    spine['flicker']=census
    return data,spine


def frozen21(rows):
    packed=[]
    for row in rows:
        ent={k:v for k,v in row.items() if k!='counts'}
        ent['counts_order_50_45_40_38']=pack21([row['counts'][s] for s in ('50','45','40','38')],'<u2')
        packed.append(ent)
    return packed


def run21():
    ms=(24,32,48,64,80,96)
    rows,sources,tel=b21_forecast()
    discr=b21_discrep(rows,sources)
    pre={'prime_sources':sources,'rows':frozen21(rows),'telescopes':tel,'discrepancy':discr}
    # JSON object keys are strings. Normalize integer histogram keys before
    # sealing so a third party can hash exactly the published payload.
    pre=json.loads(json21(pre))
    seal=sha21(json21(pre))
    print('B1/B2/B3 seal before physical shell or sealed numerical references',seal,flush=True)
    post=b21_post(rows,sources)
    inputs,old=source21()
    # Overlap with the independent earlier lab. Compare every common T and exact prime count.
    prime_old={p['N']:p['T']-p['N2']-p['N3'] for p in old['Run20']['A1']}
    checks=0
    for p in post:
        if p['N'] in prime_old:
            assert p['prime']==prime_old[p['N']]
            checks+=1
    assert checks==164
    data,spine=native21(8*ms[-1]*ms[-1]*ms[-1])
    wave=[c21_wave(m,data) for m in ms]
    A=a21_matrix(data,ms,old['Run20']['B'])
    full=a21_full3(data,ms,A)
    roots=a21_quintics(old['Run16B'],old['Run19'])
    assert all(roots['checks'].values())
    assert seal==sha21(json21(pre))
    # Independent signed KFlexp physical remainder size lies below each full finite budget.
    true_checks=0
    for w in wave:
        for i,channel in enumerate(('invL_chi_neg4','invL_chi_neg3','invL_chi_pos12')):
            k=w['k'];U=w['U'];lo,hi=w['signed_atom_and_h1_ticks'][i][2:]
            upper_abs=Fraction(max(-lo,hi),1<<w['bits'])
            signed_rows=full['rows'] if i==1 else A['rows']
            for row in signed_rows:
                if row['m']!=w['m'] or i!=1 and row['character']!=channel: continue
                for lev in row['levels']:
                    finite=Fraction(lev['bound'][1])-Fraction(k,3*U*U*U)
                    assert upper_abs<=finite
                    true_checks+=1
    physical_pass=all(x['clears'] for x in full['best']) and all(x['clears'] for x in A['best'])
    strict={k:sum(r['floors'][k]>0 for r in rows) for k in ('50','45','40','38')}
    gates={'R21-POS-A-CYCLOTOMIC-H1':physical_pass,'R21-POS-A-QUINTIC-165':roots['checks']['jensen_negative'],
           'R21-GUARD-A-SUB004-BOTH':A['gates']['neg4_best_sub_004_m64_and_80'],
           'R21-POS-B-FOUR-HEADS':all(v==372 for v in strict.values()),
           'R21-GUARD-B-ALL-RATIOS-IN-BAND':all(Fraction(67,100)<=Fraction(r['D']['50'],r['T'])<=Fraction(69,100) for r in rows),
           'R21-GUARD-B-WIDE-U-THREE':all(b21_reaches_u_three(r['N'],h,sources[r['q_slice'][0]])
                                          for r in rows for h in r['heads'].values())}
    ops={'prospective_shells':len(rows),'postseal_shear_hits':sum(r['physical_source_hits'] for r in post),
         'historical_shells_replayed':checks,'spine_addresses':spine['rows'],'additive_root_checks':sum(w['root_checks'] for w in wave),
         'physical_remainder_checks_against_finite_bound':true_checks,'Jensen_root_brackets':sum(len(q['roots']) for q in roots['jensen'])}
    res={'version':r20.PIN20,'inputs':inputs,'gates':gates,'B_seal_sha256':seal,'B_pre':pre,'B_post':post,
         'B_positive_floor_counts':strict,'A_odd':A,'A_primitive3':full,'A_waveforms':wave,'A_quintics':roots,'spine':spine}
    # Normalize all integer mapping keys for independent canonical re-encoding.
    res=json.loads(json21(res))
    digest=sha21(json21(res))
    blob=json21({'tier':'C','all_checks_ok':True,'native_operator_receipts':ops,'results':res,'results_sha256':digest})+b'\n'
    (DIR21/'receipt_r21_rh_horizon_legendre_head_aligned.json').write_bytes(blob)
    print('Canonical and complete SHA-256',digest,sha21(blob),len(blob),flush=True)


def _audit_committed_root(row,n,s,q,w,live,budget):
    """Continue the published schedule through a common block, then one empty merge."""
    wave=n//row['A']
    seen=np.zeros(len(n),dtype=np.uint8)
    count=credit=0
    def add(j,a,b,tag):
        nonlocal count,credit
        assert np.all(a<b) and np.all(s[a]==-s[b])
        np.add.at(seen,a,1)
        np.add.at(seen,b,1)
        count+=len(a)
        credit+=int(w[b].sum())
    if row['mode']=='nearest':
        a,b,_=_a21_nearest(live,q,wave,s)
        add(0,a,b,'local')
    a,b=_a21_refl(live[seen[live]==0],n,s,row['A'])
    add(0,a,b,'reflection')
    remaining=live[seen[live]==0]
    last=max(8,int(wave[-1]).bit_length())
    for j in range(5,last+2):
        first=1 if j==5 else j
        own=(q[remaining]>0)&(q[remaining]<=32)
        small=_a21_merge(remaining[own],wave,s,q,first,j,True,add)
        joined=np.sort(np.r_[small,remaining[~own]])
        remaining=_a21_merge(joined,wave,s,q,first,j,False,add)
        bound=budget(credit,count)
        if j<=8:
            assert list(map(str,bound))==row['levels'][j]['bound']
        if j==last:
            root=bound
    assert bound==root and np.all(wave[live]//(1<<last)==0)
    assert np.all(seen<=1) and np.array_equal(remaining,live[seen[live]==0])
    return root,1<<last


def _audit_rank_pairs(weights,signs):
    """Credit the smaller weight of each equal-rank opposite-sign pair."""
    pos=weights[signs>0]
    neg=weights[signs<0]
    count=min(len(pos),len(neg))
    return int(np.minimum(pos[:count],neg[:count]).sum()),count


def _audit_matching(r,m,data):
    physical=c21_wave(m,data)
    assert physical==next(row for row in r['A_waveforms'] if row['m']==m)
    k,V,U=(physical[key] for key in ('k','V','U'))
    n=np.arange(V+1+V%2,U+1,2,dtype=np.int32)
    w=a21_weights(V,U,k)[n.astype(np.int64)-V-1]
    q=data.owner0[n]
    s=data.mu[n]*a21_character(n,'invL_chi_neg4')
    assert np.all(np.where(q==0,1,q)*data.owner_cof[n]==n)
    live=np.flatnonzero(s)
    weights=w[live]
    signs=s[live]
    mass=int(weights.sum())
    tick=Fraction(k,(1<<55)*V*V*V)
    tail=Fraction(k,3*U*U*U)
    def budget(credit,count):
        cost=mass-2*credit
        return [tail+max(Fraction(),tick*(cost-count)),tail+tick*(cost+len(live)-count)]
    def display(bound):
        return float(bound)*math.sqrt(k*math.sqrt(k))
    def clears(bound):
        return r18._b_pass(25*bound,k)
    a,b=physical['signed_atom_and_h1_ticks'][0][2:]
    direct=tail+Fraction(max(-a,b),1<<physical['bits'])
    credit,count=_audit_rank_pairs(weights,signs)
    decreases=weights-np.r_[weights[1:],np.int64(0)]
    imbalance=abs(np.cumsum(signs,dtype=np.int64))
    assert mass-2*credit==sum(int(x)*int(y) for x,y in zip(decreases,imbalance))
    optimum=budget(credit,count)[1]
    assert clears(direct) and clears(optimum)
    print('m, normalized tail, signed upper bound, rank-paired upper bound',
          m,display(tail),display(direct),display(optimum),flush=True)
    for A in (900,3600,5040):
        block=n[live]//(256*A)
        cuts=np.r_[0,np.flatnonzero(block[1:]!=block[:-1])+1,len(live)]
        credit=count=0
        for i,j in zip(cuts,cuts[1:]):
            paid,pairs=_audit_rank_pairs(weights[i:j],signs[i:j])
            credit+=paid
            count+=pairs
        bounded=budget(credit,count)[1]
        assert clears(bounded)
        print('m, A, rank-paired W=256 upper bound',m,A,display(bounded),flush=True)
    for row in r['A_odd']['rows']:
        if row['m']==m and row['character']=='invL_chi_neg4':
            root,width=_audit_committed_root(row,n,s,q,w,live,budget)
            assert not clears(root[0])
            print('m, A, mode, whole-carrier W, normalized interval',m,row['A'],
                  row['mode'],width,display(root[0]),display(root[1]),flush=True)


def _audit_shell_sets(r):
    rows=r['B_pre']['rows']
    post={v['N']:v for v in r['B_post']}
    def ratio(row):
        return Fraction(row['D']['50'],row['T'])
    print('shells, below band, above band',len(rows),sum(ratio(v)<Fraction(67,100) for v in rows),
          sum(ratio(v)>Fraction(69,100) for v in rows))
    assert all(post[v['N']]['T']==v['T'] and post[v['N']]['physical_source_hits']==v['D']['50'] for v in rows)
    for row in (min(rows,key=ratio),max(rows,key=ratio)):
        N=row['N']
        sources=_l21_sources(N)
        left=N*N+1
        end=left+2*N
        carrier=set(range(left,end))
        for q in sources:
            if q>row['z']:
                break
            carrier.difference_update(range(left+(-left)%q,end,q))
        hits={(q,x) for q in sources if row['z']<q<=N
              for x in range(left+(-left)%q,end,q) if x in carrier}
        winners=carrier-{x for q,x in hits}
        assert (len(carrier),len(hits),len(winners))==(row['T'],row['D']['50'],post[N]['prime'])
        print('N, labelled incidences, clear carrier, primes',N,len(hits),len(carrier),len(winners))
    sources=r['B_pre']['prime_sources']
    tests=[b21_reaches_u_three(row['N'],h,sources[row['q_slice'][0]])
           for row in rows for h in row['heads'].values()]
    print('cells reaching u=3, total',sum(tests),len(tests))
    assert not any(tests)
    N=161604
    extra,sources,_=b21_forecast([(N,N)])
    discrepancy=b21_discrep(extra,sources)
    physical=b21_post(extra,sources)[0]
    row=extra[0]
    q=sources[row['q_slice'][0]]
    h=row['z']
    assert 401<=h and 401 in sources
    expected=math.prod(Fraction(prime-1,prime) for prime in sources if prime<=h)
    assert discrepancy['products'][str(h)]==str(expected)
    assert physical['physical_source_hits']==row['D']['50']
    print('extended N, greatest width, head, T, D, primes',N,(2*N+q-1)//q,h,row['T'],row['D']['50'],physical['prime'])
    for w in (30030,30031,60060,60691):
        pure,sharp=b21_phasefree(w)
        assert sharp<=pure and sharp==5760+b21_phasefree(w-30030)[1]
    assert [b21_reaches_u_three(n,14,19) for n in (26067,26068,26069)]==[False,True,True]


def audit21_limits():
    raw=next(DIR21.glob('receipt_r21_*.json')).read_bytes()
    assert sha21(raw)=='654f4643cf4679d1fc2ba8d7929e09b3031b8879c2a491683b89660fe9e1442e'
    receipt=json.loads(raw)
    r=receipt['results']
    assert sha21(json21(r))==receipt['results_sha256']
    assert sha21(json21(r['B_pre']))==r['B_seal_sha256']
    data,_=native21(8*80*80*80)
    for m in (64,80):
        _audit_matching(r,m,data)
    _audit_shell_sets(r)



if __name__=='__main__':
    if sys.argv[1:]==['--audit-limits']:
        audit21_limits()
    elif not sys.argv[1:]:
        run21()
    else:
        raise SystemExit('usage: python3 -B probe_r21_rh_horizon_legendre_head_aligned.py [--audit-limits]')
