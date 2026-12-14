"""Run 24, prospective Legendre species and signed factorial-wave laboratory."""
import base64
import hashlib
import importlib.util
import json
import math
import sys
import zlib
from fractions import Fraction
from itertools import groupby
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
if not sys.dont_write_bytecode:
    raise RuntimeError("Use the project interpreter with -B")
spec = importlib.util.spec_from_file_location("r23", next((ROOT/"research").glob("Run23_Principal*/probe*.py")))
r23 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r23)
r22, r21, r20, r19, r18 = r23.r22, r23.r21, r23.r20, r23.r19, r23.r18
b_pulse_z = r18.b_pulse_z
GRID = r21._L21_B + ((161604,161619),)
RAILS = (1,5,7,11)
DELTAS = tuple(map(Fraction, ("1/5","1/4","3/10","7/20","2/5","21/50","9/20")))
KAPPAS = tuple(map(Fraction, ("7/10","3/4","4/5","17/20","9/10")))

# RATIONAL MODELS HERE
_R24_NAMES=('M','B','R1_Lrat','DiscSemi_Lrat','calibrated_DiscSemi')


def _r24_ruler(n,pi):
    return Fraction(n,pi)+1+Fraction(pi,n+pi)


def _r24_exact_chart(n,top,ps):
    from bisect import bisect_right
    j=bisect_right(ps,n);stop=bisect_right(ps,top)
    tail=Fraction(math.prod(p-1 for p in ps[stop:j]),math.prod(ps[stop:j]))
    v={}
    for p in reversed(ps[:stop]):
        v[p]=tail;tail*=Fraction(p-1,p)
    return v


def _r24_exact_cterms(n,ps):
    """Exact rational kernel terms, grouped by the least of the two ordered primes."""
    z=math.isqrt(n); U=n*n+2*n
    src=[p for p in ps if z<p<=n]
    if not src:return
    top=math.isqrt(U//src[0])
    v=_r24_exact_chart(n,top,ps)
    factor=Fraction(4*n)/_r24_ruler(n,len(ps))
    for i,p in enumerate(src):
        if p*p*p>U:break
        for q in src[i+1:]:
            if q*q>U//p:break
            den=2-v[p]-v[q]
            assert den>0
            yield factor/(p*q*den)


def c24_exact_rat(N):
    """Complete reduced Fraction. Large target denominators grow with the number of distinct terms."""
    n=int(N)
    if n<1:raise ValueError('N must be positive')
    if n<2:return Fraction()
    pool=list(_r24_exact_cterms(n,r21._l21_sources(n)))
    while len(pool)>1:
        pool=[a+b for a,b in zip(pool[::2],pool[1::2])]+(pool[-1:] if len(pool)%2 else [])
    return pool[0] if pool else Fraction()


def _r24_model_spot(n,q,ps):
    """Independent exact controls for both corrected local centers."""
    z=math.isqrt(n);x=n*n//q;pi=len(ps)
    L=_r24_ruler(n,pi)
    R1=r23.b23_exact_R1(n,q,z,np.asarray(ps))*Fraction(n,pi)/L
    ss=[p for p in ps if z<p<=math.isqrt(x)]
    # Only the requested sources require Euler ratios.
    from bisect import bisect_right
    def ratio(p):
        sub=ps[bisect_right(ps,p):]
        return Fraction(math.prod(t-1 for t in sub),math.prod(sub))
    rq=ratio(q)
    DS=Fraction(2*n,q)/L*(1/(2-rq)+sum((1/(p*(2-rq-ratio(p))) for p in ss),Fraction()))
    return R1,DS


def _r24_chart(n,z,ps,vl,vh,hl,hh,i,j):
    """Common square-cutoff reciprocal denominators on each actual (q,p) address, in Q ticks."""
    S=1<<24;Q=1<<28; unit=(1<<48)//Q
    q=ps[i:j]; nq=len(q);L=_r24_ruler(n,j)
    vlow=(vl[j]//unit)*Q//(-(-vh[i+1:j+1]//unit))
    vhigh=np.minimum(Q,-(-(-(-vh[j]//unit))*Q//(vl[i+1:j+1]//unit)))
    assert np.all((vlow>0)&(vlow<=vhigh))
    x=n*n//q;U=n*n+2*n
    upper=np.searchsorted(ps[:j],np.minimum(n,x//z),side='right')
    hlow=(hl[upper]-hl[i])//unit;hhigh=-(-(hh[upper]-hh[i])//unit)
    R1l=(Q+hlow)*Q//(2*Q-vlow)
    R1h=-(-(Q+hhigh)*Q//(2*Q-vhigh))
    prime_l=Q*Q//(2*Q-vlow);prime_h=-(-Q*Q//(2*Q-vhigh))
    semi_l=prime_l.copy();semi_h=prime_h.copy()
    C_l=np.zeros(nq,np.int64);C_h=C_l.copy()
    pairs=0; ds_terms=0; min_den=2*Q; top=math.isqrt(U//int(q[0]))
    # q is the external source here. For C the external q is the lesser
    # prime, and the internal p is the greater prime with q*p*p <= U.
    pp=q[:q.searchsorted(top,side='right')]
    pp2=pp*pp
    amax=q.searchsorted(n*n//pp2,'right')
    cmax=np.minimum(q.searchsorted(U//pp2,'right'),np.arange(len(pp)))
    for ip,(p,a,c) in enumerate(zip(pp,amax,cmax)):
        m=max(a,c)
        if not m:continue
        dl=2*Q-vhigh[ip]-vhigh[:m]; dh=2*Q-vlow[ip]-vlow[:m]
        local=int(dl.min());assert local>0
        min_den=min(min_den,local)
        l=Q*Q//(p*dh);h=-(-Q*Q//(p*dl))
        semi_l[:a]+=l[:a];semi_h[:a]+=h[:a]
        C_l[:c]+=l[:c];C_h[:c]+=h[:c]
        pairs+=int(c);ds_terms+=int(a)
    il=math.floor(Q/L);ih=math.ceil(Q/L)
    def scale(vals,twice):
        l,h=vals
        # Round after multiplying the L inverse before applying the physical width.
        lo=l*il//Q; hi=-(-h*ih//Q)
        a=(4 if twice else 2)*n
        return a*lo//(q*(Q//S)),-(-a*hi//(q*(Q//S)))
    R1=scale((R1l,R1h),False);semi=scale((semi_l,semi_h),False)
    c=scale((C_l,C_h),True)
    assert np.all(R1[0]<=R1[1]) and np.all(semi[0]<=semi[1]) and np.all(c[0]<=c[1])
    return R1,semi,[int(c[0].sum()),int(c[1].sum())],int(min_den),pairs,ds_terms


def _r24_summary(rows,S,Q,eg,logs):
    K=r22._BUCH_K
    def avg(seq):
        length=len(seq)
        return r22._buch_div(r22._buch_sum(seq),(length,length),1)
    def census(seq):return [[min(z[0] for z in seq),min(z[1] for z in seq)],avg(seq),[max(z[0] for z in seq),max(z[1] for z in seq)]]
    def diff(x,y):return [x[0]-y[1],x[1]-y[0]]
    Z=1<<34
    pref=[Fraction(e,4*S) for e in eg]
    sem=[pref[i]*Fraction(logs[3][i],Z) for i in (0,1)]
    trip=[1-pref[1]-sem[1],1-pref[0]-sem[0]]
    excess=[2*x for x in trip]
    # D=S2+3N3 in the proposed limiting proportions; rewrite as 3−3P−2S2
    # to retain monotonicity in both independent reference constants.
    density=[3-3*pref[1]-2*sem[1],3-3*pref[0]-2*sem[0]]
    ref=[[math.floor(l*K),math.ceil(h*K)] for l,h in (pref,sem,trip,excess,density)]
    blocks=[]
    for start in sorted({r['block'] for r in rows}):
        rs=[r for r in rows if r['block']==start]; total=len(rs)
        kernel={};Crat=census([r['actual_over_Crat'] for r in rs])
        residual=census([r['residual_sqrtT'] for r in rs])
        species=[census([r22._buch_norm((r['species_values'][i],)*2,r['T'],1) for r in rs]) for i in range(5)]
        allcenters=[[r22._buch_sum([b[1+i] for b in r['bands']]) for i in range(len(_R24_NAMES))] for r in rs]
        for i,name in enumerate(_R24_NAMES):
            vals=[r22._buch_abs(diff((r['D']*S,)*2,c[i])) for r,c in zip(rs,allcenters)]
            mt=avg([r22._buch_norm(x,r['T'],S) for r,x in zip(rs,vals)])
            mq=avg([r22._buch_norm(x,r['T'],S,True) for r,x in zip(rs,vals)])
            pins=[]
            for g in range(4,8):
                v=r22._buch_sum([diff((r['bands'][g][0]*S,)*2,r['bands'][g][i+1]) for r in rs])
                pins.append(r22._buch_sign(v))
            kernel[name]=dict(mean_abs_T=mt,mean_abs_sqrtT=mq,narrow_signs=pins)
        for name,kern in kernel.items():
            for key in ('mean_abs_T','mean_abs_sqrtT'):
                kern['retained_'+key]=[K,K] if name=='M' else r22._buch_div(kern[key],kernel['M'][key],K)
        # Direct attribution to the *centering* difference; this need not
        # coincide with change in the error from the observed shell count.
        gap={}
        for i,key in ((3,'before'),(4,'after')):
            g=[diff(c[i],c[1]) for c in allcenters]
            gap[key+'_mean_abs_center_per_sqrtT']=avg([r22._buch_norm(r22._buch_abs(x),r['T'],S,True) for x,r in zip(g,rs)])
            gap[key+'_mean_abs_center_per_T']=avg([r22._buch_norm(r22._buch_abs(x),r['T'],S) for x,r in zip(g,rs)])
            gap[key+'_mean_signed_center_per_T']=avg([r22._buch_norm(x,r['T'],S) for x,r in zip(g,rs)])
        for denom in ('T','sqrtT'):
            rem=r22._buch_div(gap['after_mean_abs_center_per_'+denom],gap['before_mean_abs_center_per_'+denom],K)
            gap['fraction_explained_'+denom]=None if rem is None else [K-rem[1],K-rem[0]]
        cal={str(r['z']):r['calibration'] for r in rs}
        blocks.append(dict(first=start,last=rs[-1]['N'],n=total,models=kernel,actual_C_over_Crat=Crat,
                           residual_over_sqrtT=residual,species=species,calibration_by_z=cal,calibration_effect=gap))
    narrow={name:{s:sum(b['models'][name]['narrow_signs'].count(s) for b in blocks) for s in ('−','+','0','?')} for name in _R24_NAMES}
    safe={str(k):sum(r['safe'][i] for r in rows) for i,k in enumerate(KAPPAS)}
    passed=[k for k in KAPPAS if safe[str(k)]==len(rows)]
    upper=[b for b in blocks if b['first']>=65536]
    def beats(name,gr):
        return all(b['models'][name]['mean_abs_sqrtT'][1]<b['models']['M']['mean_abs_sqrtT'][0] for b in gr)
    gates={'some_listed_multiplier_safe_for_every_shell':bool(passed),'all_model_cross_denominators_positive':all(r['minimum_den_ticks']>0 for r in rows),
           'R1_Lrat_beats_M_all_upper_three_blocks':bool(upper) and beats('R1_Lrat',upper),
           'DiscSemi_Lrat_beats_M_all_upper_three_blocks':bool(upper) and beats('DiscSemi_Lrat',upper),
           'R1_Lrat_beats_M_all_blocks':beats('R1_Lrat',blocks),'DiscSemi_Lrat_beats_M_all_blocks':beats('DiscSemi_Lrat',blocks),
           'Euler_recalibration_shrinks_center_gap_all_blocks':all((b['calibration_effect']['fraction_explained_sqrtT'] or [0])[0]>0 for b in blocks)}
    return dict(blocks=blocks,narrow_signs=narrow,safe_counts=safe,largest_safe=str(max(passed)) if passed else None,
                reference_proportions=ref,gates=gates)


def rational_tables24(R):
    S=R['scale'];Q=R['ratio_scale'];K=R['normalized_scale'];sg=R['summary']
    def fmt(x,k=K):return r22._buch_fmt(x,k,5)
    def line(xs):return '| '+' | '.join(map(str,xs))+' |'
    def hd(xs):return [line(xs),line(['---']*len(xs))]
    out=['## Rational overlap and cofactor centers','','Write L=N/π(N)+1+π(N)/(N+π(N)), V(p)=∏ over primes r≤p of (1−1/r), h(p)=V(N)/V(p), and x=⌊N²/q⌋. The prospective overlap estimate sums 4N/[pqL(2−h(p)−h(q))] over z<p<q with pq²≤U. Every denominator is tested using its lower endpoint. The estimate uses only rational quantities. Its safety multiplier applies to the lower endpoint before taking the integer floor.',
         '', 'For R1_Lrat the per-source center is 2N(1+H₁)/[qL(2−h(q))], where H₁ sums 1/p over z<p≤min(N,⌊x/z⌋). For DiscSemi_Lrat, multiply 2N/(qL) by the sum of 1/(2−h(q)) and 1/[p(2−h(q)−h(p))] over z<p≤min(N,⌊√x⌋), with the prime term included once. The continuous Buchstab benchmark and the separate Euler recalibration use analytic constants. M and B reproduce all the pooled source counts and outward benchmark intervals from the preceding run.','',
         '### Overlap and species proportions','',
         'The proposed reference proportions for P, S₂, N₃, C and D, each divided by T, are '+', '.join(fmt(v) for v in sg['reference_proportions'])+'. The shell census below gives the observed minimum, arithmetic mean and maximum in that order. These finite values do not establish a limiting distribution.','']
    out+=hd(['N block','C / C_rat min, mean, max','(C − C_rat) / √T min, mean, max'])
    for b in sg['blocks']:
        out.append(line([str(b['first'])+'–'+str(b['last'])]+[' / '.join(fmt(x) for x in b[k]) for k in ('actual_C_over_Crat','residual_over_sqrtT')]))
    out+=['']+hd(['N block','Species','Minimum / T','Mean / T','Maximum / T'])
    for b in sg['blocks']:
        for name,tr in zip(('P','S₂','N₃','C','D'),b['species']):
            out.append(line([str(b['first'])+'–'+str(b['last']),name]+[fmt(x) for x in tr]))
    out+=['','### Mertens, continuous Buchstab and the corrected rational models','',
          'MAE columns average the absolute shellwise error after the indicated normalization. Retained is relative to Mertens on the same block. The final column reports signs of the four pooled narrow cells, with W+ first on each band.','']
    out+=hd(['N block','Model','MAE / T','Retained','MAE / √T','Retained','Narrow signs'])
    for b in sg['blocks']:
        for name in R['models']:
            m=b['models'][name]
            out.append(line([str(b['first'])+'–'+str(b['last']),name]+[fmt(m[k]) for k in ('mean_abs_T','retained_mean_abs_T','mean_abs_sqrtT','retained_mean_abs_sqrtT')]+[''.join(m['narrow_signs'])]))
    out+=['','Across all 28 pooled narrow cells, positive/negative signs are '+', '.join(f"{name} {t['+']}/{t['−']}" for name,t in sg['narrow_signs'].items())+'.',
          '', 'The calibration multiplies the DiscSemi center by V(z) exp(γ) ln(z). The fraction explained is one minus the ratio of the after/before mean absolute center gaps to B, normalized per shell. Negative values denote larger gaps. Actual shell MAEs for both versions are in the preceding table.','']
    out+=hd(['N block','z and Euler factor','Mean abs gap before / √T','Mean abs gap after / √T','Explained / √T','Explained / T'])
    for b in sg['blocks']:
        g=b['calibration_effect']
        cal=', '.join(str(z)+' '+fmt(v,Q) for z,v in b['calibration_by_z'].items())
        out.append(line([b['first'],cal]+[fmt(g[k]) for k in ('before_mean_abs_center_per_sqrtT','after_mean_abs_center_per_sqrtT','fraction_explained_sqrtT','fraction_explained_T')]))
    out+=['','### Per-shell rational envelopes and center errors','',
          'The five error columns give the observed D minus the prospective center in incidence units. Bands and smallest denominator lower bounds are recorded per shell in the receipt.','']
    out+=hd(['N','T','C','C_rat interval','C/C_rat','(C−C_rat)/√T']+list(R['models']))
    for r in R['rows']:
        centers=[r22._buch_sum([b[i+1] for b in r['bands']]) for i in range(len(R['models']))]
        err=[fmt((r['D']*S-u,r['D']*S-l),S) for l,u in centers]
        out.append(line([r['N'],r['T'],r['C'],fmt(r['C_rat'],S),fmt(r['actual_over_Crat']),fmt(r['residual_sqrtT'])]+err))
    return '\n'.join(out)


def rational24(rows,sources,species):
    S=1<<24; Q=1<<28; K=r22._BUCH_K
    ps=np.asarray(sources,np.int64)
    vl,vh,hl,hh=r23._b23_rat_prefix(ps,1<<48)
    logs,eg,lc=r22._buch_log_gamma_audit(set(sources)|{int(r['N']) for r in rows}|{int(r['z']) for r in rows},S)
    lp=np.array([logs[int(p)] for p in ps],np.int64)
    series=[];spots=[]; small_controls=[]
    for hn in (64,100,144,256):
        sub=np.array(r21._l21_sources(hn),np.int64);zz=math.isqrt(hn)
        aa,bb,cc,dd=r23._b23_rat_prefix(sub,1<<48)
        _,_,ci,_,npair,_=_r24_chart(hn,zz,sub,aa,bb,cc,dd,int(sub.searchsorted(zz,'right')),len(sub))
        exact=c24_exact_rat(hn)
        assert ci[0]<=exact*S<=ci[1] and npair>0
        small_controls.append([hn,npair,ci,math.floor(exact*S),math.ceil(exact*S)])
    for row,sp in zip(rows,species):
        n,z,T,D=map(int,(row['N'],row['z'],row['T'],row['D']))
        assert n==sp['N']
        i,j=row['q_slice'];q=ps[i:j];L=_r24_ruler(n,j)
        assert j==int(ps.searchsorted(n,side='right')) and i==int(ps.searchsorted(z,side='right'))
        R1,semi,cr,den,nc,ns=_r24_chart(n,z,ps,vl,vh,hl,hh,i,j)
        v=r21.b21_mult(z,tuple(int(p) for p in ps[:i]))
        zlo,zhi=logs[z];ln,rn=logs[n];qlog=lp[i:j]
        ul=np.maximum(2*S,(2*ln-qlog[:,1])*S//zhi)
        uh=-(-(2*rn-qlog[:,0])*S//zlo)
        rl,rh=r22.buch_bounds(ul,uh,S,eg[0],eg[1])
        mfac=2*n*v*S
        ml=math.floor(mfac)//q;mh=-(-math.ceil(mfac)//q)
        bl=ml*rl//S;bh=-(-mh*rh//S)
        # Directed correction to model amplitude, evaluated only as a diagnostic.
        cal=[v*Fraction(eg[0]*zlo,S*(1<<34)),v*Fraction(eg[1]*zhi,S*(1<<34))]
        cal_ticks=[math.floor(cal[0]*Q),math.ceil(cal[1]*Q)]
        # Calibrate each band after pooling to prevent needless per-source rounding.
        edges=[r20.split20(n,2,5),r20.split20(n,1,4),r20.split20(n,3,25)]
        band=2*np.searchsorted(edges,q,side='left')+(q%4==3)
        bands=[]
        for g in range(8):
            mask=band==g
            co=[[int(a[mask].sum()),int(b[mask].sum())] for a,b in ((ml,mh),(bl,bh),R1,semi)]
            co.append([co[-1][0]*cal_ticks[0]//Q,-(-co[-1][1]*cal_ticks[1]//Q)])
            bands.append([int(np.sum(row['obs'][mask]))]+co)
        assert sum(b[0] for b in bands)==D
        if n==row['block']:
            ss=ps[:j].tolist()
            indices=[int(q.searchsorted(n//2)),len(q)-1] if not spots else [len(q)-1]
            for t in indices:
                er,ed=_r24_model_spot(n,int(q[t]),ss)
                assert int(R1[0][t])<=er*S<=int(R1[1][t]) and int(semi[0][t])<=ed*S<=int(semi[1][t])
                spots.append([n,int(q[t]),math.floor(er*S),math.ceil(er*S),math.floor(ed*S),math.ceil(ed*S)])
        if not series:
            # All source terms of the first full research shell are independently
            # reduced fractions, then outward-rounded separately before summation.
            exact_l=exact_h=exact_count=0
            for term in _r24_exact_cterms(n,ps[:j].tolist()):
                exact_l+=math.floor(term*(1<<58));exact_h+=math.ceil(term*(1<<58));exact_count+=1
            assert exact_count==nc and cr[0]*(1<<34)<=exact_l<=exact_h<=cr[1]*(1<<34)
            small_controls.append([n,nc,cr,exact_l//(1<<34),-(-exact_h//(1<<34))])
        C=int(sp['C']); er=[C*S-cr[1],C*S-cr[0]]
        species_values=[int(sp['P']),int(sp['S2']),int(sp['N3']),C,D]
        series.append(dict(N=n,z=z,T=T,D=D,C=C,species_values=species_values,
                           block=row['block'],C_rat=cr,actual_over_Crat=r22._buch_div((C*S,C*S),cr,K),
                           residual_sqrtT=r22._buch_norm(er,T,S,True),safe=[(v.numerator*cr[0])//(v.denominator*S)<=C for v in KAPPAS],
                           calibration=cal_ticks,L_rat=str(L),minimum_den_ticks=den,C_terms=nc,semi_terms=ns,bands=bands))
    summary=_r24_summary(series,S,Q,eg,logs)
    return dict(rows=series,scale=S,ratio_scale=Q,normalized_scale=K,models=list(_R24_NAMES),
                summary=summary,gates=summary['gates'],constants_check=lc,
                exact_controls={'C_shell_N_terms_bulk_enclosure_independent_Q24':small_controls,
                                'R1_DiscSemi_exact_terms_N_q_round_to_Q24':spots},
                schema={'bands':'[observed, M, B, R1_Lrat, DiscSemi_Lrat, calibrated_DiscSemi]; centers outward in scale ticks. The uncalibrated rational models and C_rat use no analytic constants.',
                        'denominator':'minimum_den_ticks/ratio_scale bounds 2−V(N)/V(q)−V(N)/V(p) from below on every used cross term. C_rat uses q<p and q*p*p<=U. DiscSemi includes p*p*q<=N*N and permits p=q.',
                        'exact':'c24_exact_rat(N) reconstructs the complete rational sum using only N-capped sources. Prefix boxes avoid gigantic common denominators in the 388-shell sweep. Full controls at auxiliary N and separate exact terms throughout the first grid shell check the accumulated boxes.',
                        'species_values':'[P,S2,N3,C,D]. Calibration is an analytic diagnostic with ratio_scale ticks. actual_over_Crat and residual_sqrtT are in normalized_scale ticks.'})

# MACRO WAVES HERE

def _macro_prefix(sig):
    out=np.empty(len(sig)+1,np.int32)
    out[0]=0
    np.cumsum(sig,out=out[1:],dtype=np.int32)
    return out


def _macro_peak(positions,walk):
    if not len(positions):
        return None
    squares=walk.astype(np.int64)*walk
    assert int(squares.max())*int(positions.max())<1<<63
    i=int(np.argmax(squares/positions))
    assert np.all(squares*int(positions[i])<=positions.astype(np.int64)*int(squares[i]))
    return [int(positions[i]),int(walk[i]),str(Fraction(int(squares[i]),int(positions[i])))]


def _macro_fold(d):
    t=d*(d-1)//2
    Q=t+t+d
    def summation(a,b):
        return (a+b)*(b-a+1)//2
    u=summation(Q-d+1,Q)
    f=summation(t,t+d-1)
    lifted=u+t
    assert lifted-f-f==d==math.isqrt(Q) and lifted==Q*d and (f+f)*Q==(Q-1)*lifted
    return Q


def _macro_dot(w,v):
    assert int(w[0])>=0 and int(w.max())*len(w)<1<<63
    # The path may have either sign. Total variation of weight ticks bounds this dot.
    assert int(w.sum())*int(np.max(abs(v),initial=0))<1<<63
    return int(np.dot(w,v.astype(np.int64,copy=False)))


def _macro_cell(prefix,support,w,drops,V,U,A,k):
    B=np.arange(((V+A-1)//A)*A,U+1,A,dtype=np.int32)
    p=prefix[B-V]
    ds=np.diff(p)
    active=np.diff(support[B-V])
    en=int(np.dot(ds.astype(np.int64),ds))
    per=len(ds)*A
    assert np.all(abs(ds)<=active) and np.all(active<=A) and np.all((active-ds)%2==0)
    starts=np.r_[V+1,B[B>V+1]]
    ends=np.r_[starts[1:],U+1]
    slow=prefix[np.maximum(V,(starts//A)*A)-V]
    slow_weights=w[starts-V-1]
    slow_drop=np.r_[slow_weights[:-1]-slow_weights[1:],slow_weights[-1]]
    gross_slow=_macro_dot(slow_drop,abs(slow))
    gross_fast=0
    for j in range(0,len(starts),256):
        st,enpt=starts[j:j+256],ends[j:j+256]
        l,r=int(st[0])-V-1,int(enpt[-1])-V-1
        residual=prefix[l+1:r+1]-np.repeat(slow[j:j+256],enpt-st)
        gross_fast+=_macro_dot(drops[l:r],abs(residual))
    ev=int(support[-1]); den=(1<<55)*V*V*V
    upper=Fraction(k*(gross_slow+gross_fast+3*ev),den)+Fraction(k,3*U*U*U)
    def frac(a,b):
        return str(Fraction(a,b)) if b else None
    return {'start_boundary':int(B[0]),'start_prefix':int(p[0]),'W':len(ds),'total_events':ev,
            'peak':_macro_peak(B[1:],p[1:]),'all_boundary_peak':_macro_peak(B,p),
            'mean_square_over_A':frac(en,per),'active_density':frac(int(active.sum()),per),
            'second_per_active':frac(en,int(active.sum())),
            'lags':[frac(int(np.dot(ds[:-h].astype(np.int64),ds[h:])),en) if len(ds)>h else None for h in (1,2)],
            'sum_delta':int(ds.sum()),'energy':en,'complete_events':int(active.sum()),
            'gross_ticks':[gross_slow,gross_fast],'fast_over_slow':frac(gross_fast,gross_slow),
            'gross_upper_with_tail':str(upper),'gross_h1':r18._b_pass(upper,k),
            'gross_tenth':r18._b_pass(10*upper,k),'increments':r21.pack21(ds,'<i2'),
            'support_counts':r21.pack21(active,'<u2')},ds


def _macro_cross(left,right):
    x,y=left.astype(np.int64),right.astype(np.int64)
    n=len(x); dot=int(x@y)
    xx,yy=int(x@x),int(y@y)
    sx,sy=int(x.sum()),int(y.sum())
    cx,cy=n*xx-sx*sx,n*yy-sy*sy
    cxy=n*dot-sx*sy
    def signed_square(a,d):
        assert a*a<=d
        return str(Fraction((a>0)-(a<0),d)*a*a) if d else None
    return {'raw_dot':dot,'signed_cosine_squared':signed_square(dot,xx*yy),
            'centered_covariance':str(Fraction(cxy,n*n)) if n else None,
            'signed_pearson_squared':signed_square(cxy,cx*cy)}


def _macro_fit(rows):
    out={}
    def fit(x,y):
        n=len(x)
        sx=sum(x);sy=sum(y)
        xx=n*sum(a*a for a in x)-sx*sx
        xy=n*sum(a*b for a,b in zip(x,y))-sx*sy
        yy=n*sum(b*b for b in y)-sy*sy
        return [str((sy-xy*sx/xx)/n),str(xy/xx),str(xy*xy/(xx*yy))]
    for name in r23.FACTORS:
        subset=[r for r in rows if r['channel']==name]
        y=[Fraction(r['fast_over_slow']) for r in subset]
        x=[Fraction(r['A'],r['V']) for r in subset]
        m=[Fraction(r['m']) for r in subset]
        trends=[]
        for A in r23.ANCHORS:
            series=sorted((r['m'],Fraction(r['fast_over_slow'])) for r in subset if r['A']==A)
            changes=[b[1]<a[1] for a,b in zip(series,series[1:])]
            trends.append([A,sum(changes),len(changes),str(series[-1][1]/series[0][1])])
        out[name]={'A_over_V':fit(x,y),'ratio_squared_vs_A_over_V':fit(x,[v*v for v in y]),
                   'm':fit(m,y),'trends':trends}
    return out


def _macro_control(data):
    m=11;k=420*m*m*m*m;V=math.isqrt(4*k-1)+1;U=8*m*m*m
    n=np.arange(V+1,U+1,dtype=np.int32)
    w=r21.a21_weights(V,U,k)
    drops=np.r_[w[:-1]-w[1:],w[-1]]
    trial=[]
    for a in range(V+1,U+1):
        x=a;mult=0;square=False
        for p in range(2,math.isqrt(a)+1):
            if x%p==0:
                mult+=1;x//=p
                while x%p==0:
                    x//=p;square=True
        trial.append(0 if square else (-1,1)[(mult+int(x>1)+1)%2])
    assert np.array_equal(trial,data.mu[n])
    checks=[]
    for channel in range(4):
        c4=(0,1,0,-1);c3=(0,1,-1)
        sig=[mu*((a%2),c4[a%4],c3[a%3],c4[a%4]*c3[a%3])[channel] for a,mu in zip(range(V+1,U+1),trial)]
        arr=np.array(sig,np.int8)
        p=_macro_prefix(arr);support=_macro_prefix(arr!=0)
        for A in r23.ANCHORS:
            block,ds=_macro_cell(p,support,w,drops,V,U,A,k)
            inc=[];walk=last=0;best=allbest=None
            dense_slow=dense_fast=0
            for a,sign,drop in zip(range(V+1,U+1),sig,drops):
                walk+=sign
                if a%A==0:
                    assert math.isqrt(_macro_fold(a))==a
                    val=Fraction(walk*walk,a)
                    allbest=val if allbest is None else max(allbest,val)
                    if a-A>=V:
                        inc.append(walk-last)
                        best=val if best is None else max(best,val)
                    last=walk
                dense_slow+=int(drop)*abs(last)
                dense_fast+=int(drop)*abs(walk-last)
            assert inc==ds.tolist() and block['gross_ticks']==[dense_slow,dense_fast]
            assert (str(best) if best is not None else None)==(block['peak'][2] if block['peak'] else None)
            assert str(allbest)==block['all_boundary_peak'][2]
            checks.append([r23.FACTORS[channel],A,inc,block['peak'],block['all_boundary_peak']])
    return checks


def macro24(old23):
    old={r['m']:r for r in old23['A_rows']}
    ms=sorted(old)
    top=max(ms);data,spine=r21.native21(8*top*top*top);rows=[];pairs=[];folds=[];waveforms=[]
    assert json.loads(r21.json21(spine))==old23['A_spine']
    control=_macro_control(data)
    for m in ms:
        base=old[m];k,V,U=(base[which] for which in ('k','V','U'))
        assert k==420*m*m*m*m and V==math.isqrt(4*k-1)+1 and U==8*m*m*m
        wave=r22.folded_wave(m,data)
        assert wave==next(row for row in old23['A_waveforms'] if row['m']==m)
        waveforms.append(wave)
        n=np.arange(V+1,U+1,dtype=np.int32)
        w=r21.a21_weights(V,U,k)
        drops=np.r_[w[:-1]-w[1:],w[-1]]
        assert np.all(drops>=0)
        mu=data.mu[V+1:U+1]
        for i,name in enumerate(r23.FACTORS):
            if i==0:
                sig=np.where(n%2,mu,0)
            elif i==1:
                sig=mu*np.take(np.array((0,1,0,-1),np.int8),n%4)
            elif i==2:
                sig=mu*np.take(np.array((0,1,-1),np.int8),n%3)
                even=n[(n%2==0)&(sig!=0)]
                b=even//2
                assert np.all(b%2==1) and np.all(sig[even-V-1]==data.mu[b]*np.take(np.array((0,1,-1),np.int8),b%3))
            else:
                c4=np.array((0,1,0,-1),np.int8);c3=np.array((0,1,-1),np.int8)
                sig=mu*np.take(c4,n%4)*np.take(c3,n%3)
            p=_macro_prefix(sig);support=_macro_prefix(sig!=0)
            for A in r23.ANCHORS:
                # First-owner quotient and local remainder on the actual signed support.
                for first in range(0,len(n),65536):
                    part=n[first:first+65536];take=sig[first:first+65536]!=0
                    a=part[take].astype(np.int64)
                    outer=data.owner0[a];q=np.where(outer>0,outer,a)
                    assert np.all(np.where(outer>0,data.owner_cof[a],1)*q==a)
                    t,sl=np.divmod(a,A);step,phase=np.divmod(A,q)
                    carry,rem=np.divmod(t*phase+sl,q)
                    assert np.all(rem==0) and np.array_equal(t*step+carry,a//q)
                row,ds=_macro_cell(p,support,w,drops,V,U,A,k)
                hist=base['waves'][str(A)][name]
                assert row['total_events']==sum(v[5] for v in hist.values())
                assert all(cur<=sum(v[j] for v in hist.values()) for j,cur in enumerate(row['gross_ticks'],1))
                if i==0:
                    assert row['gross_ticks']==hist['joint_odd'][1:3]
                row.update(m=m,k=k,V=V,U=U,A=A,channel=name)
                rows.append(row)
                if i!=0:
                    continue
                source=data.owner0[V+1:U+1];locked=np.where(source>0,source,n)
                keep=b_pulse_z(A,locked)>0
                assert not np.any(keep&(locked==n))
                lsig=np.where(keep,sig,0)
                lp=_macro_prefix(lsig);lc=_macro_prefix(lsig!=0)
                lr,ld=_macro_cell(lp,lc,w,drops,V,U,A,k)
                rr,rd=_macro_cell(p-lp,support-lc,w,drops,V,U,A,k)
                assert np.array_equal(ds,ld+rd)
                assert row['energy']==lr['energy']+rr['energy']+2*int(ld.astype(np.int64)@rd)
                pairs.append(dict(m=m,A=A,locked=lr,rough=rr,cross=_macro_cross(ld,rd)))
            del p,support,sig
        boundaries={V,U}
        for A in r23.ANCHORS:
            boundaries.update(range(((V+A)//A)*A,U+1,A))
        for a in boundaries:
            q=_macro_fold(a)
            if a>V:
                assert int(w[a-V-1])==(1<<55)*V*V*V//(q*q)
        folds.append([m,len(boundaries),V,U,_macro_fold(V),_macro_fold(U)])
        del n,w,drops
    neg=sum(Fraction(r['lags'][0])<0 for r in rows)
    fit=_macro_fit(rows)
    return {'rows':rows,'split':pairs,'dense_m11':control,'fit':fit,'physical':data.ops,
            'full_spine':spine,'folded_waveforms':waveforms,
            'folded_checks_m_count_V_U_QV_QU':folds,
            'lag1_negative_count':neg,'gates':{'MACRO-C-BELOW-ONE':all(Fraction(r['peak'][2])<1 for r in rows),
            'MACRO-LAG1-NEGATIVE-ALL':neg==len(rows),'MACRO-GROSS-H1-ALL':all(r['gross_h1'] for r in rows),
            'MACRO-DENSE-M11':len(control)==12,'MACRO-ENDPOINTS-84':len(rows)==84}}


def macro_tables24(result):
    def fmt(s):
        return 'undefined' if s is None else f'{float(Fraction(s)):.6f}'
    def signed_root(s):
        if s is None:return 'undefined'
        x=float(Fraction(s))
        return f'{math.copysign(math.sqrt(abs(x)),x):.6f}'
    lines=['## B1. Character increments on complete waves','',
           'Each wave is (b,b+A] with b and b+A in [V,U]. The principal channel uses odd squarefree addresses. The conductor-three channel includes the physical even lift. The envelope compares each completed-wave endpoint with the actual prefix at V, including the displacement before the first complete wave. The receipt also gives the peak across all anchored boundaries, including the endpoint of the initial clipped wave.',
           '', 'The variance column is the uncentered second moment per address. Density counts the actual squarefree character support. Lags use the full increment energy as denominator. Gross costs cover the entire clipped carrier and use one tail. The receipt stores the signed increment and support series in chronological order as little-endian 16-bit integers, compressed with zlib and base85.',
           '', '| m | A | Channel | Waves | C macro | Second moment / A | Support density | Lag 1 | Lag 2 | Gross fast / slow | Gross + tail in h=1 units |',
           '|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|']
    for r in result['rows']:
        h1=r22.normalized(r['gross_upper_with_tail'],r['k'])
        lines.append(f"| {r['m']} | {r['A']} | {r['channel']} | {r['W']} | {signed_root(r['peak'][2])} | {fmt(r['mean_square_over_A'])} | {fmt(r['active_density'])} | {fmt(r['lags'][0])} | {fmt(r['lags'][1])} | {fmt(r['fast_over_slow'])} | {h1:.6f} |")
    lines+=['','### Locked and joint-rough increments on the odd principal channel','',
            'The raw dot product and signed cosine quantify uncentered association. Pearson centers both series by their own empirical means. The receipt gives exact signs and squared values, separate lag statistics, both increment series, and gross costs.',
            '', '| m | A | Locked C | Rough C | Locked second / A | Rough second / A | Locked lag 1 / 2 | Rough lag 1 / 2 | Cross dot | Cosine | Pearson |',
            '|---:|---:|---:|---:|---:|---:|---|---|---:|---:|---:|']
    for pair in result['split']:
        l,r,c=pair['locked'],pair['rough'],pair['cross']
        lines.append(f"| {pair['m']} | {pair['A']} | {signed_root(l['peak'][2])} | {signed_root(r['peak'][2])} | {fmt(l['mean_square_over_A'])} | {fmt(r['mean_square_over_A'])} | {fmt(l['lags'][0])} / {fmt(l['lags'][1])} | {fmt(r['lags'][0])} / {fmt(r['lags'][1])} | {c['raw_dot']} | {signed_root(c['signed_cosine_squared'])} | {signed_root(c['signed_pearson_squared'])} |")
    lines+=['','### Measured scaling of the gross ratio','',
            'Each fit uses ordinary least squares on all 21 cells for one character. The receipt gives exact rational intercepts, slopes and R². The squared-ratio fit tests square-root scaling. At fixed A, the final columns count strictly decreasing adjacent m steps out of six.',
            '', '| Channel | Slope vs A/V | R² | Squared slope vs A/V | R² | Slope vs m | R² | Decreases at A=900 / 3600 / 5040 |',
            '|---|---:|---:|---:|---:|---:|---:|---|']
    for name,f in result['fit'].items():
        a,b,c=f['A_over_V'],f['ratio_squared_vs_A_over_V'],f['m']
        lines.append(f"| {name} | {fmt(a[1])} | {fmt(a[2])} | {fmt(b[1])} | {fmt(b[2])} | {fmt(c[1])} | {fmt(c[2])} | "+' / '.join(str(q[1]) for q in f['trends'])+' |')
    return lines


# OCTIC CERTIFICATES HERE

def octic_bands24(co,x):
    h,g,f,e,d,c,b,a,leading=co
    assert leading==1
    x2=x*x; x3=x2*x; x5=x3*x2; x7=x5*x2
    return (x+a)*(x7+g)+(b*x+c)*x5+(d*x+e)*x3+f*x2+h-a*g


def octic_integer24(co,n,den):
    """Integral four-band evaluation, scaled by the leading coefficient and denominator to degree eight."""
    h,g,f,e,d,c,b,a,lead=co
    n2=n*n; n3=n2*n; n5=n3*n2; n7=n5*n2
    d2=den*den; d4=d2*d2; d6=d4*d2; d7=d6*den; d8=d4*d4
    return ((lead*n+a*den)*(lead*n7+g*d7)+lead*(b*n+c*den)*n5*d2
            +lead*(d*n+e*den)*n3*d4+lead*f*n2*d6+(h*lead-a*g)*d8)


def octic_candidates24(co,bound,D):
    if len(co)<9:
        return r23.septic_candidates(co,bound,D)
    derivative=[i*c for i,c in enumerate(co) if i]
    # Critical points are search seeds. Sturm and original interval signs certify completeness.
    coarse=1<<36
    cuts={-bound*D,bound*D}
    cuts.update(((a+b)//2)*(D//coarse) for a,b in r23.septic_candidates(derivative,bound,coarse))
    cuts=sorted(cuts)
    values=[octic_integer24(co,a,D) for a in cuts]
    boxes=[(a,a) for a,v in zip(cuts,values) if not v]
    for a,b,fa,fb in zip(cuts,cuts[1:],values,values[1:]):
        if fa*fb>=0:continue
        while b-a>2:
            x=(a+b)//2
            fx=octic_integer24(co,x,D)
            if fx==0:
                a=b=x;break
            if (fa>0)==(fx>0):a=x
            else:b=x
        boxes.append((a,b))
    return sorted(boxes)


def octic_cell24(name,box,D,C,R):
    assert box[-1][0]>0
    monic=[]
    for lo,hi in box[:-1]:
        ends=[v/t for v in (lo,hi) for t in box[-1]]
        monic.append((min(ends),max(ends)))
    monic.append((Fraction(1),Fraction(1)))
    exact=all(lo==hi for lo,hi in box)
    centre=[lo if exact else Fraction(round((lo+hi)*C/2),C) for lo,hi in monic]
    radii=[max(abs(center-a),abs(center-b)) for center,(a,b) in zip(centre,monic)]
    parts=r21.a21_exact_parts(centre) if exact else [(centre,1)]
    roots=[];sturm=[]
    for poly,mult in parts:
        den=math.lcm(*(v.denominator for v in poly))
        co=[int(den*v) for v in poly]
        if min(co)>0:
            limit=2+max((a+b-1)//b for a,b in zip(co,co[1:]))
        else:
            limit=2+max((abs(a)+co[-1]-1)//co[-1] for a in co[:-1])
        count,simple=r19._c19_sturm(co)
        cands=octic_candidates24(co,limit,D)
        assert simple and len(cands)==count
        sturm.append([len(poly)-1,mult,count])
        for ai,bi in cands:
            pad=8
            while True:
                a=Fraction(ai-pad,D); b=Fraction(bi+pad,D)
                if mult%2==0:break
                lo=r21.a21_coeff_iv(box,a); hi=r21.a21_coeff_iv(box,b)
                if lo[1]<0<hi[0] or hi[1]<0<lo[0]:break
                pad+=pad
                assert pad<D
            ai-=pad; bi+=pad
            assert r21.a21_horner(poly,a)*r21.a21_horner(poly,b)<0
            x=(a+b)/2
            mono=math.ceil(R*(abs(octic_bands24(centre,x))+r21.a21_horner(radii,abs(x))))
            raw=math.ceil(R*max(map(abs,r21.a21_coeff_iv(box,x))))
            assert raw<=1
            roots.append([ai,bi,mult,mono,raw])
    roots.sort()
    assert all(a[1]<b[0] for a,b in zip(roots,roots[1:]))
    if not exact:assert len(roots)==8 and all(b<0 for a,b,*_ in roots)
    return {'name':name,'roots':roots,'sturm_degree_multiplicity_real':sturm,
            'input_coefficient_intervals':[[str(a),str(b)] for a,b in box]}


def octic_midpoint_audit24(box,row,D,R):
    # Independently choose the two coefficient corners giving the true extremes at x.
    for a,b,m,mono,raw in row['roots']:
        x=Fraction(a+b,2*D)
        neg=[x<0 and i%2==1 for i in range(9)]
        corner_min=[iv[int(sign)] for iv,sign in zip(box,neg)]
        corner_max=[iv[int(not sign)] for iv,sign in zip(box,neg)]
        lo=r21.a21_horner(corner_min,x);hi=r21.a21_horner(corner_max,x)
        assert lo<=hi and math.ceil(R*max(abs(lo),abs(hi)))==raw<=1
    return len(row['roots'])


def octic_history24():
    # Read the Jensen sections of the three sealed archives on the Run 24 input list.
    archived=[]
    counts=[]
    for run,key in ((21,'A_quintics'),(22,'A_sextics'),(23,'A_septics')):
        path,=(ROOT/'research').glob('Run'+str(run)+'*/receipt*.json')
        data=path.read_bytes()
        section=json.loads(data)['results'][key]
        D=int(section['D']);degree=run-16
        if run==21:
            counts.extend(section['historical_root_brackets_replayed'][str(d)] for d in (3,4))
        rows=section['jensen']
        assert len(rows)==len({v['name'] for v in rows})==33
        checked=0
        for row in rows:
            box=[tuple(map(Fraction,iv)) for iv in row['input_coefficient_intervals']]
            assert len(box)==degree+1 and len(row['roots'])==degree
            previous=None
            for a,b,m,*residuals in row['roots']:
                assert a<b<0 and m==1 and (previous is None or previous<a)
                left=r21.a21_coeff_iv(box,Fraction(a,D))
                right=r21.a21_coeff_iv(box,Fraction(b,D))
                assert left[1]<0<right[0] or right[1]<0<left[0]
                checked+=1;previous=b
        counts.append(checked)
        if run>=22:assert section['cumulative_jensen_count']==sum(counts)
        archived.append(dict(run=run,degree=degree,polynomials=len(rows),original_box_brackets=checked,
                             receipt_sha256=hashlib.sha256(data).hexdigest()))
    assert counts==[99,132,165,198,231]
    return counts,archived


def octics24(old16):
    from itertools import product
    D=1<<432; C=1<<528; R=1<<300
    grids=((-3,Fraction(1,3)),(-1,Fraction(1,2)),(0,2),(-2,1),(0,3),(-4,0),(0,2),(-2,0))
    points=(Fraction(-4),Fraction(-3,2),Fraction(-1,2),Fraction(0),Fraction(1,3),Fraction(2),Fraction(7,4))
    checked=0
    for v in product(*grids):
        co=list(map(Fraction,v))+[Fraction(1)]
        den=math.lcm(*(a.denominator for a in co)); ints=[int(den*a) for a in co]
        for x in points:
            want=r21.a21_horner(co,x)
            assert octic_bands24(co,x)==want
            n=x.numerator;d=x.denominator;dd=d*d;d4=dd*dd
            assert octic_integer24(ints,n,d)==want*den*den*d4*d4
            checked+=1
    grid_co=list(map(Fraction,('-9/4','2/3','-7/8','1/5','2','-3/2','5/7','1/4','1')))
    den=math.lcm(*(a.denominator for a in grid_co));ints=[int(v*den) for v in grid_co]
    address_scale=256;d2=address_scale*address_scale;d4=d2*d2
    dyadic_points=0
    for n in range(-864,865):
        x=Fraction(n,address_scale);want=r21.a21_horner(grid_co,x)
        assert octic_bands24(grid_co,x)==want
        assert octic_integer24(ints,n,address_scale)==want*den*den*d4*d4
        dyadic_points+=1
    anchors=(-7,-5,-3,-1,1,2,4,6)
    fixed=[('sparse-x8-x-1',[-1,-1,0,0,0,0,0,0,1]),
           ('integer-eight',r21.a21_linear_factors(anchors)),
           ('irrational-eight-A',r21.a21_linear_factors(anchors,Fraction(1,2))),
           ('irrational-eight-B',r21.a21_linear_factors(anchors,Fraction(-1,2))),
           ('repeated-2-4-2',r21.a21_linear_factors((-3,-3,0,0,0,0,2,2)))]
    classical=[];irr=[]
    for name,co in fixed:
        if name.startswith('irrational'):
            primitive=[int(2*v) for v in co]
            assert primitive[-1]==2 and primitive[0]%2==1 and all(v%2==0 for v in primitive[1:])
            # A primitive leading coefficient of two leaves only denominators one and two.
            # Evaluate all numerator residue classes required for each denominator.
            assert all(r21.a21_horner(primitive,t)%2==1 for t in (0,1))
            for t in (1,3):
                scaled=sum(v*math.prod([t]*i)*(1<<(8-i)) for i,v in enumerate(primitive))
                assert scaled%4==2
            irr.append({'name':name,'primitive_leading':2,'primitive_constant':primitive[0],
                        'allowed_denominators':[1,2],'integer_value_mod2':1,'odd_numerator_over_two_homogeneous_mod4':2})
        box=[(Fraction(v),Fraction(v)) for v in co]
        classical.append(octic_cell24(name,box,D,C,R))
    counts=[len(row['roots']) for row in classical];multi=[v[2] for v in classical[-1]['roots']]
    assert counts==[2,8,8,8,3] and multi==[2,4,2]
    jensen=[];cache={};audit=0
    for fam in old16['A']['families']:
        name=fam['family'];raw=fam['true_moment_certificate']['raw_even_moment_intervals']
        assert len(raw)>=18
        cache[name]=len(raw)
        gamma=[tuple(Fraction(v)*Fraction(math.factorial(i),math.factorial(i+i)) for v in iv)
               for i,iv in enumerate(raw[:18])]
        for n in range(10):
            box=[tuple(math.comb(8,j)*v for v in gamma[n+j]) for j in range(9)]
            row=octic_cell24(f'{name}/n={n}',box,D,C,R)
            audit+=octic_midpoint_audit24(box,row,D,R)
            jensen.append(row)
    total=sum(len(r['roots']) for r in jensen)
    neg=sum(b<0 for row in jensen for a,b,m,mono,res in row['roots'])
    hist,archive=octic_history24()
    assert len(jensen)==30 and total==neg==audit==240
    return dict(D=D,C=C,R=R,classical=classical,jensen=jensen,cached_moment_count=cache,
                identity_grid_evaluations=checked+dyadic_points,coefficient_address_combinations=checked,
                dense_distinct_dyadic_addresses=dyadic_points,dense_numerator_range=[-864,864],dense_denominator=256,
                dense_coefficients=list(map(str,grid_co)),irrationality=irr,historical_degree_counts=hist,
                archived_original_bracket_replays=archive,archived_septic_cumulative=sum(hist),
                root_columns=['left_over_D','right_over_D','multiplicity','monic_residual_units','input_residual_units'],
                moment_indices_used=[0,17],octic_jensen_count=total,negative_jensen_count=neg,
                cumulative_jensen_count=sum(hist)+total,independent_midpoints=audit,
                checks={'rational_and_integral_grid':checked>=1728 and dyadic_points==1729,
                        'archived_degree_totals':hist==[99,132,165,198,231],
                        'classical_control_counts':counts==[2,8,8,8,3],
                        'irrationality':len(irr)==2,'classical_multiplicity':multi==[2,4,2],
                        'independent_original_box':audit==240},
                gates={'all_octic_jensen_negative':total==neg==240,'cumulative_1065':sum(hist)+total==1065})


def octic_tables24(result):
    lines=['## B2. Degree-eight four-band certificates','',
           f"The four-band and homogeneous integer evaluations agreed with rational Horner evaluation on {result['coefficient_address_combinations']} coefficient/address combinations and on {result['dense_distinct_dyadic_addresses']} distinct consecutive dyadic addresses from −864/256 through 864/256 for one rational polynomial. The sealed moment caches supplied indices 0 through 17. Eight disjoint sign changes on each original coefficient box certify eight simple negative roots. Independent coefficient corners gave the midpoint residual bounds for all 240 brackets.",'',
           'Run 21 records 99 cubic and 132 quartic brackets from its Run 19 replay. The present calculation replayed the original-box signs on all 165 quintic, 198 sextic and 231 septic brackets from Runs 21 through 23. Their historical total is 825, matching the Run 23 receipt. The octics bring the finite total to 1,065.','',
           'For the two irrational controls, 2P(x) ± 1 is primitive with odd constant and leading coefficient 2. Any rational root in lowest terms would have denominator 1 or 2. At integers its value is odd. At odd u over 2, multiplying its value by 128 gives the product of eight odd integers plus or minus 128, again odd. This excludes rational roots for both controls.','',
           '| Classical control | Coefficients, constant first | Sturm counts (factor degree, multiplicity, real roots) | Distinct real roots | Real roots with multiplicity |',
           '|---|---|---|---:|---:|']
    for row in result['classical']:
        co=', '.join(a for a,b in row['input_coefficient_intervals'])
        st=', '.join('('+','.join(map(str,x))+')' for x in row['sturm_degree_multiplicity_real'])
        lines.append(f"| {row['name']} | {co} | {st} | {len(row['roots'])} | {sum(v[2] for v in row['roots'])} |")
    lines+=['','Endpoints in the original variable have common denominator 2⁴³². Residual columns give integer upper bounds in units of 2⁻³⁰⁰. Each even-multiplicity classical root has a sign change on its squarefree factor.','',
            '| Polynomial | Root | Left numerator | Right numerator | Multiplicity | Monic midpoint units | Original midpoint units |',
            '|---|---:|---:|---:|---:|---:|---:|']
    for row in result['classical']+result['jensen']:
        for i,(a,b,m,mono,raw) in enumerate(row['roots'],1):
            lines.append(f"| {row['name']} | {i} | {a} | {b} | {m} | {mono} | {raw} |")
    return lines


def cyclic_caps24(primes, widths):
    """A length-w window fits k torus units exactly when their shortest span is < w."""
    period=math.prod(primes)
    slots,_=r21._l21_slots()
    units=r21._l21_coords(0,period,slots).astype(np.int32)
    for prime in primes:
        if prime>13:
            units=units[b_pulse_z(units,prime)==0]
    assert len(units)==math.prod(p-1 for p in primes)
    largest=max(widths)
    span=[0]
    # Only the wraparound units in a largest-width window can enter.
    tail=units[:units.searchsorted(largest,side="right")]+period
    doubled=np.concatenate((units,tail))
    for step in range(1,len(tail)+largest+1):
        delta=int((doubled[step:step+len(units)]-units).min()) if step<=len(tail) else int(
            np.minimum((units[step:]-units[:-step]).min(),
                       (units[:step]+period-units[-step:]).min()))
        span.append(delta)
        if delta>=largest:break
    assert span[-1]>=largest
    return {w:int(np.searchsorted(span,w,side="left")) for w in widths},len(units)


def log24(w, scale):
    j=w.bit_length()-1
    a,b=r22._buch_log_unit(2,1,scale)
    c,d=r22._buch_log_unit(w,1<<j,scale)
    return j*a+c,j*b+d


def mv_small_widths():
    # Corollary 1 + Lemma 9 of Montgomery–Vaughan apply starting at w=15000.
    # For all smaller widths, binary tiling of native finite cycles gives an
    # independent upper bound using only primes at most the available head.
    lim=15000
    powers=[1<<j for j in range(lim.bit_length())]
    sources=r21._l21_sources(13)
    tables={}
    minimum=None
    Q=1<<48
    for w in range(2,lim):
        alphabet=tuple(p for p in sources if p*p<=w)
        if alphabet not in tables:
            tables[alphabet]=r22.cycle_maxima(alphabet,powers)
        cap=sum(tables[alphabet][p] for p in powers if w&p)
        top=log24(w,Q)[1]
        if cap*top>2*w*Q:
            cap=r22.cycle_maxima(alphabet,[w])[w]
        margin=2*w*Q-cap*top
        assert margin>=0,(w,cap,alphabet)
        minimum=margin if minimum is None else min(minimum,margin)
    return dict(widths=lim-2,first=2,last=lim-1,scale=Q,minimum_scaled_slack=minimum)


def source_counts24(blocks=GRID):
    """Head T and cofactor counts from earlier quotient clips; no physical target tile."""
    sources=r21._l21_sources(blocks[-1][1]); ps=np.array(sources,np.int64)
    slots,head_phases=r21._l21_slots(); rows=[]
    for start,end in blocks:
        ns=np.arange(start,end+1,dtype=np.int64)
        L=ns*ns;U=L+2*ns;heads=[math.isqrt(int(n)) for n in ns]
        left,right=int(L[0]),int(U[-1]);q0=ps.searchsorted(heads[0],"right")
        pool,_=r21._l21_prefix_pools(start,end,ps[q0:ps.searchsorted(end,"right")],
                                     sorted(set(heads)),ps,slots)
        def smallrank(x):
            return (x//30030)*len(slots)+slots.searchsorted(x%30030,side="right")
        total=smallrank(U)-smallrank(L)
        owner_hits={p:(U//30030-L//30030)*len(v)+v.searchsorted(U%30030,"right")-v.searchsorted(L%30030,"right")
                    for p,v in head_phases.items()}
        for i,p in enumerate(sources):
            if p<=13:continue
            if p>heads[-1]:break
            a=left//p;b=right//p
            assert b<left
            earlier=r21._l21_coords(a,b,slots)
            for small in sources[6:i]:
                earlier=earlier[b_pulse_z(earlier,small)==0]
            owner_hits[p]=(np.asarray(heads)>=p)*(earlier.searchsorted(U//p,"right")-earlier.searchsorted(L//p,"right"))
            total-=owner_hits[p]
        for idx,n0 in enumerate(ns):
            n=int(n0);z=heads[idx]
            i,j=map(int,ps.searchsorted([z,n],"right"));q=ps[i:j]
            poolz=pool[z]; lo=L[idx]//q;hi=U[idx]//q
            obs=poolz.searchsorted(hi,"right")-poolz.searchsorted(lo,"right")
            head=[int(v[idx]) for p,v in owner_hits.items() if p<=z]
            assert sum(head)+int(total[idx])==n
            rows.append(dict(N=n,z=z,T=int(total[idx]),D=int(obs.sum()),block=start,q_slice=[i,j],obs=obs,head=head))
    return rows,sources


def species24(row,ps,rank):
    n,z=row["N"],row["z"];i,j=row["q_slice"];q=ps[i:j]
    L=n*n;U=L+2*n;left=L//q;right=U//q
    assert U<(z+1)*(z+1)*(z+1)*(z+1) and U<(int(q[0])*int(q[0]))*(int(q[0])*int(q[0]))
    semi=np.zeros(len(q),np.int64);cube=np.zeros_like(q);base_repeat=np.zeros_like(q)
    top_repeat=np.zeros_like(q);distinct=np.zeros_like(q)
    for s0 in ps[i:ps.searchsorted(math.isqrt(int(right[0])),"right")]:
        s=int(s0);stop=len(q)-int(right[::-1].searchsorted(s*s,"left"))
        lo=np.maximum(left[:stop]//s,s-1);hi=right[:stop]//s
        assert np.all(hi<=n) and np.all(lo<=hi)
        pair=rank[hi]-rank[lo];diag=(lo<s)&(s<=hi)
        semi[:stop]+=pair
        below=int(q[:stop].searchsorted(s,"left"));top_repeat[:below]+=diag[:below]
        distinct[:below]+=pair[:below]-diag[:below]
        if below<stop and q[below]==s:
            base_repeat[below]+=pair[below]-int(diag[below]);cube[below]+=int(diag[below])
    prime=row["obs"]-semi
    assert np.all(prime>=0)
    counts=np.column_stack((prime,cube,base_repeat,top_repeat,distinct))
    perrail=np.array([counts[q%12==a].sum(axis=0) for a in RAILS])
    s2,cu,br,tr,di=map(int,perrail.sum(axis=0))
    triples=cu+br+tr+di;credit=br+tr+2*di
    assert row["D"]-credit==s2+triples
    active=np.flatnonzero(q*q*q<=U)
    idx=active
    # Prior to opening the tile, these columns encode the predicted first-owner ledger.
    ledger=np.column_stack((q[idx],prime[idx],cube[idx],base_repeat[idx],top_repeat[idx],distinct[idx]))
    return dict(N=n,S2=s2,N3=triples,C=credit,P=row["T"]-s2-triples,rail=perrail.tolist(),
                lpf=r21.pack21(ledger,"<i4"))


def hybrids24(rows,ps,species):
    widths=set()
    for r in rows:
        n=r["N"];i,j=r["q_slice"];q=ps[i:j];L=n*n
        widths.update(map(int,np.unique((L+2*n)//q-L//q)))
    caps={}; meta={}
    for last in (17,19):
        alphabet=tuple(map(int,ps[ps<=last]));caps[last],phi=cyclic_caps24(alphabet,widths)
        meta[last]=[math.prod(alphabet),phi]
    # The older Run 23 hybrid charged ceil(2N/q) even when the physical width
    # is one smaller. Replay both conventions so that wheel gain is identifiable.
    ceilwidth=set()
    for r in rows:
        n=r["N"];i,j=r["q_slice"];q=ps[i:j];ceilwidth.update(map(int,np.unique((2*n+q-1)//q)))
    missing=ceilwidth-widths
    if missing:
        for last in (17,19):
            caps[last].update(cyclic_caps24(tuple(map(int,ps[ps<=last])),missing)[0])
    controls=sorted(widths)[:10]
    independent=r22.cycle_maxima(tuple(map(int,ps[ps<=19])),controls)
    assert all(independent[w]==caps[19][w] for w in controls)
    Q=1<<48;mv={w:(2*w*Q)//log24(w,Q)[0] for w in widths if w>=2}
    ret=[]
    for r,c in zip(rows,species,strict=True):
        n=r["N"];i,j=r["q_slice"];q=ps[i:j];L=n*n;w=(L+2*n)//q-L//q
        assert int(w.max())<r["z"]*r["z"] and r["z"]>=19
        v=(2*n+q-1)//q
        def get(table,ix):
            return np.fromiter((table[int(k)] for k in ix),np.int64,count=len(ix))
        t17,t19,m=get(caps[17],w),get(caps[19],w),get(mv,w)
        c17,c19=get(caps[17],v),get(caps[19],v)
        un=np.minimum(t19,m);obs=r["obs"]
        assert np.all(obs<=un) and np.all(t19<=t17)
        dd={}
        for d in DELTAS:
            split=r20.split20(n,d.numerator,d.denominator)
            jcut=int(q.searchsorted(split,"right")); narrow=int(obs[jcut:].sum())
            dd[str(d)]=[split,jcut,narrow]+[int(a[:jcut].sum())+narrow for a in (t17,t19,un,c17,c19)]+[int((m[:jcut]<t19[:jcut]).sum())]
        ret.append(dict(N=n,by_delta=dd))
    return dict(rows=ret,period_phi=meta,widths=[[w,caps[17][w],caps[19][w],mv.get(w)] for w in sorted(widths)],
                brute_widths=controls,mv_small_width_proof=mv_small_widths(),
                columns="split, wide count, exact narrow, U17(actual width), U19(actual width), min(U19,MV), U17(ceil width), U19(ceil width), MV strictly better count")

def unpack24(obj):
    return np.frombuffer(zlib.decompress(base64.b85decode(obj["zlib85"])),dtype=obj["dtype"]).reshape(obj["shape"])


def audit_lpf24(rows,ps,species,blocks=GRID):
    """Direct first-pulse cofactor ranks, independent of the ordered triprime catalogue."""
    slots,_=r21._l21_slots()
    offset=0;checked=0; totals=[0,0]
    for start,end in blocks:
        group=rows[offset:offset+end-start+1]; specs=species[offset:offset+len(group)]
        matrices=[unpack24(c["lpf"]) for c in specs]
        ns=np.arange(start,end+1,dtype=np.int64);L=ns*ns;U=L+2*ns
        sums=np.zeros((len(ns),2),np.int64)
        for p0 in ps[ps>group[0]["z"]]:
            p=int(p0)
            if p*p*p>int(U[-1]):break
            ii=[i for i,r in enumerate(group) if p>r["z"] and p*p*p<=U[i]]
            if not ii:continue
            l=L[ii]//p;h=U[ii]//p;a=r21._l21_coords(int(l[0]),int(h[-1]),slots)
            for d in ps[6:ps.searchsorted(p)]:
                a=a[b_pulse_z(a,d)==0]
            def delta(arr):
                return arr.searchsorted(h,"right")-arr.searchsorted(l,"right")
            bprev=delta(a);a=a[b_pulse_z(a,p)==0];bnow=delta(a)
            for d in ps[ps.searchsorted(p,"right"):ps.searchsorted(math.isqrt(int(h[-1])),"right")]:
                a=a[(a<d*d)|(b_pulse_z(a,d)==0)]
            dpi=delta(a)
            for k,idx in enumerate(ii):
                mat=matrices[idx]; rr=mat[mat[:,0].searchsorted(p)]
                assert p==rr[0] and rr[1]==dpi[k]
                assert bprev[k]-bnow[k]==rr[2]+rr[3]
                assert bnow[k]-dpi[k]==rr[4]+rr[5]
                assert rr[2]==int(l[k]<p*p<=h[k])
                floor_hi=math.isqrt(int(h[k]));floor_lo=max(p,math.isqrt(int(l[k])))
                assert rr[4]==max(0,int(ps.searchsorted(floor_hi,"right")-ps.searchsorted(floor_lo,"right")))
                sums[idx]+=[bprev[k]-bnow[k],bnow[k]-dpi[k]]
            checked+=len(ii)
        assert np.array_equal(sums.sum(axis=1),[c["N3"] for c in specs])
        totals=[int(v) for v in np.asarray(totals)+sums.sum(axis=0)]
        offset+=len(group)
    return dict(checked_owners=checked,repeat_lpf=totals[0],single_lpf=totals[1])


def physical_control24(n,sources):
    """Open one shell after sealing; directly factor every W3 head survivor."""
    z=math.isqrt(n); L=n*n;U=L+2*n;slots,_=r21._l21_slots()
    a=r21._l21_coords(L,U,slots)
    for q in sources:
        if q>z:break
        if q>13:a=a[b_pulse_z(a,q)==0]
    co=a.copy();least=np.zeros(len(a),np.int64);omega=np.zeros(len(a),np.int8)
    distinct=np.zeros_like(omega);least_depth=np.zeros_like(omega)
    for p0 in sources[np.searchsorted(sources,z,"right"):np.searchsorted(sources,n,"right")]:
        p=int(p0);hit=(co>=p*p)&(b_pulse_z(co,p)!=0)
        if not hit.any():continue
        ix=np.flatnonzero(hit);fresh=least[ix]==0;least[ix[fresh]]=p
        distinct[ix]+=1
        while len(ix):
            co[ix]//=p;omega[ix]+=1;least_depth[ix]+=(least[ix]==p)
            ix=ix[b_pulse_z(co[ix],p)!=0]
    # Last unremoved prime can exceed N; a wholly untouched address is prime.
    tail=co>1;omega+=tail;distinct+=tail
    prime=int((omega==1).sum());two=omega==2;three=omega==3
    assert np.all((omega>=1)&(omega<=3))
    rail=[];owner_rows=[]
    for v in RAILS:
        mask=least%12==v;rail.append([int((mask&m).sum()) for m in
             (two,three&(distinct==1),three&(distinct==2)&(least_depth==2),
              three&(distinct==2)&(least_depth==1),three&(distinct==3))])
    for p0 in sources[sources>z]:
        p=int(p0)
        if p*p*p>U:break
        m=least==p
        owner_rows.append([p]+[int((m&v).sum()) for v in (two,three&(distinct==1),three&(distinct==2)&(least_depth==2),
             three&(distinct==2)&(least_depth==1),three&(distinct==3))])
    assert prime==len(a)-int(two.sum())-int(three.sum())
    return dict(N=n,T=len(a),P=prime,S2=int(two.sum()),N3=int(three.sum()),rail=rail,lpf=owner_rows)

def bounded_head24():
    """Certify the small head convention down to N=1."""
    ps=r21._l21_sources(360)
    widths={};cases=[]
    for n in range(1,361):
        z=math.isqrt(n);head=tuple(p for p in ps if p<=z)
        L=n*n;U=L+2*n
        for q in ps:
            if q<=z:continue
            if q>n:break
            l,h=L//q,U//q;w=h-l
            widths.setdefault(head,set()).add(w)
            cases.append((head,q,l,h))
    cap={h:r22.cycle_maxima(h,w) for h,w in widths.items()}
    mv={w:2*w*(1<<48)//log24(w,1<<48)[0] for ww in widths.values() for w in ww if w>=2}
    qualifying=0
    for head,q,l,h in cases:
        w=h-l
        observed=sum(all(b_pulse_z(x,p)==0 for p in head) for x in range(l+1,h+1))
        bound=cap[head][w];znext=next(p for p in ps if not head or p>head[-1])
        if w>=2 and znext*znext>w:
            bound=min(bound,mv[w]);qualifying+=1
        assert observed<=bound
    assert ((),2,2,4) in cases and cap[()][2]==2 and r22.cycle_maxima((2,),[2])[2]==1
    return dict(cases=len(cases),mv_admissible=qualifying,first_unguarded_counterexample=
                dict(N=2,z=1,q=2,cofactor_clip=[2,4],observed=2,unguarded_wheel_cap=1),
                rule="Use only wheel primes through min(19,z). Use MV for w>=2 when every prime up to floor(sqrt(w)) is in the head.")


def crossover24():
    Q=1<<40;S=1<<24;steps=16384
    eg=r22._buch_log_gamma_audit({2,3},S)[1];l3=log24(3,Q)
    def ln(a):
        x,y=a.numerator,a.denominator
        j=0
        while x>2*y:
            y*=2;j+=1
        ln2=r22._buch_log_unit(2,1,Q);v=r22._buch_log_unit(x,y,Q)
        return [Fraction(j*k+h,Q) for k,h in zip(ln2,v)]
    cells={}
    for d in sorted(set(DELTAS)|{Fraction(415,1000),Fraction(416,1000),Fraction(417,1000)}):
        # In the terminal band 2 <= u=4-2a <= 3, u omega(u)=1+ln(u-1).
        width=d/steps
        def value(a):
            log=ln(3-2*a);den=a*(4-2*a)
            return [math.floor(Q*(1+log[0])/den),math.ceil(Q*(1+log[1])/den)]
        nodes=[value(1-d+i*width) for i in range(steps+1)]
        assert all(a[0]>=b[0] for a,b in zip(nodes,nodes[1:]))
        narrow=[4*width*sum(node[0] for node in nodes[1:])/Q,
                4*width*sum(node[1] for node in nodes[:-1])/Q]
        wide=[4*x for x in ln((1-d)/d)]
        # Headroom = 3 − exp(gamma)/4 [2(1+log 3) + Uwide + Unarrow].
        slack=[3-Fraction(eg[1-i],4*S)*(2*(1+Fraction(l3[1-i],Q))+wide[1-i]+narrow[1-i]) for i in (0,1)]
        cells[str(d)]=[math.floor(slack[0]*Q),math.ceil(slack[1]*Q)]
    assert cells['52/125'][1]<0<cells['417/1000'][0]
    return dict(scale=Q,ticks=cells,panels=steps,transition=['52/125','417/1000'],
                assumption="Continuum shell proportions and narrow-source Buchstab density at each prescribed shell.")


def scores24(budgets,rows,credit):
    ratios=[Fraction(u-c,r['T']) for u,r,c in zip(budgets,rows,credit)]
    margin=[r['T']-u+c for r,u,c in zip(rows,budgets,credit)]
    iw=max(range(len(rows)),key=ratios.__getitem__);im=min(range(len(rows)),key=margin.__getitem__)
    return dict(clear=sum(x>0 for x in margin),max_ratio=str(ratios[iw]),worst_N=rows[iw]['N'],
                min_margin=margin[im],min_N=rows[im]['N'])


def scorecards24(rows,hybrid,species,rat):
    zero=[0]*len(rows);C=[r['C'] for r in species]
    bounds={};mult={};cols=('W17','W19','unconditional','ceil17','ceil19')
    for d in DELTAS:
        key=str(d);values=[h['by_delta'][key] for h in hybrid['rows']]
        cell={}
        for j,name in enumerate(cols,3):
            budget=[v[j] for v in values]
            cell[name]=dict(raw=scores24(budget,rows,zero),credited=scores24(budget,rows,C))
        bounds[key]=cell
    for i,k in enumerate(KAPPAS):
        means=[v['C_rat'][0]*k.numerator//(k.denominator*rat['scale']) for v in rat['rows']]
        keep=[c<=obs for c,obs in zip(means,C)]
        entry={'safe':sum(keep),'hybrid':{}}
        for d in ('1/4','3/10'):
            for j,name in ((4,'physical'),(7,'ceil')):
                budget=[r['by_delta'][d][j] for r in hybrid['rows']]
                stat=scores24(budget,rows,means)
                stat['safe_positive']=sum(ok and row['T']+c>u for row,c,u,ok in zip(rows,means,budget,keep))
                entry['hybrid'][d+'_'+name]=stat
        assert entry['safe']==rat['summary']['safe_counts'][str(k)]
        mult[str(k)]=entry
    return dict(bounds=bounds,multipliers=mult)

def pinned24():
    files=('Topologies/Domains/PvenDomains.lean','LimitsAndBounds/LPFownershipRules.lean',
           'LegendreClosure/LegendreSingleSquareShellCapstone.lean','LegendreClosure/LegendreWaveSumAndPvenFreeWindow.lean',
           'Goldbach/Research/PairedContinuation/LegendreHeadAlignedPulseAndPhaseFreeWideBridge.lean',
           'RiemannHypothesis/Research/CyclotomicDisjointPvenPairingAndHorizonBridge.lean')
    hashes=('7d882195ce5149306684f750aa79c2404799015e65dbebca05a9300ce997d941','647ca2aa7896477ea2f86e6d1c37e27b3f9e02d7d49adf21116db45217c50caf',
            '28a321edff2092568b0d4ab9cd83b94eaee5aa86061949dde499d9905eaef81c','d755afe67dc9cc49b3724bec8586f28045e55800e91c52cf2bc944e2591273dc',
            'e2536f47d2095fc0a52b2a49f403e4c2dc9a57ff3955343754b756cb4d7c9646','bec27240cbe7ca272198507d3e4b71243359ee136fd26d88e82e6f06cf15881d')
    result={}
    for fn,sha in zip(files,hashes):
        assert r21.sha21((ROOT/fn).read_bytes())==sha
        result[fn]=sha
    return result


def archives24():
    pins={'Run16B':'6e456d5222dc70a2b6c80e46ddd2434565b2099c16cb84c13080b82ceb1f8add',
          'Run21':'654f4643cf4679d1fc2ba8d7929e09b3031b8879c2a491683b89660fe9e1442e',
          'Run22':'d1f1116f9922e1f38ccc8e6c7ca9a6315517114c55044d8f621753a89b6c2598',
          'Run23':'dafb2a62e4e2c58555bbb991df6b5f48207508c0159e094a2b13dfb473ecae21'}
    hashes={};cache={}
    for name,digest in pins.items():
        path,=(ROOT/'research').glob(name+'_*/receipt*.json')
        blob=path.read_bytes();assert r21.sha21(blob)==digest
        doc=json.loads(blob);result=doc['results']
        assert r21.sha21(r21.json21(result))==doc['results_sha256']
        hashes[str(path.relative_to(ROOT))]=[digest,doc['results_sha256']]
        if name in ('Run23','Run16B'):cache[name]=result
        if name=='Run22':cache[name]=result['B_post']
    return hashes,cache


def species_batch24(rows,sources):
    ps=np.array(sources,dtype=np.int64)
    rank=ps.searchsorted(np.arange(rows[-1]['N']+1),'right')
    return ps,[species24(r,ps,rank) for r in rows]


def dual_control24(row,sp,ps):
    chk=physical_control24(row['N'],ps)
    assert chk['T']==row['T'] and all(chk[k]==sp[k] for k in ('N','P','N3','S2','rail'))
    assert chk['lpf']==unpack24(sp['lpf']).tolist()
    return chk


def phase_stats24():
    Q=1<<48
    alphabet=r21._l21_sources(19);phi=math.prod(p-1 for p in alphabet);period=math.prod(alphabet)
    # The cyclic maximum is at least its mean w times phi/period.
    lo,hi=2,2
    while log24(hi,Q)[0]*phi<=2*period*Q:hi*=2
    while hi-lo>1:
        mid=(hi+lo)//2
        if log24(mid,Q)[0]*phi>2*period*Q:hi=mid
        else:lo=mid
    assert log24(lo,Q)[1]*phi<2*period*Q<log24(hi,Q)[0]*phi
    return dict(first_guaranteed_from_mean=hi,density=str(Fraction(phi,period)),scale=Q,
                log_before=log24(lo,Q),log_after=log24(hi,Q))


def run24():
    lean=pinned24()
    rows,sources=source_counts24();ps,species=species_batch24(rows,sources)
    auxblock=((14400,14400),);ar,ap=source_counts24(auxblock);aps,asp=species_batch24(ar,ap)
    assert len(rows)==388 and len(sources)==len(set(sources))
    h=hybrids24(rows,ps,species);rat=rational24(rows,sources,species);sc=scorecards24(rows,h,species,rat)
    stored=[dict(N=r['N'],z=r['z'],T=r['T'],D=r['D'],q_slice=r['q_slice'],block=r['block'],
                 head=r['head'],source_hits=r21.pack21(r['obs'],'<i2')) for r in rows]
    pre=dict(sources=r21.pack21(ps,'<i4'),blocks=GRID,counts=stored,species=species,
             auxiliary=dict(T=ar[0]['T'],D=ar[0]['D'],species=asp[0]),hybrids=h,rational=rat,scorecards=sc,
             small_heads=bounded_head24(),model_crossover=crossover24(),wheel_density_crossover=phase_stats24())
    seal=r21.sha21(r21.json21(pre));print('Section A prospective SHA-256',seal,flush=True)
    # The first physical target read and first historical receipt read both follow this line.
    inputs,cache=archives24();inputs.update(lean);old=cache['Run23']
    post=r22.post_shells([dict(N=r['N'],z=r['z'],T=r['T'],block_start=r['block'],q_slice=r['q_slice'],
                               counts={'50':r['obs']},D={'50':r['D']},head_owner_counts=r['head']) for r in rows],sources)
    assert post==old['B_post']==cache['Run22']
    owner_replay=audit_lpf24(rows,ps,species)
    controls=[dual_control24(ar[0],asp[0],aps)]
    j=next(i for i,r in enumerate(rows) if r['N']==161604)
    controls.append(dual_control24(rows[j],species[j],ps))
    aux_lpf=audit_lpf24(ar,aps,asp,auxblock)
    hist=old['B_pre']['credit']
    prior_models=old['B_pre']['models']
    assert rat['scale']==prior_models['scale']
    assert all(x['N']==y['N'] and all(a[:3]==b[:3] for a,b in zip(x['bands'],y['bands'],strict=True))
               for x,y in zip(rat['rows'],prior_models['rows'],strict=True))
    for r,s,v,a,hc in zip(rows,species,post,h['rows'],hist['rows'],strict=True):
        assert s['P']==v['prime']==r['T']-s['S2']-s['N3']==r['T']-r['D']+s['C']
        assert s['N3']==v['N3'] and s['C']==v['O2']-v['O3'] and s['S2']==v['N2']
        rr=np.asarray(s['rail']);tr=np.column_stack((rr[:,1],rr[:,2]+rr[:,3],rr[:,4]))
        assert tr.tolist()==hc['classes_by_lpf_rail'] and rr.sum(axis=1).tolist()==v['rail_lpf']
        for d,cost in hc['by_delta'].items():assert a['by_delta'][d][6]==cost[0]
    B=macro24(old);octics=octics24(cache['Run16B'])
    assert octics['cumulative_jensen_count']==old['A_septics']['cumulative_jensen_count']+240 and all(octics['checks'].values())
    checks={'EXACT-PRIME-SPECIES-AND-CREDIT':True,'LPF-COFACTOR-RANK-REPLAY':owner_replay['checked_owners']>0}
    for d,vals in sc['bounds'].items():
        for name in ('W19','unconditional','ceil19'):
            for kind,v in vals[name].items():
                checks[(name+'-'+kind+'-'+d.replace('/','OF')+'-ALL').upper()]=v['clear']==len(rows)
    for k,rec in sc['multipliers'].items():
        pref='KAPPA-'+k.replace('/','OF')+'-'
        checks[pref+'SAFE-ALL']=rec['safe']==len(rows)
        for d in ('1/4','3/10'):
            checks[pref+'SAFE-AND-CLEAR-'+d.replace('/','OF')]=rec['hybrid'][d+'_physical']['safe_positive']==len(rows)
    checks.update(rat['gates']);checks.update(B['gates']);checks.update(octics['gates'])
    gates={('R24-POS-' if val else 'R24-GUARD-')+key.upper().replace('_','-'):bool(val) for key,val in checks.items()}
    assert r21.sha21(r21.json21(pre))==seal and lean==pinned24()
    result=json.loads(r21.json21(dict(inputs=inputs,A_pre=pre,prospective_seal=seal,A_post=post,LPF_replay=owner_replay,physical_controls=controls,
                auxiliary_LPF=aux_lpf,B1_macro=B,B2_octics=octics,gates=gates,tier='C')))
    assert seal==r21.sha21(r21.json21(result['A_pre']))
    ops=dict(prospective_shells=len(rows),source_rows=sum(r['q_slice'][1]-r['q_slice'][0] for r in rows),
             earlier_triprime_owner_checks=owner_replay['checked_owners'],square_cutoff_physical_checks=sum(r['T'] for r in rows),
             macro_wave_cells=len(B['rows']),original_box_midpoints=octics['independent_midpoints'])
    digest=r21.sha21(r21.json21(result))
    blob=r21.json21(dict(tier='C',results=result,results_sha256=digest,all_checks_ok=True,native_operator_receipts=ops))+b'\n'
    (HERE/'receipt_r24_legendre_overlap_scaling_macro_wave.json').write_bytes(blob)
    write_findings24(result,digest,r21.sha21(blob))
    print('Canonical and complete SHA-256',digest,r21.sha21(blob),len(blob),flush=True)

def write_findings24(r,digest,full):
    pre=r['A_pre'];rat=pre['rational'];card=pre['scorecards'];b=card['bounds'];h=pre['hybrids'];sp=pre['species']
    largest=rat['summary']['largest_safe'];safe=card['multipliers'][largest]
    def nd(v):return f"{float(Fraction(v)):.6f}"
    def score(v):return f"{v['clear']} | {nd(v['max_ratio'])} at {v['worst_N']} | {v['min_margin']} at {v['min_N']}"
    macro=r['B1_macro'];octics=r['B2_octics']
    peak=max(macro['rows'],key=lambda row:Fraction(row['peak'][2]))
    lower=b['1/4'];regular=b['3/10'];summary=rat['summary'];last=summary['blocks'][-1]
    lines=['# Run 24 · Legendre overlap scaling and character-wave increments','',
           f"At δ = 0.25, exact overlap credit certifies {lower['W17']['credited']['clear']} of 388 physical shells with 17# and {lower['W19']['credited']['clear']} with 19#. The worst physical deficit improves from {lower['W17']['credited']['min_margin']} to {lower['W19']['credited']['min_margin']}. Charging the historical rounded-up widths gives {lower['ceil17']['credited']['clear']} and {lower['ceil19']['credited']['clear']} clears. At δ = 0.30 the physical 19# bound clears {regular['W19']['credited']['clear']} shells. Its minimum credited surplus is {regular['W19']['credited']['min_margin']}.",
           '',f"The largest safe multiplier tested was {largest}. At this multiplier, the rounded rational credit gives a positive physical lower bound on {safe['hybrid']['1/4_physical']['safe_positive']} shells at δ = 0.25 and {safe['hybrid']['3/10_physical']['safe_positive']} at δ = 0.30. Safety here was checked against exact overlap on the listed shells.",
           '',f"All 84 primary character charts have a macro-envelope below one. The maximum is √({peak['peak'][2]}) at m = {peak['m']}, A = {peak['A']}, {peak['channel']}. Lag one is negative on {macro['lag1_negative_count']}/84 charts. All 240 degree-eight brackets certify negative simple roots for their original coefficient intervals, bringing the finite total to {octics['cumulative_jensen_count']:,}.",
           '','## A1. Shell identity and physical capacity','',
           'The open shell is (N²,(N+1)²), the integer upper endpoint U is (N+1)²−1, and z is ⌊√N⌋. Write T for the count clearing the head through z. Every surviving composite has a unique least prime q with z<q≤N. The first allowed prime p satisfies (z+1)²≥N+1, so U<p⁴ and its q-cofactor has at most two prime factors. The cube threshold indexes possible triprime owners after the square-cutoff classification. A semiprime contributes one q-hit because its larger factor exceeds N. Every factor of a triple is at most N, since the other two multiply to at least N+1. A cube contributes one distinct hit, a repeated pair contributes two and a squarefree triple contributes three.',
           '', 'Consequently P = T − S₂ − N₃ = T − D + C, with C equal to the repeated two-distinct count plus twice the squarefree triple count. Each cofactor interval is (⌊N²/q⌋,⌊U/q⌋]. The source quotient reconstruction gives T, D and every credit before opening any physical destination. B_{p−1}(I)−Δπ(I) counts triples owned by p. B_{p−1}(I)−B_p(I) counts the cases with p repeated. B_p(I)−Δπ(I) includes p·r² when r>p. The all-integer identity uses the actual head on small shells, including the even prime at N=1.',
           '',f"The independent grouped physical replay agrees on all 388 shells and {r['LPF_replay']['checked_owners']:,} eligible LPF rows. For each replay the 15-M5 witness stores (address, factorial rung, wave index, slot, LPF, cofactor). The rail below classifies the least prime source. W+ combines R1/R5 and W− combines R7/R11. The receipt retains all four rails and each of the five factor shapes on every shell.",
           '','| Block | Chirality | S₂ | N₃ | C |','|---|---|---:|---:|---:|']
    for a,t in GRID:
        tally=np.array([s['rail'] for s in sp if a<=s['N']<=t]).sum(axis=0)
        for label,subset in [('W+',tally[:2]),('W−',tally[2:])]:
            se,cu,br,tr,di=map(int,subset.sum(axis=0));lines.append(f'| {a}–{t} | {label} | {se} | {cu+br+tr+di} | {br+tr+2*di} |')
    lines+=['','The physical width w is the difference of the two quotient floors. The archived convention uses ⌈2N/q⌉. W17 and W19 denote the maximum over the entire corresponding coprime cycle. Unconditional takes the smaller of W19 and the large-sieve width cap on eligible heads. Wide sources use these caps and the narrow sources use their exact prospective counts. Each worst ratio is (debit minus applied credit)/T. A strictly positive margin certifies at least one prime.',
            '', '| δ | Window and cap | Raw clears | Worst raw ratio, N | Min raw margin, N | Credited clears | Worst credited ratio, N | Min credited margin, N |',
            '|---|---|---:|---|---|---:|---|---|']
    for d in DELTAS:
        for k,entry in b[str(d)].items():
            lines.append(f"| {d} | {k} | "+score(entry['raw'])+' | '+score(entry['credited'])+' |')
    lines+=['','### Rounded rational overlap credit','',
            '| κ | Lower credit ≤ C | Physical .25 clears with safety | Physical .30 | Rounded-up .25 | Rounded-up .30 |',
            '|---|---:|---:|---:|---:|---:|']
    for k,v in card['multipliers'].items():
        cells=[v['hybrid'][d+'_'+u]['safe_positive'] for u in ('physical','ceil') for d in ('1/4','3/10')]
        lines.append('| '+' | '.join(map(str,[k,v['safe']]+cells))+' |')
    wid=h['widths'];wins=[w for w,_,c,m in wid if m is not None and m<c]
    cross=pre['model_crossover'];S=cross['scale'];intrinsic=pre['wheel_density_crossover']
    lines+=['','### Which width bound is unconditional?','',
            f"The tested source widths span {wid[0][0]}–{wid[-1][0]}. MV strictly improves on the 19# width cap at {len(wins)} observed widths. The exact 17# and 19# period/unit counts are {h['period_phi']['17']} and {h['period_phi']['19']}. Their density ratio is 18/19. Exact window maxima can coincide even when the densities differ.",
            '',f"Averaging over all starting phases gives cyclicMax(w) ≥ w φ(19#)/19#. Directed log bounds imply that at every width w ≥ {intrinsic['first_guaranteed_from_mean']:,}, the real MV cap 2w/ln(w) is strictly smaller than the cyclic maximum. This is a sufficient width threshold. The receipt also records every observed width.",
            '', 'For w≥15,000 set y=√(2w/3). Once the head excludes one residue at every prime through y, Montgomery–Vaughan Corollary 1 bounds the rough set by w divided by the sum of μ²(d)/[φ(d)(1+d/y)] over d≤y. Lemma 9 and inequality (3.5) give the required 2w/ln(w) bound. For 2≤w<15,000, exact cyclic maxima and subadditivity verify the bound using only primes ≤min(13,⌊√w⌋). The implemented log lower endpoint rounds the cap outward. [Montgomery and Vaughan, *The large sieve*, Corollary 1 and Lemma 9](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)',
            '', 'For a general shell use the primes through min(19,z) in the wheel and apply MV when the necessary head primes are present. If the head is too short, the wheel alone gives a valid upper bound. At N=2, q=2, z=1, the cofactor clip (2,4] has two head survivors and the full 19# width-two cap is one. Below N=361 the producer checked every active cofactor interval with the guarded rule. From N≥361 onward z≥19 and w≤⌈2N/(z+1)⌉≤2(z+1)≤z², so both terms apply.',
            '', '### Model crossover and the local estimate it needs','',
            'With counts measured in N/ln N, the proposed continuum head is T₀=4 exp(−γ), the model credit is C₀=2(T₀−1−ln 3), and the wide cap is 4 ln((1−δ)/δ). In the narrow band put u=4−2a and use uω(u)=1+ln(u−1). The model narrow debit is 4∫ from 1−δ to 1 of [1+ln(3−2a)]/[a(4−2a)] da. The integrand decreases, so endpoint sums enclose the integral. The wide-debit decrease dominates the added narrow mass for 0<δ≤1/2, giving a single model crossing in (0.416,0.417). The finite-u Buchstab head uses ω(4) in place of exp(−γ). A global rough-number density does not supply its local error on each square shell. [Fan, *Numerically explicit estimates for the distribution of rough numbers*](https://arxiv.org/abs/2306.03347)',
            '', '| δ | Model credited headroom, percent of T₀ (outward) |','|---|---|']
    for d,x in cross['ticks'].items():
        lo=math.floor(Fraction(100000*x[0],S))/1000;hi=math.ceil(Fraction(100000*x[1],S))/1000
        lines.append(f'| {d} | [{lo:.3f}, {hi:.3f}] |')
    lines+=['','### Independent physical controls','','| N | Head T | Primes | Semiprimes | Triprimes | LPF rows |','|---:|---:|---:|---:|---:|---:|']
    for v in r['physical_controls']:
        lines.append('| '+' | '.join(map(str,[v[q] for q in ('N','T','P','S2','N3')]+[len(v['lpf'])]))+' |')
    high_errors=last['models']
    errors=', '.join(name+' '+r22._buch_fmt(high_errors[name]['mean_abs_sqrtT'],rat['normalized_scale'],4) for name in ('M','R1_Lrat','DiscSemi_Lrat','B'))
    egap=last['calibration_effect']['fraction_explained_sqrtT']
    lines+=['','## What changed in the rational model','',
            f"The highest block has mean absolute error in units of √T of {errors}. The finite Euler recalibration accounts for a fraction {r22._buch_fmt(egap,rat['normalized_scale'],4)} of the DiscSemi-to-B mean absolute center gap there. The two rational centers both improve on M across the three upper blocks.",
            '','## Next proof target','',
            'Bound the combined local discrepancy at a prescribed shell. With Uwide the proven source cap and Dnarrow the exact narrow incidence, the sufficient inequality is Uwide + Dnarrow − C < T. At δ=0.45 the proposed continuum model provides about 18% of the head for the combined adverse deviation. A useful next lemma bounds Dnarrow−C jointly with the local head count using the same physical phases and repeated-owner terms. The favorable finite κ and the average-density model alone supply no such uniform inequality.',
            '',rational_tables24(rat),'']+macro_tables24(macro)+['']+octic_tables24(octics)
    lines+=['','## Scientific gate register','','The receipt integrity flag records completion of the assertions and independent controls. Each gate below reports whether its scientific criterion was met on the specified grid.',
            '','| Gate | Met |','|---|---|']
    lines.extend('| '+k+' | '+str(v)+' |' for k,v in r['gates'].items())
    lines+=['',f"Prospective SHA-256 `{r['prospective_seal']}`. Canonical results SHA-256 `{digest}`. Full receipt SHA-256 `{full}`.",
            '', 'The [manifest](MANIFEST_R24.md) gives reproduction commands and timings.','']
    (HERE/'findings_r24_legendre_overlap_scaling_macro_wave.md').write_text('\n'.join(lines))


if __name__=='__main__':
    run24()
