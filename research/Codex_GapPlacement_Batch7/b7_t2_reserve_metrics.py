"""Integer reserves and periodic comparison on a fixed donor arm."""
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt

import numpy as np

from b7_exact_log import LN2, Q, ceiling

EXT=(11,13,17,19,23,29)
K=1<<36


def f(a,b):
    return str(Fraction(a,b)) if b else None


def metrics(vals,F,deltas,center):
    vals=list(map(int,vals))
    early=list(map(int,F))
    late=[p-x for p,x in zip(early,vals)]
    J=len(vals)
    A,B=sum(vals),sum(x*x for x in vals)
    V=J*B-A*A
    ec=sum((x-center)**2 for x in vals)
    ef=sum((x-center)**2 for x in early)
    b2=sum(x*x for x in late)
    pf=sum(x*y for x,y in zip(early,late))
    assert ec==ef+b2-2*pf+2*center*sum(late)
    assert tuple(np.diff(vals))==tuple(map(int,deltas))
    energy=sum(int(dx)**2 for dx in deltas)
    nf=J*(J-1)*(2*J-1)*energy
    maxdev=max(6*(J*x-A)**2 for x in vals)
    assert maxdev<=nf
    raw=(J-1)*B
    centered=(J-1)*V
    assert (raw<A*A)==(centered<A*A)
    floor_rho=ceiling(A-isqrt(centered),J)
    floor_e=center-isqrt(ec)
    floor_newton=ceiling(A-isqrt(nf//6),J)
    assert max(floor_rho,floor_e,floor_newton)<=min(vals)
    k=ceiling(A,J)
    k_act=max(vals)
    assert k<=k_act
    floor_candidates={}
    if J>1:
        for key,x in (('observed_max',k_act),('ceiling_mean',k)):
            q,r=divmod(A-x,J-1)
            bound=x*x+(J-1)*q*q+r*(2*q+1)
            floor_candidates[key]={'k':x,'q':q,'r':r,'B_min':bound,'deficit':B-bound}
            assert bound<=B
    return {'J':J,'min':min(vals),'max':max(vals),'A':A,'B':B,'V':V,'center':center,
            'raw_escape':f(raw,A*A),'centered_escape':f(centered,A*A),'moment_floor':floor_rho,
            'integer_balanced':floor_candidates,'mu_over_sigma_squared':f(A*A,V),
            'mu_over_sigma_squared_infinite':A>0 and V==0,
            'center_energy':ec,'center_energy_ratio':f(ec,center*center),
            'center_floor':floor_e,'early_center_energy':ef,
            'late_split':{'sum_late_sq':b2,'sum_F_late':pf,'sum_late':sum(late),
                          'signed_late_energy':b2-2*pf+2*center*sum(late)},
            'step_energy':energy,'newton_tightness':f(maxdev,nf),'newton_escape':f(nf,6*A*A),
            'newton_floor':floor_newton,'newton_proves_positive':nf<6*A*A}


def centers(F):
    A,J=sum(map(int,F)),len(F)
    low=A*Q//(J*(Q+LN2[1]))
    high=A*Q//(J*(Q+LN2[0]))
    assert low==high
    return low,A//J-low


@lru_cache(maxsize=None)
def products(z,lock,p):
    from b7_goldbach import conductors
    ps=[int(q) for q in conductors(z,'native') if lock%int(q) and q!=p]
    L=H=K
    l=h=K
    for q in ps:
        assert q>=3
        L,H=L*(q-1)//q,ceiling(H*(q-1),q)
        l,h=l*(q-2)//q,ceiling(h*(q-2),q)
    return ps,(L,H),(l,h)


def difference_weights(span,ps,D,D2):
    lo=np.full(span+1,D2[0],dtype=np.int64)
    hi=np.full(span+1,D2[1],dtype=np.int64)
    for q in ps:
        lo[q::q]=lo[q::q]*(q-1)//(q-2)
        hi[q::q]=(hi[q::q]*(q-1)+q-3)//(q-2)
    lo[0],hi[0]=D
    return lo,hi


class PeriodicBank:
    """Physical donor histograms reused by every clipped phase cell."""
    def __init__(self,active):
        self.active=active
        self.span=int(active[-1]-active[0])
        self.cache={}
        self.hist={}

    def conditioned(self,z,h,e,p,exact_pair):
        locked=tuple(q for q in (2,3,5,7,11) if h%q==0 and q<=z)
        modulus=1
        for q in locked:
            modulus*=q
        key=(z,modulus,e%modulus,p,exact_pair)
        if key not in self.cache:
            if exact_pair is True:
                donors=self.active
                for q in locked:
                    donors=donors[(e-donors)%q!=0]
                result=pair_potentials(donors,z,modulus,p,self.span,True)
            elif exact_pair=='collision':
                donors=self.active
                for q in locked:
                    donors=donors[(e-donors)%q!=0]
                result=collision_potentials(donors,z,modulus,p,self.span)
            else:
                ph=(modulus,p)
                if ph not in self.hist:
                    self.hist[ph]=np.bincount(self.active%(modulus*p),minlength=modulus*p)
                residues=np.arange(modulus)
                valid=np.ones(modulus,dtype=bool)
                for q in locked:
                    valid&=(residues-e)%q!=0
                # Entries indexed by modulus*j+r in the CRT table
                # have coordinates (r, (modulus*j+r) % p).
                rr=np.flatnonzero(valid)
                target=np.arange(p)[:,None]
                coord=rr+modulus*(((target-rr)*pow(modulus,-1,p))%p)
                hh=self.hist[ph][coord].sum(axis=1)
                result=pair_potentials(None,z,modulus,p,self.span,False,hh)
            self.cache[key]=result
        return self.cache[key]


def pair_potentials(active,z,lock,p,physical_span,exact_pair,hist=None):
    ps,D,D2=products(z,lock,p)
    if exact_pair:
        residues=active%p
        hist=np.bincount(residues,minlength=p)
    n=int(sum(hist))
    counts=[n-int(a) for a in hist]
    A=[(num*D[0],num*D[1]) for num in counts]
    if exact_pair:
        assert n*n*K<2**63
        table=difference_weights(physical_span,ps,D,D2)
        totals=[]
        groups=[active[residues==u] for u in range(p)]
        for weights in table:
            rows=[0]*p
            inner=[0]*p
            for i,x in enumerate(active):
                u=residues[i]
                rows[u]+=int(weights[np.abs(active-x)].sum())
                inner[u]+=int(weights[np.abs(groups[u]-x)].sum())
            sums=sum(rows)
            totals.append([sums-2*a+b for a,b in zip(rows,inner)])
        B=list(zip(*totals))
    else:
        # For d != 0, the largest admissible collision multiplier is bounded
        # by packing the smallest remaining conductors into the difference.
        used=1
        upper=D2[1]
        for q in ps:
            if used*q>physical_span:
                break
            upper=ceiling(upper*(q-1),q-2)
            used*=q
        upper=min(upper,D[1])
        B=[(D[0]*m+D2[0]*m*(m-1),D[1]*m+upper*m*(m-1)) for m in counts]
    return counts,A,B



def collision_potentials(active,z,lock,p,span):
    # For distinct pairs write G(d)=D2*prod(1+a_q), a_q=1/(q-2)
    # on conductors dividing d. Exact histograms give the smaller-q linear
    # terms. The remaining linear terms have a physical residue-cap bound.
    ps,D,D2=products(z,lock,p)
    hp=active%p
    n=len(active)-np.bincount(hp,minlength=p)
    A=[(int(m)*D[0],int(m)*D[1]) for m in n]
    low=[0]*p
    high=[0]*p
    step=1;multip=K
    for q in ps:
        if step*q<=span:
            step*=q
            multip=ceiling(multip*(q-1),q-2)
        if q<=397:
            h=np.bincount(hp*q+active%q,minlength=p*q).reshape(p,q).astype(np.int64)
            v=h.sum(axis=0)-h
            pairs=(v*v).sum(axis=1)-n
            for j,x in enumerate(map(int,pairs)):
                low[j]+=K*x//(q-2)
                high[j]+=ceiling(K*x,q-2)
        elif q<=span//2:
            # The bank uses odd donors, so one q-class has spacing 2q.
            max_other=span//(2*q)
            for j,m in enumerate(map(int,n)):
                high[j]+=ceiling(K*m*min(m-1,max_other),q-2)
    B=[]
    for j,m in enumerate(map(int,n)):
        k=m*(m-1)
        # Expanding the product shows sum of terms of degree >=2 <=
        # (prod(1+a_q)-1) * sum(a_q) / 2.
        amp=ceiling(high[j]*(K+multip),2*K)
        lo=m*D[0]+D2[0]*k+D2[0]*low[j]//K
        hi=m*D[1]+D2[1]*k+ceiling(D2[1]*amp,K)
        B.append((lo,hi))
    return list(map(int,n)),A,B

def enclosed_ratio(a,b):
    if b[0]<=0:
        return None
    vv=[Fraction(x,y) for x in a for y in b]
    return [str(min(vv)),str(max(vv))]


def cyclic(weights,es,p,period=1):
    """Enclose complete-cycle expectation plus the clipped cyclic arc."""
    main=[0,0]
    arc=[0,0]
    cap=0
    wlo=sum(a for a,b in weights)
    whi=sum(b for a,b in weights)
    for j in range(period):
        sub=es[j::period]
        J=len(sub)
        s=J%p
        if J>1:
            h=sub[1]-sub[0]
            assert h%p and all(b-a==h for a,b in zip(sub,sub[1:]))
        extra={e%p for e in sub[:s]}
        assert len(extra)==s
        main[0]+=J*wlo
        main[1]+=J*whi
        for u,(a,b) in enumerate(weights):
            d=p*(u in extra)-s
            arc[0]+=d*(a if d>=0 else b)
            arc[1]+=d*(b if d>=0 else a)
        cap+=s*(p-s)*(max(b for a,b in weights)-min(a for a,b in weights))
    arc=[max(arc[0],-cap),min(arc[1],cap)]
    assert arc[0]<=arc[1]
    return main,arc,cap


def periodic(active,z,h,es,F,counts_dict,full_pairs,refine=False):
    result={}
    for p in EXT:
        if p>z or gcd(p,h)!=1:
            continue
        refined=refine and p==next(q for q in EXT if q<=z and gcd(q,h)==1)
        method=True if full_pairs else 'collision' if refined else False
        n,A,B=active.conditioned(z,h,es[0],p,method)
        result[p]={}
        work=dict(counts_dict)
        if refined or (full_pairs and p==next(q for q in EXT if q<=z and gcd(q,h)==1)):
            center_lo=(2*sum(a for a,b in A)+p*K)//(2*p*K)
            center_hi=(2*sum(b for a,b in A)+p*K)//(2*p*K)
            assert center_lo==center_hi
            work['v19_early']={'center':center_lo,'early_center_energy':sum((int(x)-center_lo)**2 for x in F)}
        for name,data in work.items():
            c=data['center']
            r=data['early_center_energy']
            # E[(F-c)^2] from CRT ordered pair coincidences and first moment.
            energy=[(max(0,bb[0]-2*c*aa[1]+K*c*c,(aa[0]-K*c)**2//K if aa[0]>=K*c
                         else (K*c-aa[1])**2//K if aa[1]<=K*c else 0),
                      bb[1]-2*c*aa[0]+K*c*c) for aa,bb in zip(A,B)]
            main,eps,cap=cyclic(energy,es,p)
            freq=np.bincount(np.asarray(es)%p,minlength=p).tolist()
            clipped=[p*sum(k*b[j] for b,k in zip(energy,freq)) for j in (0,1)]
            den=p*K
            tail=[r*den-clipped[1],r*den-clipped[0]]
            abs_tail=[max(0,tail[0],-tail[1]),max(abs(x) for x in tail)]
            # An exact single-conductor conditional-mean energy projection
            # uses rational reference means averaged over the other clocks.
            # On the full-bank census preserve the exact mean expression by
            # its integer coefficients, with no huge numerator replication.
            q0=sum(n);q1=sum(x*x for x in n)
            e0=sum(v*x for x,v in zip(n,freq)); e1=sum(v*x*x for x,v in zip(n,freq))
            poly_main=[len(es)*p*c*c,-2*c*len(es)*q0,len(es)*q1]
            poly_arc=[0,-2*c*(p*e0-len(es)*q0),p*e1-len(es)*q1]
            data0={'p':p,'K':K,'den':den,'center':c,'early_center_energy':r,'main':main,'arc':eps,'cap':cap,
                   'conditioned':clipped,'remaining_tail':tail,'tail_over_main':enclosed_ratio(tail,main),
                   'abs_tail_over_main':enclosed_ratio(abs_tail,main),
                   'conditional_mean_energy_poly_main':poly_main,
                   'conditional_mean_energy_poly_arc':poly_arc,
                   'conditional_mean_energy_poly_den':p,
                   'phase_count_minmax':[min(n),max(n)],
                   'pair_reference':('difference_table' if full_pairs else 'collision_interval' if refined else 'difference_interval')}
            result[p][name]=data0
    return result


def compare(wide,narrow):
    ans={}
    for arm in ('W','U'):
        entry={}
        for k in ('mu_over_sigma_squared','center_energy_ratio','newton_escape'):
            a=wide[arm][k]; b=narrow[arm][k]
            entry[k+'_wide_over_narrow']=str(Fraction(a)/Fraction(b)) if a is not None and b is not None and Fraction(b) else None
        pp={}
        for p in wide['periodic'].keys() & narrow['periodic'].keys():
            a=wide['periodic'][p][arm]['abs_tail_over_main']
            b=narrow['periodic'][p][arm]['abs_tail_over_main']
            pp[p]=enclosed_ratio([Fraction(x) for x in a],[Fraction(x) for x in b]) if a and b else None
        entry['abs_tail_wide_over_narrow']=pp
        ans[arm]=entry
    return ans
