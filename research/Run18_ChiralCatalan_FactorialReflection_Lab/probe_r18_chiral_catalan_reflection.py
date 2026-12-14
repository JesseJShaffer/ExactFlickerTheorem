"""Run 18. Physical factorial addresses, centered K-orial weights and exact tail certificates.

Run with Python -B from the venv. Each run reads the sealed Run 17B receipt and
the named Lean/SGCounter sources. Only the adjacent numerical receipt is written.
"""
import hashlib
import json
import math
from decimal import Decimal, localcontext
from pathlib import Path

import numpy as np

from fractions import Fraction
from math import comb


def r18_iprod(x, n):
    """Binary composition by ordinary products, including Fraction bases."""
    acc = 1
    while n:
        if n & 1:
            acc *= x
        n //= 2
        if n:
            x *= x
    return acc


def run_b2(tracks):
    rows, minima = [], []
    anchors = (4, 12, 24, 120, 720, 900)
    for name, k, V, T in tracks:
        assert V*V >= 4*k and k >= 4
        # h=0 is a separately labeled extension; h=1..3 is the requested grid.
        for h in range(4):
            degree = 2*h+2
            c = comb(k,h)
            hist = Fraction(c,(degree-1)*r18_iprod(V,degree-1))
            hist4 = r18_iprod(hist,4)*k*k*k
            for A in anchors:
                t, rcut = divmod(V,A)
                left = t*A
                stop = left+A
                singles, pairs = [], []
                for r in range(1,A//2,2):
                    a,b = left+r,stop-r
                    assert (a % 4 + b % 4) % 4 == 0 and a % 4 != b % 4
                    if a>V:
                        pairs.append((a,b))
                    elif b>V:
                        singles.append(b)
                assert len(singles)+2*len(pairs) == (stop//2-(V+1)//2)
                # Nested intervals. Every paired kernel difference is bounded by the
                # first pair's variation; every singleton by its smallest address.
                sb = Fraction(len(singles),r18_iprod(min(singles),degree)) if singles else Fraction(0)
                pb = (len(pairs)*(Fraction(1,r18_iprod(pairs[0][0],degree))-
                                   Fraction(1,r18_iprod(pairs[0][1],degree)))) if pairs else Fraction(0)
                # Each complete wave consists of A/4 odd reflected pairs. Their
                # intervals have multiplicity <=A/4 and lie in [stop+1,infinity).
                wb = Fraction(A//4,r18_iprod(stop+1,degree))
                tail = c*(sb+pb+wb)
                tail4 = r18_iprod(tail,4)*k*k*k
                rows.append(dict(track=name,k=k,V=V,A=A,h=h,cut_slot=rcut,
                                 partial_pair_count=len(pairs),partial_singletons=len(singles),
                                 standard=str(hist),reflected=str(tail),
                                 boundary_singleton_bound=str(c*sb),boundary_pair_bound=str(c*pb),
                                 infinite_complete_wave_bound=str(c*wb),
                                 standard_ratio_fourth=str(hist4),reflected_ratio_fourth=str(tail4),
                                 standard_clear=hist4<1,reflected_clear=tail4<1))
        cells = [row for row in rows if row['track']==name]
        req = [row for row in cells if row['h']>=1]
        mins = lambda data,key:min((r['h'] for r in data if r[key]), default=None)
        minima.append(dict(track=name,standard_min_requested=mins(req,'standard_clear'),
                           reflected_min_requested=mins(req,'reflected_clear'),
                           reflected_min_with_h0=mins(cells,'reflected_clear'),
                           by_anchor={str(A):mins([r for r in req if r['A']==A],'reflected_clear') for A in anchors}))
    return {'rows':rows,'minima':minima,
            'gates':{'B2_all_tracks_full_moment':all(x['standard_min_requested'] is not None
                and x['reflected_min_requested'] is not None
                and x['standard_min_requested']>x['reflected_min_requested'] for x in minima)}}


def run_recurrence():
    def chi4(x):
        return (0,1,0,-1)[x%4]
    def T(n):
        return sum(range(1,n+1))
    def base(d):
        # sHat(a,b) is twice the consecutive sum S(a,b).
        a,b=T(d-1),T(d)-1
        folded=sum(range(a,b+1))
        twice=folded+folded
        physical=twice+d
        assert twice==(d-1)*d*(d+1)
        return Fraction(twice,physical)
    old=[(1,1)]
    rows=[]
    for p in (2,3,5,7,11,13):
        new=old+[(p*d,-chi4(p)*a) for d,a in old]
        charges={}
        for d,a in new:
            # Recompute the coefficient from every active source, independently of adjoining.
            A,j=1,1
            while (j+1)*A<=d:
                j+=1
                A*=j
            t,r=divmod(d,A)
            sign=1
            for q in (2,3,5,7,11,13):
                if q>p: break
                z,rem=divmod(A,q); carry,phase=divmod(t*rem+r,q); u=t*z+carry
                assert A*t+r==q*u+phase
                strike=d//q-(d-1)//q
                assert int(phase==0)==strike
                if strike: sign*=-chi4(q)
            assert sign==a
            charges[d]=a
        shape={d:base(d) for d in charges}
        W=old[-1][0]
        if p>=3:
            ks=(0,1,2,3,4,6,8)
            prev=[sum((Fraction(a,d*d)*r18_iprod(shape[d],i) for d,a in old),Fraction(0)) for i in range(max(ks)+1)]
            u=Fraction(1,p*p); v=shape[p]
            for k in ks:
                direct=sum((Fraction(a,d*d)*r18_iprod(shape[d],k) for d,a in charges.items()),Fraction(0))
                mix=sum((comb(k,i)*r18_iprod(u,i)*r18_iprod(v,k-i)*prev[i] for i in range(k+1)),Fraction(0))
                rec=prev[k]-chi4(p)*u*mix
                assert direct==rec
                rows.append({'W_before':W,'p':p,'W_after':W*p,'k':k,'direct':str(direct),'rhs':str(rec),'difference':str(direct-rec)})
        old=new
    return {'rows':rows,'checks':{'chiral_fraction_recurrence':all(r['difference']=='0' for r in rows)}}



# Run 18 B1/B3. The moment bounds use rational interval arithmetic.
def _b_intpow(x, n):
    v = 1
    for _ in range(n):
        v *= int(x)
    return v


def _b_weights(V, H, h):
    scale = (1 << 55) * _b_intpow(V, 2*h+1)
    def fourth(n):
        s = n*n
        return s*s
    if h == 1:
        values = (scale // fourth(n) for n in range(V+1,H+1))
    elif h == 2:
        values = (scale // (n*n*n*n*n*n) for n in range(V+1,H+1))
    else:
        values = (scale // fourth(n*n) for n in range(V+1,H+1))
    return np.fromiter(values,dtype=np.int64,count=H-V)


_BCHAR = {'mobius_zeta':(1,)*12, 'invL_chi_neg4':(0,1,0,-1)*3,
          'invL_chi_neg3':(0,1,-1)*4, 'invL_chi_pos12':(0,1,0,0,0,-1,0,-1,0,0,0,1)}


def _b_schemes(V):
    F,j = 1,1
    while F*(j+1)<=V:
        j+=1
        F*=j
    regular={a for a in (12,24,120,720,900,2310,5040,F) if a<=V}
    extra={a for a in (6,30,210,450,2310) if a<=V}
    shifts={(a,'shift') for a in regular if a%24==12}
    out={'mobius_zeta':{(a,'ref') for a in regular},
         'invL_chi_neg4':{(a,'ref') for a in regular if a%12==0}|shifts,
         'invL_chi_neg3':{(a,'ref') for a in regular|extra if a%3==0},
         'invL_chi_pos12':{(a,'ref') for a in extra if a%12==6}|shifts}
    out['mobius_zeta'] |= set.union(*out.values())
    return out,regular


def _b_partners(n,V,A,kind):
    r=n%A
    if kind=='ref':
        mate=n+A-2*r
        usable=(r!=0)&(2*r!=A)
    else:
        mate=np.where(2*r<A,n+A//2,n-A//2)
        usable=np.ones(len(n),dtype=bool)
    right=np.flatnonzero(usable&(mate>V)&(mate<n))
    left=mate[right]-(V+1)
    assert np.all(n[left]//A==n[right]//A)
    return left,right


def _b_match(data,n,a,b,ch):
    chars=np.asarray(_BCHAR[ch],dtype=np.int8)[n%12]
    mu=data.mu[n]
    s=mu*chars
    active=s!=0
    c=active[a]&active[b]
    aa=a[c]; bb=b[c]
    opp=s[aa]!=s[bb]
    same_mu=mu[aa]==mu[bb]
    if ch!='mobius_zeta':
        assert np.all(chars[aa]==-chars[bb]) and np.array_equal(same_mu,opp)
    left=aa[opp]; right=bb[opp]
    ev=active.astype(np.int8); ev[right]=-1
    pa=(data.lpf[n[aa]]==n[aa]); pb=(data.lpf[n[bb]]==n[bb]); pp=pa&pb
    if ch!='mobius_zeta':
        assert np.all(opp[pp])
    counts={'active_addresses':int(active.sum()),'complete_supported_pairs':len(aa),
            'opposite_signed_pairs':len(right),'same_signed_pairs':len(aa)-len(right),
            'PA_PA_complete':int(pp.sum()),'PA_PA_cancel':int((opp&pp).sum()),
            'mixed_prime_composite_cancel':int((opp&(pa^pb)).sum()),
            'composite_composite_cancel':int((opp&~pa&~pb).sum()),
            'same_mu_complete':int(same_mu.sum()),'opposite_mu_complete':int((~same_mu).sum()),
            'seam_edge_or_void_partner_singletons':int(active.sum())-2*len(aa),
            'character_zero':int(np.count_nonzero(chars==0))}
    assert counts['PA_PA_cancel']+counts['mixed_prime_composite_cancel']+counts['composite_composite_cancel']==len(right)
    return active,ev,left,right,counts


def _b_pass(x,k):
    return _b_intpow(x.numerator,4)*_b_intpow(k,3)<_b_intpow(x.denominator,4)


def _b_prefix(ev,w):
    # All unscaled integer prefix masses are less than 2^55.
    return (np.cumsum(w*ev,dtype=np.int64),np.cumsum(ev>0,dtype=np.int32),
            np.cumsum(ev<0,dtype=np.int32))


def _b_verdict(ev,pref,V,k,h,x,tail=True):
    length=x-V; C=math.comb(k,h); degree=2*h+1
    rem=Fraction(C,degree*_b_intpow(x,degree)) if tail else Fraction()
    if length==0:
        return _b_pass(rem,k)
    acc,plus,minus=(int(v[length-1]) for v in pref)
    bits=55
    while True:
        tick=Fraction(C,(1<<bits)*_b_intpow(V,degree))
        if _b_pass(tick*(acc+plus)+rem,k): return True
        if not _b_pass(tick*(acc-minus)+rem,k): return False
        bits*=2
        numer=(1<<bits)*_b_intpow(V,degree)
        acc=sum(int(v)*(numer//_b_intpow(n,degree+1)) for n,v in enumerate(ev[:length],V+1) if v)


def _b_bounds(k,V,U,h,w,active,left,right):
    deg=2*h+1; C=math.comb(k,h); nc=int(active.sum()); npair=len(right)
    tick=Fraction(C,(1<<55)*_b_intpow(V,deg)); tail=Fraction(C,deg*_b_intpow(U,deg))
    hist=Fraction(C,deg*_b_intpow(V,deg))
    total=int(w[active].sum()); al=int(w[left].sum()); br=int(w[right].sum())
    def interval(l,u,remainder=0):
        return (max(Fraction(),tick*l+remainder),max(Fraction(),tick*u+remainder))
    vals={'historical':(hist,hist),'resolved':interval(total,total+nc,tail),
          'reflected':interval(total-2*br-npair,total-2*br+nc-npair,tail),
          'opposite_pair':interval(al-br-npair,al-br+npair),
          'singleton':interval(total-al-br,total-al-br+nc-2*npair),
          'unresolved_integral':(tail,tail)}
    return {'exact_bounds':{key:list(map(str,x)) for key,x in vals.items()},
            'ratios':{key:float(x[1])*math.sqrt(math.sqrt(k*k*k)) for key,x in vals.items()}}


def _b_compare(right,other,w,V,h):
    # The denominator and the unsigned mass are common: maximize the sum of right-end weights.
    a=np.setdiff1d(right,other,assume_unique=True); b=np.setdiff1d(other,right,assume_unique=True)
    if not len(a) and not len(b): return 0
    wt_a=int(w[a].sum()); wt_b=int(w[b].sum())
    if wt_a>wt_b+len(b): return 1
    if wt_b>wt_a+len(a): return -1
    exp=2*h+2
    delta=sum((Fraction(1,_b_intpow(V+1+int(x),exp)) for x in a),Fraction())
    delta-=sum((Fraction(1,_b_intpow(V+1+int(x),exp)) for x in b),Fraction())
    return (delta>0)-(delta<0)


def run_b13(data,tracks):
    """Exact finite reflection comparisons and first physical cutoff for each signed bound."""
    rows=[]; optima=[]; indices={}
    for name,k,V,Tmax in tracks:
        if name.startswith('quartic') and int(name.split('-')[-1]) not in (8,12,16,24,32,48):
            continue
        if not name.startswith('quartic') and name not in ('factorial-5040','factorial-40320','primorial-2310','primorial-30030'):
            continue
        U=max(V,Tmax); schemes,regular=_b_schemes(V)
        tasks={(a,kind,ch,h) for ch,methods in schemes.items() for a,kind in methods for h in (1,2,3)}
        stock={}; best={}; H=U
        while tasks:
            data.extend(H)
            n=np.arange(V+1,H+1,dtype=np.int64)
            weights={h:_b_weights(V,H,h) for h in sorted({task[-1] for task in tasks})}
            pending=set()
            for A,kind in sorted({(t[0],t[1]) for t in tasks}):
                a,b=_b_partners(n,V,A,kind)
                for ch in sorted(ch for ch in schemes if (A,kind) in schemes[ch]):
                    hs=[h for h in (1,2,3) if (A,kind,ch,h) in tasks]
                    if not hs: continue
                    active,ev,left,right,counts=_b_match(data,n,a,b,ch)
                    if H==U:
                        rail=np.bincount(n[left]%12,minlength=12)
                        counts['cancel_by_lower_mod12']=list(map(int,rail))
                        rail=np.bincount(n[right]%12,minlength=12)
                        counts['cancel_by_upper_mod12']=list(map(int,rail))
                    for h in hs:
                        key=A,kind,ch,h
                        w=weights[h]; pref=_b_prefix(ev,w)
                        if H==U:
                            hist=Fraction(math.comb(k,h),(2*h+1)*_b_intpow(V,2*h+1))
                            act=active.astype(np.int8)
                            unp=_b_prefix(act,w)
                            unsigned_pass=_b_verdict(act,unp,V,k,h,U)
                            ref_pass=_b_verdict(ev,pref,V,k,h,U)
                            is_control=(ch=='mobius_zeta' and (kind!='ref' or A not in regular))
                            row={'track':name,'V':V,'U':U,'A':A,'method':kind,'channel':ch,'h':h,
                                 'extra_geometry_control':is_control,'counts':counts,
                                 **_b_bounds(k,V,U,h,w,active,left,right),
                                 'historical_pass':_b_pass(hist,k),'unsigned_pass':unsigned_pass,'reflected_pass':ref_pass,
                                 'strict_reflection_only_at_U':ref_pass and not unsigned_pass}
                            stock[key]=row
                            if not is_control:
                                group=ch,h
                                if group not in best:
                                    best[group]=(right,[(A,kind)])
                                else:
                                    cmp=_b_compare(right,best[group][0],w,V,h)
                                    if cmp>0: best[group]=(right,[(A,kind)])
                                    elif cmp==0: best[group][1].append((A,kind))
                        row=stock[key]
                        if _b_verdict(ev,pref,V,k,h,H):
                            lo=V; hi=H
                            while lo<hi:
                                mid=(lo+hi)//2
                                if _b_verdict(ev,pref,V,k,h,mid): hi=mid
                                else: lo=mid+1
                            assert _b_verdict(ev,pref,V,k,h,lo) and (lo==V or not _b_verdict(ev,pref,V,k,h,lo-1))
                            act=active.astype(np.int8)
                            lone=not _b_verdict(act,_b_prefix(act,w),V,k,h,lo)
                            row['cutoff_certificate']={'first_pass':lo,'strictly_reflection_only_at_first_pass':lone,
                                                       'first_strict_reflection_only':lo if lone else None,
                                                       'verified_previous_failure':lo>V}
                        else:
                            # End on an actual closed wave: subsequent pairs cannot touch this prefix.
                            closed=(H//A)*A-1
                            if closed>=V and not _b_verdict(ev,pref,V,k,h,closed,tail=False):
                                ii=closed-V-1
                                total_l=int(pref[0][ii])-int(pref[2][ii]) if ii>=0 else 0
                                lower=Fraction(math.comb(k,h)*total_l,(1<<55)*_b_intpow(V,2*h+1))
                                row['cutoff_certificate']={'first_pass':None,'first_strict_reflection_only':None,
                                                           'permanent_closed_wave_at':closed,'permanent_lower':str(lower),
                                                           'permanent_lower_ratio':float(lower)*math.sqrt(math.sqrt(k*k*k))}
                            else:
                                pending.add(key)
            if H==U:
                for (ch,h),(_,win) in sorted(best.items()):
                    optima.append({'track':name,'channel':ch,'h':h,'anchors':win,
                                   'ratio':stock[win[0][0],win[0][1],ch,h]['ratios']['reflected']})
                best.clear()
            tasks=pending
            if pending:
                H=2*H
        for (A,kind,ch,h),r in sorted(stock.items()):
            if ch!='mobius_zeta':
                control=stock[A,kind,'mobius_zeta',h]
                c=r['counts']; b=control['counts']
                t=c['opposite_signed_pairs']; d=c['complete_supported_pairs']
                p=b['opposite_signed_pairs']; q=b['complete_supported_pairs']
                r['same_geometry_bare']={'conditional_pair_yield':[t,d],'bare_pair_yield':[p,q],
                                        'higher_yield_on_own_support':t*q>p*d,'more_canceled_pairs_absolute':t>p,
                                        'bare_opposites_on_identical_supported_pairs':c['opposite_mu_complete'],
                                        'higher_yield_on_identical_supported_pairs':t>c['opposite_mu_complete'],
                                        'bare_saved':control['strict_reflection_only_at_U']}
            r['next_unsigned_order_passes']=stock[A,kind,ch,h+1]['unsigned_pass'] if h<3 else None
            rows.append(r)
            if not r['extra_geometry_control']:
                indices.setdefault((name,ch),[]).append(r)
    summary=[]
    for (name,ch),items in sorted(indices.items()):
        min_u=next((h for h in (1,2,3) if any(r['unsigned_pass'] for r in items if r['h']==h)),None)
        min_p=next((h for h in (1,2,3) if any(r['reflected_pass'] for r in items if r['h']==h)),None)
        summary.append({'track':name,'channel':ch,'min_resolved':min_u,'min_paired':min_p,
                        'strict_moment_saving':min_u is not None and min_p is not None and min_p<min_u})
    return {'rows':rows,'optima':optima,'order_summary':summary,'checks':{'all_cutoffs_certified':all('cutoff_certificate' in r for r in rows),
            'supported_character_flip_and_partition':True},
            'definitions':{'bounds':'Endpoints are exact rational outward bounds for the exact sum. Exact summands C(k,h)n^(-2h-2) selected by physical n; saved credit is twice the sum on upper partners. Tick is C(k,h)/(2^55 V^(2h+1)); finite intervals include every per-term rounding error. Float ratios display the upper rational endpoint times k^(3/4). Decisions compare rational fourth powers, refining on straddlers.',
                'cutoff':'First integer H>=V where the paired certificate is strictly below k^(-3/4). Adding address n<=H increases the resolved part by at most C(k,h)n^(-2h-2), bounded by the drop in the integral; hence monotone. When no first pass occurs, a closed-wave prefix has permanent mass already at least the target. Unsigned is likewise monotone, so if it already passes at the first paired crossing, there is no later reflection-only crossing.',
                'geometry':'Ref uses tA+r <-> tA+A-r with r=0 or A/2 fixed. Half shift swaps the two half-waves of the same t. Character checks include every nonzero residue on its own conductor, independently of four mod-12 unit labels. Additional bare control geometries use precisely the same involutions as the inverses. Lower/upper rail counts are ordered by residues 0..11.'}}



HERE = Path(__file__).resolve().parent
RAILS18 = (1, 5, 7, 11)
CHANNELS = ('mobius_zeta','catalan_L','invL_chi_neg4','invL_chi_neg3','invL_chi_pos12')
QCHANNELS = {f'qrough_{c}_{q}': (c,q) for c,qs in (
    ('mobius',(2,3,5,7)),('invL_chi4',(3,5,7))) for q in qs}


def b_pulse_z(n,d):
    return n//d-(n-1)//d


def ruler(x):
    j,F=1,1
    while F*(j+1)<=x:
        j+=1
        F*=j
    return j,F


class PhysicalData:
    """Pull each physical address onto its first firing source and replay its smaller cofactor."""
    def __init__(self,H):
        self.high=0
        self.extend(H)

    def extend(self,H):
        if H<=self.high:
            return
        small=[]
        for d in range(2,math.isqrt(H)+1):
            if all(not b_pulse_z(d,p) for p in small if p*p<=d):
                small.append(d)
        addr=np.arange(H+1,dtype=np.int64)
        least=addr.astype(np.int32)
        live=addr[2:]
        pulses=0
        # Pull only unresolved physical rows at or above the active square onset.
        for p in small:
            live=live[np.searchsorted(live,p*p):]
            if len(live)==0:
                break
            hit=b_pulse_z(live,p)
            pulses+=len(live)
            least[live[hit==1]]=p
            live=live[hit==0]
        greatest=least.copy()
        signs=np.ones(H+1,dtype=np.int8)
        signs[0]=0
        factor_replays=0
        start=2
        while start<=H:
            end=min(H+1,2*start)
            ni=addr[start:end]
            pi=least[start:end]
            co=ni//pi
            assert np.all(co<start) and np.all(pi*co==ni)
            greatest[start:end]=np.maximum(pi,greatest[co])
            signs[start:end]=np.where(b_pulse_z(co,pi),0,-signs[co])
            factor_replays+=len(ni)
            start=end
        self.mu,self.lpf,self.gpf=signs,least,greatest
        self.high=H
        self.ops={'source_pulses':pulses,'cofactor_replays':factor_replays}
        self.tiles=[]
        start=1
        while start<=H:
            j,A=ruler(start)
            stop=min(H+1,(j+1)*A)
            ni=addr[start:stop]
            t,r=np.divmod(ni,A)
            g=greatest[start:stop]
            z,phase=np.divmod(A,g)
            carry,rem=np.divmod(t*phase+r,g)
            cof=t*z+carry
            assert np.all(A*t+r==g*cof+rem) and not np.any(rem)
            assert np.all(A+(t-1)*A+r==ni)
            reflected=t*A+A-r
            assert np.all(reflected+ni==(2*t+1)*A)
            self.tiles.append([j,A,start,stop-1,int(cof.sum()),int(r.sum()),int(reflected.sum())])
            start=stop
        self.ops['factorial_shear_addresses']=H

    def prime(self,n):
        return n>=2 and self.lpf[n]==n


def tracks18():
    tracks=[]
    for m in (8,12,16,24,32,48):
        k=420*m*m*m*m
        tracks.append((f'quartic-{m}',k,math.isqrt(4*k-1)+1,8*m*m*m))
    for family,values in (('factorial',(5040,40320)),('primorial',(2310,30030))):
        for V in values:
            k=V*V//4
            den=420*420*420
            numer=4096*k*k*k
            H=math.isqrt(math.isqrt(numer//den))
            H+=int(H*H*H*H*den<numer)
            tracks.append((f'{family}-{V}',k,V,max(2*V,H)))
    return tracks


# Q62 multiplication in four integer limb products. Each intermediate fits uint64.
DAMP_BITS=62
DAMP_ONE=1<<DAMP_BITS
LIMB_MASK=(1<<31)-1

def mul_q62(a,b,upper):
    ah,al=a>>31,a&LIMB_MASK
    bh,bl=b>>31,b&LIMB_MASK
    low=al*bl
    cross=ah*bl+al*bh+(low>>31)
    z=ah*bh+(cross>>31)
    if upper:
        z=z+(((cross&LIMB_MASK)|(low&LIMB_MASK))!=0)
    return z


def additive_shapes(limit):
    """Propagate the shifted square-end band and the triangular fold by additions.

    Increase the band length by one, translate its old summands, and append
    the new last summand. Both translations use the previously accumulated square.
    """
    address=np.arange(limit+1,dtype=np.int64)
    triangular=np.cumsum(address)
    previous=triangular-address
    square=previous+previous+address
    old_square=np.r_[np.int64(0),square[:-1]]
    # S(square-d+1,square): old d-1 terms each translate up by 2(d-1).
    upper_sum=np.cumsum(old_square+old_square+square)
    # S(T(d-1),T(d)-1): old d-1 terms each translate up by d-1.
    steps=old_square+triangular-1
    steps[0]=0
    half=np.cumsum(steps)
    block=half+half
    volume=upper_sum+previous
    assert np.array_equal(volume-block,address)
    return triangular,square,block,volume


def kflex_atoms(n,k,shapes):
    """Start from the summed bands. Normalize and compose their rational values."""
    d=n.astype(np.uint64)
    _,squares,blocks,volumes=shapes
    square=squares[n].astype(np.uint64)
    block=blocks[n].astype(np.uint64)
    cube=volumes[n].astype(np.uint64)
    deficit=cube-block
    assert np.all(deficit==d)
    # Divide numerator and denominator of the exact deficit by d before scaling.
    den=cube//d
    assert np.all(den==square)
    numer=deficit//d
    low=DAMP_ONE-(DAMP_ONE*numer+den-1)//den
    high=DAMP_ONE-(DAMP_ONE*numer)//den
    a=np.full(len(d),DAMP_ONE,dtype=np.uint64)
    b=a.copy()
    steps=k
    while steps:
        if steps&1:
            a,b=mul_q62(a,low,False),mul_q62(b,high,True)
        steps//=2
        if steps:
            low,high=mul_q62(low,low,False),mul_q62(high,high,True)
    bits=58+(k.bit_length()-1)//2
    factor=1<<(bits-DAMP_BITS)
    def weight(z,up):
        u,r=np.divmod(z,square)
        return (u*factor+(r*factor+(square-1 if up else 0))//square).astype(np.int64)
    bottom,top=weight(a,False),weight(b,True)
    assert np.all(bottom>=0) and np.all(bottom<=top)
    return bits,bottom,top


def interval_sum(lower,upper,mask):
    return [int(lower[mask].sum()),int(upper[mask].sum())]


def scale_display(ticks,unit,scale):
    lo,hi=ticks
    return [float(lo/unit*scale),float(hi/unit*scale)]


def scale_record(pair,unit,m,k):
    sc=math.sqrt(k*math.sqrt(k))
    absolute=[0 if pair[0]<=0<=pair[1] else min(map(abs,pair)),max(map(abs,pair))]
    return {'ticks':pair,'historical':scale_display(pair,unit,1000000*m*m*m),
            'abs_k34':scale_display(absolute,unit,sc),
            'abs_k34_fourth_exact':[str(Fraction(r18_iprod(z,4)*k*k*k,r18_iprod(unit,4))) for z in absolute],
            'lt_one_historical':absolute[1]*1000000*m*m*m<unit,
            'lt_one_k34':r18_iprod(absolute[1],4)*k*k*k<r18_iprod(unit,4)}


def run_frontier(data,m):
    k=420*m*m*m*m
    T=8*m*m*m
    V=math.isqrt(4*k-1)+1
    j,A=ruler(V)
    n=np.arange(1,T+1,dtype=np.int64)
    g=data.gpf[n]
    shapes=additive_shapes(T)
    low_rows=[]
    high_rows=[]
    for block in range(0,T,32768):
        bits,lo,hi=kflex_atoms(n[block:block+32768],k,shapes)
        low_rows.append(lo)
        high_rows.append(hi)
    lo=np.concatenate(low_rows)
    hi=np.concatenate(high_rows)
    # Protect signed integer reductions, including signed prefix sums.
    max_chunk=sum(int(hi[i:i+2048].sum()) for i in range(0,T,2048))
    assert max_chunk<1<<62 and (int(hi.max())*2048)<1<<63
    unit=1<<bits
    cuts=sorted({1,math.isqrt(V),T//7,T//5,T//3,T//2,T,V}|
                (set(np.flatnonzero(data.lpf[2:max(V,T)+1]==np.arange(2,max(V,T)+1))+2) if m<=24 else set()))
    cuts=[int(x) for x in cuts if x>=1]
    ix=np.argsort(g,kind='stable')
    positions=np.searchsorted(g[ix],cuts,side='right')
    chi4=np.take([0,1,0,-1],n%4)
    chi3=np.take([0,1,-1],n%3)
    mu=data.mu[n]
    signs=(mu,chi4,mu*chi4,mu*chi3,mu*chi3*chi4)
    ch=dict(zip(CHANNELS,signs))
    if m>=8:
        for name,(base,Q) in QCHANNELS.items():
            ch[name]=(mu if base=='mobius' else mu*chi4)*((data.lpf[n]>Q)|(n==1))
    prime=(n>1)&(g==n)
    late=g>V
    lost=late&~prime
    cof=n//g
    wave,slot=np.divmod(n,A)
    Aq,Ar=np.divmod(A,g)
    carry,rem=np.divmod(wave*Ar+slot,g)
    assert np.all(n==g*(wave*Aq+carry)+rem) and not np.any(rem)
    residual_cof=sorted(int(x) for x in np.unique(cof[lost]))
    groups={}
    for c in residual_cof:
        idx=np.flatnonzero(lost&(cof==c))
        groups[c]=[idx[g[idx]%12==r] for r in RAILS18]+[idx[~np.isin(g[idx]%12,RAILS18)]]
    result={'m':m,'k':k,'T':T,'V':V,'j':j,'A':A,'tick_denominator':unit,'cuts':cuts,'channels':{}}
    for name,sign in ch.items():
        lower=np.where(sign<0,-hi,np.where(sign>0,lo,0))
        upper=np.where(sign<0,-lo,np.where(sign>0,hi,0))
        raw=interval_sum(lower,upper,~late)
        adm=interval_sum(lower,upper,~lost)
        complete=interval_sum(lower,upper,slice(None))
        resid=interval_sum(lower,upper,lost)
        assert [adm[i]+resid[i] for i in (0,1)]==complete
        by_c={}
        for c,sets in groups.items():
            entries=[]
            for sel in sets:
                ss=sign[sel]
                entries.append([len(sel),int((ss>0).sum()),int((ss<0).sum()),int(lower[sel].sum()),int(upper[sel].sum())])
            by_c[str(c)]=entries
        assert [sum(row[3+i] for ss in by_c.values() for row in ss) for i in (0,1)]==resid
        metrics={label:scale_record(pair,unit,m,k) for label,pair in (
            ('raw',raw),('admitted',adm),('completed',complete),('discrepancy',resid))}
        metrics['cofactor_owner_rails']=by_c
        metrics['prime_tail_ticks']=interval_sum(lower,upper,late&prime)
        metrics['anchored_at_V_ticks']=[interval_sum(lower,upper,(~late)&mask) for mask in (wave==0,wave>0)]
        if name in CHANNELS:
            def prefixes(v):
                return np.r_[np.int64(0),np.cumsum(v[ix])][positions]
            raw_l,raw_u=prefixes(lower),prefixes(upper)
            pl,pu=lower*prime,upper*prime
            admitted_l=raw_l+int(pl.sum())-prefixes(pl)
            admitted_u=raw_u+int(pu.sum())-prefixes(pu)
            metrics['frontier_ticks']=np.column_stack((raw_l,raw_u,admitted_l,admitted_u,
                  complete[0]-admitted_l,complete[1]-admitted_u)).tolist()
        if name in QCHANNELS:
            Q=QCHANNELS[name][1]
            prefix=math.prod(p for p in (2,3,5,7) if p<=Q)
            qw,qr=np.divmod(n,prefix)
            for q in (2,3,5,7):
                if q<=Q:
                    assert np.array_equal(b_pulse_z(n,q),b_pulse_z(qr,q))
            metrics['rough_prefix']={'period':prefix,'wave0':interval_sum(lower,upper,(qw==0)&~late),
                                     'propagated':interval_sum(lower,upper,(qw>0)&~late)}
        if name=='mobius_zeta':
            metrics['compensated_remainder']=scale_record(interval_sum(lower,upper,lost&(cof!=2)&(cof!=3)),unit,m,k)
        result['channels'][name]=metrics
    return result


def euler_factors():
    answers={}
    with localcontext() as ctx:
        ctx.prec=50
        for name,(base,Q) in QCHANNELS.items():
            signed=Decimal(1)
            worst=Decimal(1)
            for p in (2,3,5,7):
                if p>Q: break
                chi=1 if base=='mobius' else (0,1,0,-1)[p%4]
                u=Decimal(1)/Decimal(p).sqrt()
                signed/=1-chi*u
                worst/=1-abs(chi)*u
            # Independent exact dyadic enclosures of each algebraic factor.
            unit=1<<100
            sl=su=wl=wu=Fraction(1)
            for p in (2,3,5,7):
                if p>Q: break
                sign=1 if base=='mobius' else (0,1,0,-1)[p%4]
                root=math.isqrt(p*unit*unit)
                lo,hi=Fraction(unit,root+1),Fraction(unit,root)
                sl*=1/(1-min(sign*lo,sign*hi))
                su*=1/(1-max(sign*lo,sign*hi))
                wl*=1/(1-abs(sign)*lo)
                wu*=1/(1-abs(sign)*hi)
            answers[name]={'real_half':str(signed),'absolute_uniform_upper':str(worst),
                           'real_half_interval':list(map(str,(sl,su))),
                           'uniform_constant_interval':list(map(str,(wl,wu)))}
    return answers


def _a3_cube_floor(x):
    # Direct symbolic bands S(square-d+1,square) and S(T(d-1),T(d)-1).
    # The extracted root is their residual after adjoining the lower triangle.
    root = volume = 0
    tri = 0
    while True:
        candidate = root+1
        square = tri+tri+candidate
        upper = sum(range(square-root,square+1))
        next_tri = tri+candidate
        half = sum(range(tri,next_tri))
        proposed = upper+tri
        extracted = proposed-half-half
        assert extracted==candidate
        if proposed>x:
            return root,volume,x-volume,proposed-volume
        root,volume,tri = extracted,proposed,next_tri


def _a3_reflect(values,cut,x,modulus,literal):
    # Keep each signed weight attached to its physical m, including content zeros.
    mass = sum(abs(w) for w in values.values())
    odd_mass = sum(abs(w) for m,w in values.items() if m%2)
    active = sum(w != 0 for w in values.values())
    opp = same = credit = singles = signed = 0
    reasons = dict(edge=0, seam=0, ineligible=0, zero_weight_mate=0)
    example = None
    for m,w in values.items():
        if not w:
            continue
        t,r = divmod(m,modulus)
        partner = modulus-m if literal else t*modulus+modulus-r
        if not cut < partner <= x:
            reason = 'edge'
        elif not r or partner==m:
            reason = 'seam'
        elif partner not in values:
            reason = 'ineligible'
        elif not values[partner]:
            reason = 'zero_weight_mate'
        else:
            if partner < m:
                continue
            z = values[partner]
            assert {m%12,partner%12} == {1,5}
            assert (m+partner)%12==6
            signed += w+z
            if w*z < 0:
                opp += 1
                credit += abs(w)+abs(z)-abs(w+z)
                if example is None:
                    example = [m,partner,t,r,w,z]
            else:
                same += 1
            continue
        reasons[reason] += 1
        singles += 1
        signed += w
    assert active == 2*(opp+same)+singles and signed==sum(values.values())
    return {'M':modulus,'opposite_pairs':opp,'same_sign_pairs':same,
            'unpaired_active':singles,'singletons_for_cancellation':active-2*opp,
            'singletons_by_cause':reasons,'zero_weight_directions':len(values)-active,
            'signed':signed,'unsigned_before':mass,'unsigned_after':mass-credit,
            'cancelled_l1':credit,'retained_l1_ratio':str(Fraction(mass-credit,mass)),
            'odd_retained_l1_ratio':str(Fraction(odd_mass-credit,odd_mass)),
            'first_opposite_m_partner_t_r_weight_partnerweight':example}


def run_a3(data):
    anchors=(720,900,5040,10000,27000,40320,100000,518400)
    last=anchors[-1]
    multiplicity={1:1}
    for m in range(2,last+1):
        if m%12 not in (1,2,5,10) or not data.mu[m]:
            continue
        p=int(data.lpf[m])
        if p!=2 and p%4!=1:
            continue
        parent=m//p
        if parent in multiplicity:
            multiplicity[m]=multiplicity[parent]*(1 if p==2 else 2)
    content=[]
    for h in range(1,math.isqrt(last)+1,2):
        if not data.mu[h]:
            continue
        prime_rows=[]
        rem=h
        while rem>1:
            p=int(data.lpf[rem])
            prime_rows.append(p)
            rem//=p
        content.append((h*h,1 if h%4==1 else -1,prime_rows))
    rows=[]
    for x in anchors:
        cut,lower,leftover,advance=_a3_cube_floor(x)
        groups={band:{k:0 for k in ('R1','R5','even')}
                for band in ('small','intermediate','top')}
        values={}
        examples={}
        for m,count in multiplicity.items():
            if m>x:
                break
            y=x//m
            sm=0
            for h2,chi,prime_rows in content:
                if h2>y:
                    break
                if (y//h2)%4 in (1,2) and not any(b_pulse_z(m,p) for p in prime_rows):
                    sm+=chi
            weight=count*int(data.mu[m])*sm
            band='small' if m<=cut else ('top' if 3*m>x else 'intermediate')
            rail='even' if m%2==0 else 'R'+str(m%12)
            groups[band][rail]+=weight
            if band=='top':
                assert sm==1
            if m>cut:
                values[m]=weight
                examples.setdefault(rail,[m,count,int(data.mu[m]),sm,weight])
        small,middle,top=(sum(groups[g].values()) for g in ('small','intermediate','top'))
        large=middle+top
        total=int(np.sum(data.mu[1:x+1],dtype=np.int64))
        assert small+large==total
        if x==10000:
            assert (total,small,large)==(-23,9,-32)
        # The square of the normalized magnitude is an exact rational; sign is
        # stored separately in each raw integer. Floats are display values only.
        def normalized(v):
            return {'signed':v,'over_sqrt_x':v/math.sqrt(x),
                    'squared_normalized':str(Fraction(v*v,x))}
        tiled=[_a3_reflect(values,cut,x,a,False) for a in (30,210,450,2310)]
        fixed=[_a3_reflect(values,cut,x,a,True) for a in (30,210,450,2310)]
        rows.append({'X':x,'cube_floor':cut,'cube_at_floor':lower,'cube_slack':leftover,
                     'next_cube_increment':advance,'Mertens':total,'small':normalized(small),
                     'large':normalized(large),'top':top,'intermediate':middle,'signed_by_band_rail':groups,
                     'eligible_large':len(values),'examples_m_c_mu_S_weight':examples,
                     'tiled':tiled,'literal':fixed})
    return {'rows':rows,
            'formula':'Primitive direction m, Cartesian content h, quotient t. c(m)=2 per distinct split prime and one ramified choice. S_m sums squarefree odd h coprime to m, weighted by chi4(h) times the character prefix at floor(X/(m*h*h)), equal to 1 on residues 1,2 modulo 4 and 0 otherwise.',
            'reflection':'Literal m -> M-m and physical tM+r -> tM+M-r. Cancellation uses the actual signed c(m)*mu(m)*S_m. Same-sign pairs are two singletons for cancellation. Retained ratio is the coalesced L1 mass divided by the original L1 mass. Signed totals stay invariant. Even m reflect into ineligible multiples of four.',
            'gate_all_tiled_l1_reduced':all(s['cancelled_l1']>0 for r in rows for s in r['tiled']),
            'gate_all_literal_l1_reduced':all(s['cancelled_l1']>0 for r in rows for s in r['literal'])}


def rectangle_crosscheck(data,tracks):
    checks=[]
    tri,squares,_,_=additive_shapes(max(t[3] for t in tracks))
    for name,k,V,U in tracks:
        n=np.arange(V+1,U+1,dtype=np.int64)
        count=0
        sample=None
        for A in (12,24,720):
            ia,ib=_b_partners(n,V,A,'ref')
            good=(data.lpf[n[ia]]==n[ia])&(data.lpf[n[ib]]==n[ib])
            a,b=n[ia[good]],n[ib[good]]
            M,r=(a+b)//2,(b-a)//2
            P=a*b
            assert np.array_equal(P+squares[r],squares[M])
            i=np.flatnonzero(M[1:]==M[:-1])
            if len(i):
                # Sorted by upper address hence increasing radius at a fixed M.
                i2=i+1
                delta=P[i]-P[i2]
                interval=tri[r[i2]-1]-tri[r[i]-1]
                s_hat=interval+interval
                assert np.array_equal(delta,s_hat+r[i2]-r[i])
                if sample is None:
                    j=int(i[0])
                    target=int(P[j]-P[j+1]+squares[r[j]])
                    rad=int(np.searchsorted(squares,target))
                    assert rad==int(r[j+1])
                    sample=list(map(int,(M[j],a[j],b[j],a[j+1],b[j+1],P[j],P[j+1],rad)))
                count+=len(i)
        checks.append({'track':name,'adjacent_semiprime_pairs_same_M':count,'example_M_a_b_c_d_ab_cd_extracted_r':sample})
    return checks


def native_kernel_checks():
    checked=0
    tri,sq,block,volume=additive_shapes(128)
    for d in range(1,129):
        square=int(sq[d])
        twice=sum(range(int(tri[d-1]),int(tri[d])))
        upper=sum(range(square-d+1,square+1))
        assert square==sum(range(d))+sum(range(d))+d
        assert volume[d]==upper+sum(range(d)) and block[d]==twice+twice
        assert volume[d]-block[d]==d
    for k in (8192,8193,8207):
        addresses=np.array([1,2,3,7,11,31,67],dtype=np.int64)
        bits,lo,hi=kflex_atoms(addresses,k,additive_shapes(int(addresses[-1])))
        for n,l,u in zip(addresses,lo,hi):
            d=int(n)
            exact=r18_iprod(Fraction((d-1)*d*(d+1),d*d*d),k)/(d*d)
            assert Fraction(int(l),1<<bits)<=exact<=Fraction(int(u),1<<bits)
            checked+=1
    return checked


def dependencies():
    root=HERE.parents[1]
    rels=('ExactSpecies/Catalan/CatalanWeightingFunctions.lean','Topologies/CoordinateGridTopology.lean',
          'FlickerWaveform/PrefixCoset_Definition.lean','Goldbach/Research/SemiprimeDifference.lean',
          'RiemannHypothesis/Research/EFTWeilLcmAnchorAndMultipoleBridge.lean',
          'RiemannHypothesis/Research/GaussianSpeciesRSCAndHNFBridge.lean',
          'Goldbach/Research/PairedContinuation/OperationalWaveSumCommRingAndWalkBridge.lean',
          'Goldbach/Research/PairedContinuation/ExactFlickerInfinitePnPlusOneClosure.lean',
          'Goldbach/Research/PairedContinuation/ZeroOracleShadowWeaveAndKorialCalculusBridge.lean',
          'Goldbach/Research/PairedContinuation/GCircuitDiodeAndRationalWeierstrassBridge.lean',
          'research/SGCounter/reciprocal_prime_step.md','research/SGCounter/factorial_owner_balance.md',
          'research/SGCounter/gaussian_species_owner_bridge.md')
    hashes={r:hashlib.sha256((root/r).read_bytes()).hexdigest() for r in rels}
    path=next((root/'research').glob('Run17B_Bisected*/receipt_r17b*.json'))
    raw=path.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    assert digest=='5897de22d1bdd3b5700f77ab173f485d60419eee21dee34804a383e06a9c62b9'
    hashes[str(path.relative_to(root))]=digest
    old=json.loads(raw)['results']['A']['factorial_ruler']
    return hashes,old


def verify_old(old,sweeps):
    results=[]
    for a,row in zip(sweeps,old['tracks']):
        if a['m']>24: break
        assert row['track']=='quartic-'+str(a['m'])
        for ch,label in [('mobius_zeta','mobius'),('catalan_L','catalan')]:
            s=a['channels'][ch]
            fields=row['forecasts'][str(a['V'])][label]
            for new,prior in [('raw','raw'),('admitted','after_prime_admission'),('discrepancy','completed_minus_after')]:
                x=s[new]['ticks']
                y=fields[prior]
                den=int(old['unit'])
                assert x[0]*den<=y[1]*a['tick_denominator'] and y[0]*a['tick_denominator']<=x[1]*den
                results.append([a['m'],ch,new])
    return results


def evaluate():
    sources,old=dependencies()
    data=PhysicalData(8*48*48*48)
    tracks=tracks18()
    rec=run_recurrence()
    wave=[run_frontier(data,m) for m in (2,4,8,12,16,24,32,40,48)]
    hist=verify_old(old,wave)
    gauss=run_a3(data)
    b=run_b13(data,tracks)
    cat=run_b2(tracks)
    def metric(m,c):
        return next(x for x in wave if x['m']==m)['channels'][c]
    def residual(m,c):
        return metric(m,c)['discrepancy']
    gates={}
    for ch in ('catalan_L','invL_chi_neg4','invL_chi_pos12'):
        for key in ('lt_one_historical','lt_one_k34'):
            gates[ch+'_'+key+'_high_grid']=all(residual(m,ch)[key] for m in (24,32,40,48))
    gates['rough_cutoffs_exact']=all(residual(m,'qrough_'+base+'_'+str(q))['ticks']==[0,0]
                                        for m,q in ((24,3),(32,5),(40,7),(48,7))
                                        for base in ('mobius','invL_chi4'))
    gates['positive12_no_descendants_m24']=residual(24,'invL_chi_pos12')['ticks']==[0,0]
    gates['cofactor_2_3_compensation_m24']=metric(24,'mobius_zeta')['compensated_remainder']['ticks']==[0,0]
    gates['all_gaussian_tiled_strict']=gauss['gate_all_tiled_l1_reduced']
    gates['all_gaussian_literal_strict']=gauss['gate_all_literal_l1_reduced']
    gates['all_catalan_tracks_one_fewer_order']=cat['gates']['B2_all_tracks_full_moment']
    for ch in ('mobius_zeta','invL_chi_neg4','invL_chi_neg3','invL_chi_pos12'):
        wins={r['track'] for r in b['order_summary'] if r['channel']==ch and r['strict_moment_saving']}
        gates[ch+'_more_than_one_saved_track']=len(wins)>1
        if ch!='mobius_zeta':
            rows=[r for r in b['rows'] if r['channel']==ch and r['h']==1]
            gates[ch+'_uniform_improved_matched_yield']=all(r['same_geometry_bare']['higher_yield_on_identical_supported_pairs'] for r in rows)
            gates[ch+'_more_saved_tracks_than_bare']=len(wins)>sum(z['strict_moment_saving'] for z in b['order_summary'] if z['channel']=='mobius_zeta')
    gates['recurrence_exact']=all(rec['checks'].values())
    gates['historical_replay_36_intersections']=len(hist)==36
    gates['gaussian_band_reconstructs_all_anchors']=all(r['Mertens']==r['small']['signed']+r['large']['signed'] for r in gauss['rows'])
    gates['squarefree_prime_pairs_flip_on_supported_schemes']=all(
        r['counts']['PA_PA_complete']==r['counts']['PA_PA_cancel'] for r in b['rows'] if r['channel']!='mobius_zeta')
    gates['mu_extension_always_crosses_by_increasing_U']=all(r['cutoff_certificate']['first_pass'] is not None for r in b['rows'] if r['channel']=='mobius_zeta')
    gates['chiral_raw_neg4_high_grid_under_one_k34']=all(metric(m,'invL_chi_neg4')['raw']['lt_one_k34'] for m in (24,32,40,48))
    gates['cofactor23_compensation_suffices_entire_high_grid']=all(metric(m,'mobius_zeta')['compensated_remainder']['ticks']==[0,0] for m in (24,32,40,48))
    findings={('R18-POS-' if val else 'R18-GUARD-')+key:key for key,val in gates.items()}
    ops=dict(data.ops,centered_kflex_atoms=sum(a['T'] for a in wave),fraction_kernel_crosschecks=native_kernel_checks(),
             direct_additive_band_replays=128,gaussian_additive_root_extractions=len(gauss["rows"]),
             chiral_recurrences=len(rec['rows']),historical_intersections=len(hist),finite_reflection_cells=len(b['rows']))
    assert len(hist)==36 and all(b['checks'].values()) and all(rec['checks'].values())
    ids=(1,2,3,4,7,24,81,120,720,5040,40320,884736)
    triangles,squares,blocks,volumes=additive_shapes(ids[-1])
    extraction_examples=[
        [d,int(triangles[d-1]),int(squares[d]),int(volumes[d]-triangles[d-1]),
         int(blocks[d]//2),int(volumes[d]),int(volumes[d]-blocks[d])] for d in ids]
    result={'additive_examples_d_triangle_square_upper_fold_volume_extracted':extraction_examples,'upstream_sha256':sources,'A1_A2':wave,'A1_recurrence':rec,'A2_euler':euler_factors(),'A3':gauss,
            'B1_B3':b,'B2':cat,'history_matches':hist,'factorial_tiles':data.tiles,
            'rectangle_extraction':rectangle_crosscheck(data,tracks),'gates':gates,'finding_ids':findings}
    return {'all_checks_ok':True,'tier':'C','results':result,'native_operator_receipts':ops,
            'results_sha256':hashlib.sha256(encoded(result)).hexdigest()}


def encoded(obj):
    return json.dumps(obj,sort_keys=True,separators=(',',':'),allow_nan=False).encode()


def main():
    receipt=evaluate()
    path=HERE/'receipt_r18_chiral_catalan_reflection.json'
    blob=encoded(receipt)+b'\n'
    path.write_bytes(blob)
    print(receipt['results_sha256'],hashlib.sha256(blob).hexdigest(),len(blob))


if __name__=='__main__':
    main()
