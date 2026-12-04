"""Run 17B. Physical square-cutoff classification, exact local operators and root brackets."""
from pathlib import Path
from fractions import Fraction
from functools import cache
from collections import Counter, defaultdict
from math import comb, factorial, isqrt, prod
import math
import hashlib
import json
import sys
import numpy as np
import mpmath as mp

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SG = ROOT / 'research' / 'SGCounter'
sys.path.insert(0, str(SG))
import check_reciprocal_prime_step as historical
OPS = Counter()
RAILS = (1, 5, 7, 11)
ANCHORS = (720, 5040, 2310, 30030)


def b_pulse_z(n, d):
    return n // d - (n - 1) // d


def shear(n, anchor, d):
    t_wave, r_slot = divmod(n, anchor)
    u_cof, rem = divmod(n, d)
    assert anchor * t_wave + r_slot == d * u_cof + rem == n
    OPS['wave_shear_013'] += 1
    return t_wave, r_slot, u_cof, rem


def prime_alphabet(limit):
    primes = []
    for n in range(2, limit + 1):
        for d in primes:
            if d * d > n:
                break
            OPS['b_pulse_z'] += 1
            if b_pulse_z(n, d):
                break
        else:
            primes.append(n)
            continue
        if d * d > n:
            primes.append(n)
    return primes


def factor_row(n, primes):
    left = n
    out = []
    for p in primes:
        if p * p > left:
            break
        e = 0
        while b_pulse_z(left, p):
            left //= p
            e += 1
        if e:
            out.append((p, e))
    if left > 1:
        out.append((left, 1))
    return out


def ceilroot4(n):
    a = isqrt(isqrt(n))
    return a + int(a**4 < n)


def physical_population(limit):
    small = prime_alphabet(isqrt(limit))
    rows = [(1, 1, 1)]
    primes = []
    for n in range(2, limit + 1):
        factors = factor_row(n, small)
        g = factors[-1][0]
        if g == n:
            primes.append(n)
        if all(e == 1 for _, e in factors):
            _, _, _, rem = shear(n, 720, g)
            assert rem == 0
            rows.append((n, (-1)**len(factors), g))
    return np.array(rows,dtype=np.int64).T, np.array(primes,dtype=np.int64)


def ladder_cap(k,V):
    # Match 8*m^3 on 420*m^4. Round upwards and include a full moving band.
    a = ceilroot4((8**4*k**3 + 420**3-1)//420**3)
    return max(2*V,a)


def minimal_moments(k,V):
    h = 0
    while True:
        err = Fraction(comb(k,h), (2*h+1)*V**(2*h+1))
        if err**4 * k**3 <= 1:
            return h,str(err)
        h += 1


def complex_pair(a):
    return [float(a.real),float(a.imag)]


def prefix_mass(owner, weights, cuts):
    # One bin per greatest prime already decoded on its physical address.
    by_owner = np.bincount(owner,weights,minlength=int(cuts[-1])+1)
    return np.cumsum(by_owner)[cuts]


def s_operators(primes, cuts, data, physical_all):
    s_grid = [0.75,0.875,0.5+6.02095j,0.5+14.134725j]
    ind = np.searchsorted(primes,cuts,side='right')
    n,sgn,g = data
    allrows = []
    for s in s_grid:
        u = np.exp(-s*np.log(primes))
        euler_log = np.concatenate(([0.], np.cumsum(np.log1p(-u))))
        raw = np.exp(euler_log[ind])
        drift = np.concatenate(([0.],np.cumsum(u)))[ind]
        binary = 1-2**(1-s)
        finite_terms = sgn*np.exp(-s*np.log(n))
        tail_models = []
        for A in ANCHORS:
            rho = density(A)
            val = np.where(n<A,finite_terms,finite_terms/rho)
            tail_models.append(prefix_mass(g,val.real,cuts) + 1j*prefix_mass(g,val.imag,cuts))
        rows=[]
        for j,P in enumerate(cuts):
            vals=[raw[j],raw[j]/binary,raw[j]*binary,np.exp(euler_log[ind[j]]+drift[j])]
            vals.extend(v[j] for v in tail_models)
            rows.append([complex_pair(x) for x in vals])
        target = 1/mp.altzeta(s)
        # The full anchored product is E/rho + (1-1/rho)*the full physical prefix.
        un,us,ug=physical_all
        for j,A in enumerate(ANCHORS):
            mask=un<A
            terms=us[mask]*np.exp(-s*np.log(un[mask]))
            pref=prefix_mass(ug[mask],terms.real,cuts)+1j*prefix_mass(ug[mask],terms.imag,cuts)
            full=raw/density(A)+(1-1/density(A))*pref
            for row,val in zip(rows,full):
                row.append(complex_pair(val))
        allrows.append({'s':complex_pair(s),'one_over_eta':complex_pair(target),'rows':rows})
    return allrows


@cache
def density(A):
    primes=prime_alphabet(isqrt(A)+1)
    sources=[p for p,e in factor_row(A,primes)]
    hits=sum(all(not b_pulse_z(n,p) for p in sources) for n in range(1,A))
    phi=prod(Fraction(p-1,p) for p in sources)
    assert phi*A == hits
    return float(phi)


def moment_receipt(k,V,rows):
    h,bound=minimal_moments(k,V)
    # 384-bit integer bounds on inverse zeta moments, including physical clipping.
    sm=prime_alphabet(isqrt(V)+1)
    signed=0
    for n,sgn,g in zip(*rows):
        if n>V:
            break
        signed+=int(sgn)
    lo,hi=historical.corrected_interval(k,V,h,sm)
    return {'h':h,'error_bound':bound,'complete_prefix_M':signed,
            'A_V_h_enclosure_of_c_k':[str(Fraction(lo,historical.UNIT)),str(Fraction(hi,historical.UNIT))]}


def track(name,k,T,data,all_primes,m=None):
    V=isqrt(4*k-1)+1
    n,sgn,g=(v[data[0]<=T] for v in data)
    ps=all_primes[all_primes<=max(T,V)]
    # Retain every prime frontier even when an early T clips a prescribed frontier.
    cuts=np.unique(np.r_[1,ps,V,T])
    def mass(address):
        out=np.zeros(len(address))
        active=address>1
        inv=1.0/address[active].astype(float)**2
        out[active]=inv*np.exp(k*np.log1p(-inv))
        return out
    atom=mass(n)*sgn
    raw=prefix_mass(g,atom,cuts)
    dyad=2
    m1_inv=raw.copy()
    m1_fwd=raw.copy()
    while dyad<=T:
        ok=n<=T//dyad
        added=prefix_mass(g[ok],dyad*sgn[ok]*mass(n[ok]*dyad),cuts)
        m1_inv+=added
        if dyad==2:
            m1_fwd-=added
        dyad*=2
    p=ps[ps<=T]
    prime_weights=mass(p)
    later = np.r_[np.cumsum(prime_weights[::-1])[::-1],0.][np.searchsorted(p,cuts,side='right')]
    norm_prime=raw-later
    anchors=[]
    for A in ANCHORS:
        wave,slot=np.divmod(n,A)
        cof,rem=np.divmod(n,g)
        assert np.all(A*wave+slot==g*cof+rem) and np.all(rem==0)
        OPS['anchored_013_addresses']+=len(n)
        frozen=prefix_mass(g,np.where(wave==0,atom,0.),cuts)
        tail=prefix_mass(g,np.where(wave>=1,atom,0.),cuts)
        assert np.allclose(raw,frozen+tail,rtol=1e-9,atol=2e-17)
        # The phase checksum includes every physical wave index and its original slot.
        anchors.append((frozen,tail,frozen+tail/density(A),
                        int(np.sum((wave+1)*(slot+1)*(sgn)))))
    band=(n>math.sqrt(k/math.log(k))) & (n<=isqrt(4*k))
    scaled=k**.75
    rail_cols=[]
    # Directed integer rail enclosures at the two designated physical frontiers, plus
    # their exact signed counts. Floor/ceil powers avoid huge rational exponents.
    lane_receipts=[]
    for frontier in (V,T):
        buckets=[[0,0,0] for _ in range(5)]
        for addr,sign,owner in zip(n[band],sgn[band],g[band]):
            if owner>frontier:
                continue
            addr=int(addr)
            l,u=historical.weight_interval(addr,k)
            j=RAILS.index(addr%12) if addr%12 in RAILS else 4
            v=buckets[j]
            v[0]+=int(sign)
            v[1]+=l if sign>0 else -u
            v[2]+=u if sign>0 else -l
        lane_receipts.append([frontier,buckets])
    # The nonunit component includes every address on the 2/3 channels.
    lanes=np.remainder(n,12)
    unit=np.isin(lanes,RAILS)
    for r in RAILS:
        rail_cols.append(prefix_mass(g,np.where(band&(lanes==r),atom,0.),cuts))
    rail_cols.append(prefix_mass(g,np.where(band&~unit,atom,0.),cuts))
    rail_cols.append(prefix_mass(g,np.where(band,atom,0.),cuts))
    assert np.allclose(sum(rail_cols[:5]),rail_cols[5],rtol=1e-8,atol=2e-17)
    selected = sorted({1,T,V,max(1,V//2),V*2,24,30,120,210,720,2310,5040,30030,40320}&set(range(1,max(T,V)+1)))
    sample_indexes=sorted({int(np.searchsorted(cuts,p,side='right')-1) for p in selected})
    # Four rail variance uses signed mass scaled by k^(3/4), denominator 4.
    var=np.var(np.array(rail_cols[:4])*scaled,axis=0)
    cols=[raw,m1_inv,m1_fwd,later,norm_prime]+[u for ent in anchors for u in ent[:3]]+rail_cols+[var]
    matrix=np.column_stack(cols)
    headers=['raw','M1_inverse_eta','M1_forward_binary','B_P_to_T','M2_clip']
    for A in ANCHORS:
        headers.extend([f'prefix_{A}',f'tail_{A}',f'M3_{A}'])
    headers.extend(['R1','R5','R7','R11','nonunit','band_total','band_unit_variance_scaled'])
    ix=int(np.searchsorted(cuts,V))
    moment=moment_receipt(k,V,data)
    # Infinite B_P is also enclosed: all omitted primes have total <=1/T.
    # Sharpen the common missing tail using prime zeta at 2 and the next Taylor term.
    finite2=mp.fsum(1/mp.mpf(int(q))**2 for q in p)
    finite4=mp.fsum(1/mp.mpf(int(q))**4 for q in p)
    missing2=mp.primezeta(2)-finite2
    missing4=mp.primezeta(4)-finite4
    tail_bounds=[float(max(0,missing2-k*missing4)),float(missing2)]
    # Approximate evaluation of the infinite tail, with analytic truncation error.
    h=18 if T<=128 else 10 if T<=1024 else 5
    correction=mp.mpf(0)
    for j in range(h+1):
        exp=2*j+2
        remaining=mp.primezeta(exp)-mp.fsum(1/mp.mpf(int(q))**exp for q in p)
        if j<h:
            correction+=(-1)**j*comb(k,j)*remaining
        else:
            tail_bounds_fine=[float(correction-comb(k,j)*remaining),float(correction+comb(k,j)*remaining)]
    # If P>T, subtract the extra sampled primes in (T,P] from the post-T tail.
    extras=ps[ps>T]
    extra_sums=np.r_[0.,np.cumsum(mass(extras))][np.searchsorted(extras,cuts,side='right')]
    m2inf=norm_prime-(tail_bounds_fine[0]+tail_bounds_fine[1])/2+extra_sums
    matrix=np.column_stack((matrix,m2inf))
    headers.append('M2_infinite_mid')
    complete=int(np.searchsorted(cuts,T))
    assert cuts[complete]==T
    v_anchor=[]
    physical_waves=[]
    for i,A in enumerate(ANCHORS):
        f,t,corrected,_=anchors[i]
        wave,slot=np.divmod(n,A)
        exact=np.column_stack([wave,slot,g,n//g,sgn]).astype('<i8')
        records=[]
        for frontier in (V,T):
            mask=g<=frontier
            signs=np.bincount(wave[mask],weights=sgn[mask]).astype(np.int64)
            masses=np.bincount(wave[mask],weights=atom[mask])
            assert abs(math.fsum(masses)-raw[np.searchsorted(cuts,frontier)])<2e-15
            records.append([frontier,signs.tolist(),masses.tolist()])
        physical_waves.append({'A':A,'phase_sha256':hashlib.sha256(exact.tobytes()).hexdigest(),'waves':records})
        v_anchor.append({'A':A,'density':density(A),'physical_phase_checksum':anchors[i][3],
                         'prefix_over_tail_at_V':None if t[ix]==0 else float(f[ix]/t[ix]),
                         'prefix_over_tail_at_T':None if t[complete]==0 else float(f[complete]/t[complete])})
    gates={}
    for i,key in enumerate(headers):
        if key in ('raw','M1_inverse_eta','M1_forward_binary','M2_clip') or key.startswith('M3_'):
            z=abs(matrix[:,i])*scaled
            gates[key]={'scaled_at_V':float(z[ix]),'signed_at_V':float(matrix[ix,i]),'scaled_max':float(max(z)),
                        'frontiers_le_unit':int(sum(z<=1)),'num_frontiers':len(cuts)}
    # Prefix tables retain dyadic parity and every upper-tail prime on its physical wave.
    prefix_profiles=[]
    for A in ANCHORS:
        inner=min(A-1,T)
        inds=np.where(cuts<=inner)[0].tolist()
        end=int(np.searchsorted(cuts,inner,side='right')-1)
        if end not in inds:
            inds.append(end)
        c=cuts[inds]
        mask=n<=inner
        pa=prefix_mass(g[mask],atom[mask],c)
        parities=[prefix_mass(g[mask],np.where((n[mask]%2)==j,atom[mask],0.),c) for j in (0,1)]
        inv=pa.copy()
        fwd=pa.copy()
        dyad=2
        while dyad<=inner:
            active=n<=inner//dyad
            inc=prefix_mass(g[active],dyad*sgn[active]*mass(dyad*n[active]),c)
            inv+=inc
            if dyad==2:
                fwd-=inc
            dyad*=2
        inside=p[p<=inner]
        neg=np.r_[np.cumsum(mass(inside)[::-1])[::-1],0.][np.searchsorted(inside,c,side='right')]
        prefix_profiles.append({'A':A,'P':c.tolist(),'columns':['raw_even','raw_odd','M1_inverse','M1_forward','M2_clip'],
                                'values':np.column_stack([*parities,inv,fwd,pa-neg]).tolist()})
    for key,vals in [('M2_infinite',m2inf)]:
        z=abs(vals)*scaled
        gates[key]={'signed_at_V':float(vals[ix]),'scaled_at_V':float(z[ix]),'scaled_max':float(max(z)),
                    'frontiers_le_unit':int(sum(z<=1)),'num_frontiers':len(cuts)}
    half_width=scaled*(tail_bounds_fine[1]-tail_bounds_fine[0])/2
    # Allow for the double-precision physical sum as well as the Taylor truncation.
    radius=max(0.,half_width)+2e-9
    abs_mid=abs(m2inf)*scaled
    gates['M2_infinite']['threshold_interval_counts']={'below':int(sum(abs_mid+radius<1)),
        'above':int(sum(abs_mid-radius>1)),'straddling':int(sum(abs(abs_mid-1)<=radius)),'radius_scaled':radius}
    for key,metrics in gates.items():
        if key=='M2_infinite':
            vals=m2inf
        else:
            vals=matrix[:,headers.index(key)]
        metrics['scaled_stage_minus_own_final_at_V']=float((vals[ix]-vals[complete])*scaled)
        metrics['scaled_max_abs_stage_minus_own_final']=float(max(abs(vals-vals[complete]))*scaled)
    # A finite lower bound on C_T - (C_V - B_{V,T}) uses only source counts.
    stop=min(2*V,T//2)
    qq=p[(p>V)&(p<=stop)]
    lower=Fraction(11*len(qq),320*stop**2) if len(qq) else Fraction(0)
    shortfall=float(raw[complete]-norm_prime[ix])
    assert shortfall+2e-16>=float(lower)
    return {'physical_waves':physical_waves,'M2_descendant_witness':{'p_count':len(qq),'stop':stop,'exact_lower':str(lower),
            'observed_shortfall':shortfall},'prefix_bisections':prefix_profiles,'band_384bit_intervals':lane_receipts,'track':name,'k':k,'T':T,'V':V,'m':m,'h':moment,'anchor_readout':v_anchor,
            'columns':headers,'P':cuts.tolist(),'values':matrix.tolist(),'s':s_operators(ps,cuts,(n,sgn,g),data),
            's_columns':['E_P','E_P/binary','E_P*binary','E_P*exp(drift)']+[f'M3_clipped_{a}' for a in ANCHORS]+[f'M3_full_{a}' for a in ANCHORS],
            'B_infty_extra_after_T':tail_bounds,'B_infty_extra_after_T_refined':tail_bounds_fine,
            'selected_indices':sample_indexes,'gates':gates,'variance_at_V':float(var[ix])}


def run_a():
    mp.mp.dps=75
    configs=[]
    for m in [2,4,8,12,16,24]:
        configs.append((f'quartic-{m}',420*m**4,8*m**3,m))
    for family,items in [('factorial',[24,120,720,5040,40320]),('primorial',[30,210,2310,30030])]:
        for P in items:
            k=P**2//4
            configs.append((f'{family}-{P}',k,ladder_cap(k,P),None))
    data,primes=physical_population(max(r[2] for r in configs))
    tracks=[track(name,k,T,data,primes,m) for name,k,T,m in configs]
    return {'tracks':tracks}


# B. Prime-adjoining operators and species valuation layers.
MODE_WEIGHTS={'e1':(1,-1),'e2':(1,-2,1),'e3':(1,-3,3,-1),
              'species':(1,-2,2,-2,1),'marker0':(1,-1,0),'marker1':(1,0,-1)}
def divisor_catalog(primes,coeff,cap=None):
    terms=[(1,1)]
    for p in primes:
        terms=[(d*p**j,a*b) for d,a in terms for j,b in enumerate(coeff)
               if b and (cap is None or d*p**j<=cap)]
    return terms


def reciprocal(terms,k,h,cap):
    total=Fraction(0)
    for d,a in terms:
        if d<=cap:
            z=Fraction(1,d**h)
            total+=a*z*(1-z)**k
    return total


def gamma_base(r):
    x=mp.pi*r
    return (x/mp.tanh(x)-1)/2


def rung_bench():
    alph=[2,3,5,7,11]
    rows=[]
    for name,coeff in MODE_WEIGHTS.items():
        for i,p in enumerate(alph):
            old=divisor_catalog(alph[:i],coeff)
            new=divisor_catalog(alph[:i+1],coeff)
            W=prod(alph[:i+1])
            maximum=max(d for d,a in new)
            independent=defaultdict(int)
            for d,a in old:
                for j,b in enumerate(coeff):
                    independent[d*p**j]+=a*b
            assert sorted((d,a) for d,a in independent.items() if a)==sorted(new)
            R=mp.mpf(3)/2
            direct=sum(a*gamma_base(R/d) for d,a in new)
            step=sum(b*a*gamma_base(R/(p**j*d)) for j,b in enumerate(coeff) for d,a in old)
            assert abs(direct-step)<mp.mpf('1e-67')
            facts=[]
            for power in (2,3):
                @cache
                def before(k,cap):
                    return reciprocal(old,k,power,cap)
                for clip in sorted(set([0,p-1,p,W,maximum])):
                    for k in (0,1,3,6):
                        result=reciprocal(new,k,power,clip)
                        rec=Fraction(0)
                        for j,b in enumerate(coeff):
                            if b:
                                v=Fraction(1,p**(j*power))
                                rec+=b*v*sum(comb(k,l)*v**l*(1-v)**(k-l)*before(l,clip//(p**j)) for l in range(k+1))
                        assert result==rec
                        facts.append([power,clip,k,str(result),int(result>before(k,clip))-int(result<before(k,clip))])
            # Unlike the local cumulative orders, D is a reciprocal moment.
            le=prod(sum(Fraction(a,p0**(2*j)) for j,a in enumerate(coeff)) for p0 in alph[:i+1])
            exact_d=None
            if name in ('e1','e2','e3'):
                e=int(name[1])
                exact_d=mp.zeta(2)*mp.mpf(le.numerator)/le.denominator-mp.zeta(2)**(1-e)
            rows.append({'mode':name,'W':W,'p':p,'step_tests':facts,'gamma_trace':mp.nstr(direct,32),
                         'gamma_adjoin_abs_error':mp.nstr(abs(direct-step),5),'D2':None if exact_d is None else mp.nstr(exact_d,28)})
    return rows


def bounded_coeff(factors,weights,cut):
    terms=[(1,1)]
    for p,e in factors:
        opts=[(p**j,b) for j,b in enumerate(weights[:e+1]) if b]
        terms=[(d*t,a*b) for d,a in terms for t,b in opts if d*t<=cut]
    return sum(a for d,a in terms)


def ranks_at(A,D,primes):
    y=isqrt(4*A)
    sm=[p for p in primes if p<=y]
    th=max(1,A.bit_length()-1)**6
    out={}
    terms=divisor_catalog(sm,MODE_WEIGHTS['e1'],2*y)
    # Independently recover the first historical crossing on these exact divisor rows.
    by_d=dict(terms)
    cur=Fraction(0)
    border=1/(mp.log(A)+mp.mpf(10)/3*mp.log(2)-mp.mpf(3)/2)
    for k in range(1,2*y+1):
        cur+=Fraction(by_d.get(k,0),k)
        if k>=y and mp.mpf(cur.numerator)/cur.denominator>=border:
            break
    assert k==D
    groups={name:defaultdict(lambda:[0,0,0,0.,0,0,0,0.,0,0]) for name in ('e1','e2','e3')}
    shape=[0,0]
    for n in range(A+1,4*A):
        fac=factor_row(n,sm)
        eligible=[(p,v) for p,v in fac if p<=y]
        rank=len(fac)
        rad=prod(p for p,v in eligible)
        if rad==n and rank in (3,5):
            from itertools import combinations
            layer=(rank-1)//2
            pp=[q for q,e in eligible]
            if max(prod(v) for v in combinations(pp,layer))<=D<min(prod(v) for v in combinations(pp,layer+1)):
                shape[0 if rank==3 else 1]+=1
        group='B' if rank<=3 or n//rad>th else 'C'
        prime=int(len(fac)==1 and fac[0]==(n,1))
        if eligible:
            shear(n,A,eligible[0][0])
        weight=min(2*(n-A),4*A-n)*math.log(n)
        for mode,dct in groups.items():
            weights=MODE_WEIGHTS[mode]
            head=bounded_coeff(eligible,weights,D)
            full=prod(sum(weights[:v+1]) for _,v in eligible)
            gap=full-head
            physical=prime-head
            if mode=='e1':
                assert gap==physical
            for key in [str(rank),group]:
                row=dct[key]
                row[0]+=1
                row[1]+=gap
                row[2]+=int(gap!=0)
                row[3]+=gap*weight
                row[4]+=int(gap==2)
                row[5]+=int(gap==-6)
                row[6]+=physical
                row[7]+=physical*weight
                row[8]+=int(gap>0)
                row[9]+=int(gap<0)
    for mode in groups:
        for key in ('3','4','5','6','B','C'):
            groups[mode][key]
        out[mode]=dict(groups[mode])
    return {'A':A,'D':D,'ranks':out,'squarefree_rank_3_5_shapes':shape}


def b_lanes():
    rows=[]
    for W in [2,6,30,210,2310,900,518400,27000]:
        fs=factor_row(W,prime_alphabet(isqrt(W)+1))
        # Enumerate modulo the physical anchor, with its full phase and four residue lanes.
        unit=[n for n in range(1,W) if all(not b_pulse_z(n,q) for q,e in fs)]
        squares={shear(n*n,W,n)[1] for n in unit}
        cubes={shear(n*n*n,W,n)[1] for n in unit}
        def on_rails(seq):
            cnt=Counter(x%12 for x in seq)
            return [cnt[r] for r in RAILS]+[sum(cnt[r] for r in cnt if r not in RAILS)]
        if all(e==1 for _,e in fs):
            assert len(squares)*2**(len(fs)-1)==len(unit)
            assert len(cubes)*prod(3 if (q-1)%3==0 else 1 for q,e in fs)==len(unit)
        ker2=prod((1 if e==1 else 2 if e==2 else 4) if p==2 else 2 for p,e in fs)
        ker3=prod(3 if ((p-1)*p**(e-1))%3==0 else 1 for p,e in fs)
        assert len(squares)*ker2==len(unit) and len(cubes)*ker3==len(unit)
        rows.append([W,len(unit),len(squares),len(cubes),on_rails(unit),on_rails(squares),on_rails(cubes)])
    return rows


def b_horizons():
    anchors=(900,518400,27000)
    small=prime_alphabet(900)
    records=[]
    for m in (2,4,8,12):
        k=420*m**4
        T=8*m**3
        V=isqrt(4*k-1)+1
        for W in (2,6,30,210,2310):
            ps=[p for p,e in factor_row(W,small)]
            for anchor in anchors:
                for mode,weights in MODE_WEIGHTS.items():
                    if mode.startswith('marker'):
                        continue
                    terms=divisor_catalog(ps,weights,T)
                    by_power=[]
                    for h in (2,3):
                        rail=[0.]*5
                        halves=[0.,0.]
                        for d,a in terms:
                            wave,slot,u,rem=shear(d,anchor,ps[-1])
                            val=0. if d==1 else a/d**h*math.exp(k*math.log1p(-1/d**h))
                            residue=d%12
                            rail[RAILS.index(residue) if residue in RAILS else 4]+=val
                            halves[int(wave!=0)]+=val
                        by_power.append([h,math.fsum(rail),rail,halves])
                    records.append([m,k,T,V,W,anchor,mode,by_power])
    return records


def b_forced():
    # Clipped prime steps: isolate the prime itself and compute all its admitted descendants.
    rows=[]
    for m in (2,4,8,12):
        T,k=8*m**3,420*m**4
        ps=prime_alphabet(T)
        by_mode={}
        for mode in ('e1','e2','e3','species'):
            coeff=MODE_WEIGHTS[mode]
            for h in (2,3):
                steps=defaultdict(float)
                for n in range(2,T+1):
                    fs=factor_row(n,ps)
                    a=prod(coeff[v] if v<len(coeff) else 0 for _,v in fs)
                    if a:
                        steps[fs[-1][0]]+=a/n**h*math.exp(k*math.log1p(-1/n**h))
                sel=[(p,steps[p]*p**h) for p in ps if p**h>=4*k]
                by_mode[f'{mode}/inv{h}']={'steps':[[p,v] for p,v in sel],
                    'all_negative':all(v<0 for _,v in sel) if sel else None,
                    'tested_count':len(sel),'last_nonnegative_p':max((p for p,s in steps.items() if s>=0),default=None)}
        rows.append({'m':m,'rows':by_mode})
    return rows


def run_b():
    mp.mp.dps=76
    anchors=[]
    for N in (2,3,5,7,11):
        W=prod(prime_alphabet(N))
        F=factorial(N)
        anchors.append([N,W,F,math.lcm(F,W**2),math.lcm(F,W**3)])
    # Store valuation selectors independently of the signed projection.
    depth=[{'valuation':v,'one_hot':[int(v==j) for j in range(4)],'orders':
            {m:sum(w[:v+1]) for m,w in MODE_WEIGHTS.items()}} for v in range(6)]
    gamma_horizons=[]
    for m in (2,4,8,12):
        rad=(mp.gamma(m+mp.mpf(1)/2)/mp.gamma(m))**4
        for W in (2,6,30,210,2310):
            ps=[p for p,_ in factor_row(W,[2,3,5,7,11])]
            for name in ('e1','e2','e3','species'):
                vals=divisor_catalog(ps,MODE_WEIGHTS[name])
                base={d:a*gamma_base(rad/d) for d,a in vals}
                for A in (900,518400,27000):
                    pre=mp.fsum(x for d,x in base.items() if d<A)
                    tail=mp.fsum(x for d,x in base.items() if d>=A)
                    gamma_horizons.append([m,W,A,name,mp.nstr(rad,24),mp.nstr(pre,26),mp.nstr(tail,26)])
    return {'gamma_horizons':gamma_horizons,'recurrences':rung_bench(),'anchors':anchors,'lanes':b_lanes(),'horizons':b_horizons(),
            'depth':depth,'forced':b_forced(),'rank_balance':[ranks_at(a,d,prime_alphabet(isqrt(4*a)+1))
            for a,d in [(420,65),(6720,303),(34020,635)]]}


# C. Integer WaveSum and a real-only rational cubic solver.
def T(n):
    return sum(range(1,n+1))


def S(a,b):
    return sum(range(a,b+1))


def sHat(a,b):
    return (b-a+1)*(a+b)


def wave_identities():
    from itertools import combinations
    counts=Counter()
    for x in range(1,501):
        for d in (2,3,4,5):
            top=x**(d-1)
            assert S(top-(x-1),top)+T(x-1)==x**d
            counts['all_power']+=1
        assert x*x==2*T(x-1)+x
        assert x**3==T(x)**2-T(x-1)**2==2*S(T(x-1),T(x)-1)+x
        assert x**3==(x-1)*x*(x+1)+x
        counts['mirror_Korial_square']+=1
        for b,c,d in [(0,0,0),(-3,4,-7),(2,-5,3),(x-2,1-x,x+1)]:
            assert x**3+b*x*x+c*x+d==2*S(T(x-1),T(x)-1)+2*b*S(1,x-1)+(1+b+c)*x+d
            counts['symbolic_cubic_samples']+=1
    buckets=defaultdict(list)
    for p,q in combinations(prime_alphabet(500)[1:],2):
        M,r=(q+p)//2,(q-p)//2
        assert p*q==M*M-r*r==2*S(r,M-1)+M-r
        assert 2*S(r,M-1)==sHat(r,M-1)
        shear(p*q,720,p)
        counts['rectangles']+=1
        buckets[M].append((r,p*q))
    for pairs in buckets.values():
        for (r1,n1),(r2,n2) in combinations(sorted(pairs),2):
            assert n1-n2==2*S(r1,r2-1)+(r2-r1)
            counts['same_midpoint_differences']+=1
    return dict(counts)


def outward(lo,hi,places):
    base=10**places
    return (Fraction((lo*base).__floor__(),base),Fraction((hi*base).__ceil__(),base))


def show_interval(interval):
    return list(map(str,interval))


def integer_fingerprint(value):
    def encode(z):
        return ('-' if z<0 else '+').encode()+abs(z).to_bytes(max(1,(abs(z).bit_length()+7)//8),'big')
    return hashlib.sha256(encode(value.numerator)+b'/'+encode(value.denominator)).hexdigest()


def hypergeom_partial(t,c,N):
    # Binary splitting of exact rational term ratios. The leaf sums its initial term.
    ratio=c*t*t
    def split(a,b):
        if b-a==1:
            u=3*(3*a+1)*(3*a+2)*ratio.numerator
            v=(2*a+2)*(2*a+3)*ratio.denominator
            return u,v,v
        mid=(a+b)//2
        u,v,s=split(a,mid)
        w,x,y=split(mid,b)
        return u*w,v*x,s*x+u*y
    u,v,sum_num=split(0,N+1)
    return t*Fraction(sum_num,v),abs(t)*Fraction(u,v)


def bisect_poly(poly,lo,hi,places):
    left=poly(lo)
    right=poly(hi)
    if not left:
        return lo,lo
    if not right:
        return hi,hi
    assert left*right<0
    while (hi-lo)*10**places>1:
        mid=(lo+hi)/2
        z=poly(mid)
        if not z:
            return mid,mid
        if (z>0)==(left>0):
            lo=mid
        else:
            hi=mid
    return outward(lo,hi,places)


def cubic_case(label,p,q,offset=Fraction(0),coeff_intervals=None):
    t,c=-q/p,-1/p
    rho=27*c*t*t/4
    assert 0<=rho<1
    poly=lambda x:(x*x+p)*x+q
    # Choose N by the exact next-term bound / (1-rho), checked below.
    # Directed decimal interval recurrence avoids constructing a giant Fraction every step.
    unit=10**115
    term=(abs(t)*unit).__ceil__()
    N=0
    while True:
        ratio=Fraction(3*(3*N+1)*(3*N+2),(2*N+2)*(2*N+3))*c*t*t
        term=(term*ratio).__ceil__()
        if Fraction(term,unit)<(1-rho)/10**86:
            break
        N+=1
    exact,next_abs=hypergeom_partial(t,c,N)
    tail=next_abs/(1-rho)
    assert tail<Fraction(1,10**85)
    # Round a partial sum first, then evaluate the cubic residual at that rational address.
    elo,ehi=outward(exact,exact,90)
    extra=outward(tail,tail,90)[1]
    root=outward(elo-(extra if t<0 else 0),ehi+(extra if t>=0 else 0),80)
    x=sum(root)/2
    residual=abs(poly(x))
    assert residual<Fraction(1,10**50)
    disc_lo=-4*p-3*max(abs(u) for u in root)**2
    disc_hi=-4*p-3*(0 if root[0]<=0<=root[1] else min(abs(u) for u in root))**2
    assert disc_lo>0
    # Divide out the central root; evaluate the quadratic at its rational midpoint.
    # Endpoints of each resulting bracket are then verified in the original cubic.
    limit=Fraction(2+abs(p).__ceil__()+abs(q).__ceil__())
    quad=lambda v:v*v+x*v+x*x+p
    left=bisect_poly(quad,-limit,-x/2,70)
    right=bisect_poly(quad,-x/2,limit,70)
    eps=Fraction(1,10**69)
    brackets=[(left[0]-eps,left[1]+eps),(root[0]-eps,root[1]+eps),(right[0]-eps,right[1]+eps)]
    assert brackets[0][1]<brackets[1][0]<brackets[1][1]<brackets[2][0]
    assert all(poly(lo)*poly(hi)<0 for lo,hi in brackets)
    # Independent real Chebyshev isolations: scale squared is -4p/3.
    slo,shi=bisect_poly(lambda z:3*z*z+4*p,Fraction(0),limit,85)
    scale=(slo+shi)/2
    def cheb(v):
        w=v/scale
        return scale**3*(4*w**3-3*w)/4+q
    assert all(cheb(lo)*cheb(hi)<0 for lo,hi in brackets)
    original=[(lo-offset,hi-offset) for lo,hi in brackets]
    if coeff_intervals:
        def poly_interval(v):
            ends=[(min(l*v**i,h*v**i),max(l*v**i,h*v**i)) for i,(l,h) in enumerate(coeff_intervals)]
            return sum(z[0] for z in ends),sum(z[1] for z in ends)
        for lo,hi in original:
            a,b=poly_interval(lo),poly_interval(hi)
            assert a[1]<0<b[0] or b[1]<0<a[0]
    a=3*offset
    b=p+a*a/3
    d=q-a**3*2/27+a*b/3
    return {'name':label,'p':str(p),'q':str(q),'rho':str(rho),'N':N,'S_N_hash':integer_fingerprint(exact),
            'S_N_bracket':show_interval((elo,ehi)),'tail_upper':str(extra),'abs_cubic_residual_upper':str(outward(residual,residual,75)[1]),
            'Delta2_bracket':show_interval(outward(disc_lo,disc_hi,70)),
            'roots_original':list(map(show_interval,original)),'roots_depressed':list(map(show_interval,brackets)),
            'Jensen_interval_signs_checked':bool(coeff_intervals),'chebyshev_three_sign_changes':True,
            'operational_coefficients':[str(v) for v in (2,2*a,1+a+b,d)],
            'korial_coefficients':[str(v) for v in (1,a,1+b,d)]}


def run_c():
    counts=wave_identities()
    main=[]
    for p,q in [(-3,1),(-3,-1),(-6,2),(-9,3),(-12,1),(-3,Fraction(199,100)),(-7,6),(-13,12),(-21,20),(-19,30)]:
        main.append(cubic_case(f'x^3 + ({p})x + ({q})',Fraction(p),Fraction(q)))
    source=next((ROOT/'research').glob('Run16B_C2Flexp*/receipt*.json'))
    data=json.loads(source.read_bytes())['results']['A']['families']
    grid=[]
    def multiply_intervals(u,v):
        endpoints=[a*b for a in u for b in v]
        return min(endpoints),max(endpoints)
    def positive_ratio(u,v):
        assert v[0]>0
        return multiply_intervals(u,(1/v[1],1/v[0]))
    def subtract(u,v):
        return u[0]-v[1],u[1]-v[0]
    for fam in data:
        co=[]
        for j,(lo,hi) in enumerate(fam['true_moment_certificate']['raw_even_moment_intervals'][:14]):
            z=Fraction(factorial(j),factorial(2*j))
            co.append((Fraction(lo)*z,Fraction(hi)*z))
        for n in range(11):
            intervals=[(comb(3,i)*lo,comb(3,i)*hi) for i,(lo,hi) in enumerate(co[n:n+4])]
            vec=[(lo+hi)/2 for lo,hi in intervals]
            d,b,a=[v/vec[3] for v in vec[:3]]
            p=b-a*a/3
            q=2*a**3/27-a*b/3+d
            row=cubic_case(f"{fam['family']}/n={n}",p,q,a/3,intervals)
            # Propagate both endpoints from the source through depression/discriminant.
            di,bi,ai=[positive_ratio(v,intervals[3]) for v in intervals[:3]]
            ai2=multiply_intervals(ai,ai)
            pi=subtract(bi,tuple(x/3 for x in ai2))
            ab=multiply_intervals(ai,bi)
            base=subtract(di,tuple(v/3 for v in ab))
            cube=multiply_intervals(ai2,ai)
            qi=tuple(base[j]+2*cube[j]/27 for j in range(2))
            sq=(0 if qi[0]<=0<=qi[1] else min(v*v for v in qi),max(v*v for v in qi))
            den=(-4*pi[1]**3,-4*pi[0]**3)
            rhoi=positive_ratio(tuple(27*z for z in sq),den)
            assert pi[1]<0 and 0<=rhoi[0]<=rhoi[1]<1
            row['true_rho_bracket']=show_interval(outward(*rhoi,65))
            grid.append(row)
            if n==0 and fam['family'] in ('xi','zeta_Qi'):
                main.append(row)
    # At equality the double root is rational and the geometric remainder denominator vanishes.
    boundary=[]
    for p,q in [(Fraction(-3),Fraction(2)),(Fraction(-3),Fraction(-2))]:
        double=-3*q/(2*p)
        simple=3*q/p
        assert double**3+p*double+q==simple**3+p*simple+q==3*double**2+p==0
        boundary.append([str(p),str(q),str(double),str(simple)])
    return {'boundary_double_simple':boundary,'integers':counts,'primary':main,'C2':grid,'moment_source_sha256':hashlib.sha256(source.read_bytes()).hexdigest()}


def baseline():
    import io
    from contextlib import redirect_stdout
    stream=io.StringIO()
    with redirect_stdout(stream):
        a,b,c=historical.check_updates()
        print(f"{a} rational updates, {b} forced-sign checks, {c} tail comparisons and 9 Euler differences passed.")
        historical.check_clips()
    output=stream.getvalue()
    archived=(SG/'reciprocal_prime_step_receipt.txt').read_bytes()
    assert output.encode()==archived
    return {'sha256':hashlib.sha256(archived).hexdigest(),'text':output}


def compare_tracks(tracks):
    poly=tracks[:6]
    rows=[]
    for a in tracks[6:]:
        b=min(poly,key=lambda v:abs(math.log(v['k']/a['k'])))
        rows.append({'ladder':a['track'],'nearby_quartic':b['track'],'k_ratio':a['k']/b['k'],
                     'h_pair':[a['h']['h'],b['h']['h']],
                     'scaled_band_variance_pair':[a['variance_at_V'],b['variance_at_V']],
                     'comparison_basis':'historical nearest log(k), different physical inputs'})
    return rows


# Factorial-ruler replay. Lean declarations and source digests are recorded by dispatch.
SPECIES = ('UNIT','P_A','P_B','SQ_A','SQ_B','SQ_SQ','C_A','SQ_A_C_A',
           'SQ_B_C_A','C_C','P_SQ','P_C','SQ_C','P_SQ_C')
EYES = ('mobius', 'catalan', 'flexp', 'pexp')


def factorial_chart(x):
    """anchorProcessionChart factorialAnchor x. At x=0 Lean returns flog 0=0."""
    if x == 0:
        return 0, 1, 0
    j, A = 1, 1
    while A*(j+1) <= x:
        j += 1
        A *= j
    return j, A, x-A


def chiral(n):
    return 0 if b_pulse_z(n,2) else (1 if n % 4 == 1 else -1)


def physical_species(factors):
    # PrimeExDefinitions, indexedRSC5Of, then classify5Tuple, for positive n.
    k = j = ell = shared = B = 0
    for _,e in factors:
        cube=min(e%2,e//2)
        linear=e%2-cube
        square=e//2-cube
        assert linear+2*square+3*cube==e
        k+=linear
        j+=int(square>0)
        ell+=cube
        shared+=cube*int(square>0)
        B+=square
    if k==j==ell==0: return 'UNIT'
    if j==ell==0: return 'P_A' if k==1 else 'P_B'
    if k==ell==0: return ('SQ_A' if B==1 else 'SQ_B') if j==1 else 'SQ_SQ'
    if k==0 and j==shared: return ('C_A' if shared==0 else 'SQ_A_C_A' if B==1 else 'SQ_B_C_A') if ell==1 else 'C_C'
    if ell==0: return 'P_SQ'
    if j==shared: return 'P_C'
    return 'SQ_C' if k==0 else 'P_SQ_C'


def ruler_catalog(limit):
    from bisect import bisect_right
    small=prime_alphabet(isqrt(limit)+1)
    primorials=[1]
    for p in small:
        primorials.append(p*primorials[-1])
        if primorials[-1]>limit: break
    rows=[None]
    prime_floors={}
    for n in range(1,limit+1):
        j,A,offset=factorial_chart(n)
        factors=factor_row(n,small)
        g=factors[-1][0] if factors else 1
        t,r,u,rem=shear(n,A,g)
        assert 1<=t<=j and (t-1)*A+r==offset and g*u==n and rem==0
        nt,nr=divmod(-n,A)
        assert (nt,nr)==((-t,0) if r==0 else (-t-1,A-r))
        if g==n and n>1:
            prime_floors[n]=(A,primorials[bisect_right(primorials,n)-1])
        Df=prod(prime_floors[p][0]**e for p,e in factors)
        Dp=prod(prime_floors[p][1]**e for p,e in factors)
        chi=chiral(n)
        assert chi==prod(chiral(p)**e for p,e in factors)
        mu=(-1)**len(factors) if all(e==1 for _,e in factors) else 0
        source_weights=((mu,n*n),(chi,n*n),(chi,Df*Df),(chi,Dp*Dp))
        rows.append((j,A,t,r,g,source_weights,physical_species(factors)))
    OPS['factorial_signed_grid_reconstructions']+=limit
    return rows


def inspect_marks(maximum):
    checks=[]
    j,A=2,2
    while A<=maximum:
        ps=prime_alphabet(j)
        unit=lambda r:all(not b_pulse_z(r,p) for p in ps)
        lanes=Counter()
        parity=[0,0,0]
        for r in range(1,A):
            if not unit(r): continue
            assert unit(A-r) and unit(A+r)
            lanes[str(r%12)]+=1
            if A%4==0:
                assert chiral(A-r)==-chiral(r)
                for i in range(3):
                    parity[i]+=chiral(r)*(2*r-A)**(2*i)
        if A%4==0: assert parity==[0,0,0]
        if A%12==0: assert len({lanes[str(r)] for r in RAILS})==1
        checks.append({'j':j,'A':A,'phi':sum(lanes.values()),'lanes':dict(lanes),
                       'even_centered_moments_0_2_4':parity if A%4==0 else None})
        j+=1
        A*=j
    return checks


def ruler_moment_test(cat,V,T,k):
    # A_{V,h} of SGCounter, with the SAME infinite tail beyond U in both bounds.
    # For h>=1 the signed Taylor remainder has a fixed sign per unit of mu.
    U=max(V,T)
    pairs=[]
    for n in range(V+1,U+1):
        _,A,t,r,_,weights,_=cat[n]
        y=(t+1)*A-r
        if r and n<y<=U and cat[y][0]==cat[n][0] and weights[0][0]*cat[y][5][0][0]==-1:
            pairs.append(y)
    old_h=next(h for h in range(1,k+1) if Fraction(comb(k,h),(2*h+1)*V**(2*h+1))**4*k**3<=1)
    rows=[]
    for h in range(1,old_h+1):
        exponent=2*h+2
        unit=1<<160
        # Upper-bound positive local weights and lower-bound the credit before subtraction.
        unsigned=sum(-(-unit//n**exponent) for n in range(V+1,U+1) if cat[n][5][0][0])
        credit=2*sum(unit//y**exponent for y in pairs)
        beyond=Fraction(1,(2*h+1)*U**(2*h+1))
        raw=Fraction(comb(k,h),(2*h+1)*V**(2*h+1))
        local=comb(k,h)*(Fraction(unsigned,unit)+beyond)
        folded=comb(k,h)*(Fraction(unsigned-credit,unit)+beyond)
        assert 0<=folded<=local
        def passed(b): return b**4*k**3<=1
        rows.append({'h':h,'bounds':[str(z) for z in (raw,local,folded)],
                     'passes':[passed(z) for z in (raw,local,folded)]})
    minima=[next((r['h'] for r in rows if r['passes'][i]),None) for i in range(3)]
    return {'U':U,'opposite_pairs':len(pairs),'orders':minima,'rows':rows}


def kflex_damping(d,k):
    """Twice the operational centered interval sum is korial(d-1,3).
    Compose its normalized value k times by interval multiplication."""
    previous=(d-1)*d//2
    current=previous+d
    block=sHat(previous,current-1)
    assert block==(d-1)*d*(d+1)
    square=d*d
    denominator=square*d
    assert block*square==(square-1)*denominator
    scale=historical.UNIT
    base=(scale*block//denominator,-(-scale*block//denominator))
    power=(scale,scale)
    steps=k
    while steps:
        if steps&1:
            power=historical.multiply(power,base)
        steps//=2
        if steps:
            base=historical.multiply(base,base)
    return power


def sum_kflex_checks():
    # Direct factorial quotient versus independent, incrementally paired MUR product.
    facts=[1]
    for n in range(1,257):
        facts.append(n*facts[-1])
    points=0
    for M in range(1,129):
        pairs=M
        for radius in range(M):
            if radius:
                pairs*=(M-radius)*(M+radius)
            assert pairs*facts[M-radius-1]==facts[M+radius]
            points+=1
    rational=Fraction(1,3)
    term=rational
    partial=term
    first=[str(term)]
    for n in range(39):
        term*=Fraction(3*(3*n+1)*(3*n+2),(2*n+2)*(2*n+3)*27)
        partial+=term
        if len(first)<4: first.append(str(term))
    residual=(partial*partial-3)*partial+1
    assert residual>0 and first==['1/3','1/81','1/729','4/19683']
    return {'all_radii_points':points,'max_midpoint':128,'first_four':first,
            'forty_term_residual':str(residual),'central_sum_40':str(partial),
            'M4_r3_ratio':str(Fraction(facts[7],4*4*4*4*4*4*4)),
            'cardano_delta_x3_minus3x_plus1':str(Fraction(1,4)-1)}


def factorial_track(track,cat):
    from bisect import bisect_left
    k,T,V=track['k'],track['T'],track['V']
    cuts=track['P']
    Ubits=historical.UNIT
    # Each integer is a multiple of 1/UNIT. Outward-rounded endpoints stay integers.
    # Preserve the same dyadic coefficient transform as SGCounter: for x=2^j d
    # it sends the reciprocal coefficient w(d) to w(d)/2^j at the new address.
    def empty_eyes():
        return [[0,0] for _ in EYES]

    anchor=factorial_chart(V)[1]
    ps_anchor=[p for p,e in factor_row(anchor,prime_alphabet(isqrt(anchor)+1))]
    density=prod((Fraction(p-1,p) for p in ps_anchor),start=Fraction(1))
    frozen=defaultdict(empty_eyes)
    dyadic_all=defaultdict(empty_eyes)
    dyadic_first=defaultdict(empty_eyes)
    rail_groups={lim:{name:empty_eyes() for name in ('R1','R5','R7','R11','other')} for lim in ('preceding_wave','current_rung')}
    by_owner=defaultdict(empty_eyes)
    primes_only=defaultdict(lambda:[[0,0] for _ in EYES])
    by_species={s:[[0,0] for _ in EYES] for s in SPECIES}
    by_tile=defaultdict(lambda:[0,0,0,0,0,0,0])
    floor_sums=defaultdict(Fraction)
    prime_signed=Counter()
    old_columns=track['columns']
    iraw=old_columns.index('raw')
    im2=old_columns.index('M2_clip')
    for n in range(1,T+1):
        j,A,t,r,g,weights,species=cat[n]
        # A(1+mantissa) evaluated as integer A + (t-1)A + r. Recover inverse
        # square by cancelling factorial denominators in the original physical kernel.
        physical=A+(t-1)*A+r
        lo,hi=historical.weight_interval(physical,k)
        damp_lo,damp_hi=kflex_damping(physical,k)
        sq=physical*physical
        assert (damp_lo//sq,-(-damp_hi//sq))==(lo,hi)
        OPS['summation_kflex_waveform_equalities']+=1
        scale=2
        while b_pulse_z(n,scale):
            d=n//scale
            grow=cat[d][4]
            for i,(sign,den) in enumerate(cat[d][5]):
                if not sign: continue
                den*=scale
                l,h=damp_lo//den,-(-damp_hi//den)
                if sign<0: l,h=-h,-l
                delta=dyadic_all[grow][i]
                delta[0]+=l
                delta[1]+=h
                if scale==2:
                    delta=dyadic_first[grow][i]
                    delta[0]+=l
                    delta[1]+=h
            scale*=2
        tile=by_tile[j,t]
        tile[0]+=1
        tile[1]+=int(species=='P_A')
        chi=weights[1][0]
        if species=='P_A':
            floor_sums[j]+=Fraction(*weights[2])
            prime_signed[j]+=chi
            if r:
                y=(t+1)*A-r
                if y!=n and t*A<=y<=T and cat[y][0]==j and cat[y][6]=='P_A':
                    if y>n:
                        tile[2]+=1
                        tile[3]+=chiral(y)+chi
                else:
                    tile[4]+=chi
            else:
                tile[4]+=chi
        for i,(sign,den) in enumerate(weights):
            if not sign: continue
            l=damp_lo//den
            h=-(-damp_hi//den)
            if sign<0: l,h=-h,-l
            entry=by_owner[g][i]
            entry[0]+=l
            entry[1]+=h
            if species=='P_A':
                prime_entry=primes_only[g][i]
                prime_entry[0]+=l
                prime_entry[1]+=h
            if n<anchor:
                frozen[g][i][0]+=l
                frozen[g][i][1]+=h
            if n<=V and g<=V:
                rail='R'+str(n%12) if n%12 in RAILS else 'other'
                for name,inside in (('preceding_wave',n>V-anchor),('current_rung',n>=anchor)):
                    if inside:
                        rail_groups[name][rail][i][0]+=l
                        rail_groups[name][rail][i][1]+=h
            by_species[species][i][0]+=l
            by_species[species][i][1]+=h
            if i==2:
                tile[5]+=l
                tile[6]+=h
    for j,v in floor_sums.items():
        assert v==Fraction(prime_signed[j],factorial(j)**2)
        assert prime_signed[j]==sum(r[3]+r[4] for (a,t),r in by_tile.items() if a==j)
    for (j,t),r in by_tile.items():
        if factorial(j)%4==0:
            assert r[3]==0
    total=[[sum(v[i][side] for v in by_owner.values()) for side in (0,1)] for i in range(len(EYES))]
    all_prime=[[sum(v[i][side] for v in primes_only.values()) for side in (0,1)] for i in range(len(EYES))]
    assert total==[[sum(v[i][side] for v in by_species.values()) for side in (0,1)] for i in range(len(EYES))]
    assert total[2]==[sum(r[5] for r in by_tile.values()),sum(r[6] for r in by_tile.values())]
    stage=[[0,0] for _ in EYES]
    pstage=[[0,0] for _ in EYES]
    # Directions come from native signed prime weights; M2 is the admission of
    # missing prime addresses. Negative primes on the Moebius row give raw - B.
    partial=[empty_eyes() for _ in range(3)]
    more={}
    normalizer_maxdiff=0.
    counts=[Counter() for _ in EYES]
    snaps={}
    errors=[0.,0.]
    cut_hash=hashlib.sha256()
    for idx,P in enumerate(cuts):
        for i,name in enumerate(EYES):
            for side in (0,1):
                stage[i][side]+=by_owner.get(P,((0,0),)*4)[i][side]
                pstage[i][side]+=primes_only.get(P,((0,0),)*4)[i][side]
            # Subtraction uses opposite endpoints to preserve a valid enclosure.
            for family,ledger in enumerate((frozen,dyadic_first,dyadic_all)):
                addition=ledger.get(P)
                if addition is not None:
                    partial[family][i][0]+=addition[i][0]
                    partial[family][i][1]+=addition[i][1]
            prefix,od,dy=[v[i] for v in partial]
            direct=stage[i]
            m1_fwd=[direct[0]-od[1],direct[1]-od[0]]
            m1_inv=[direct[l]+dy[l] for l in (0,1)]
            # M3=raw/rho + (1-1/rho)*frozen. Account for subtraction.
            a,b=density.numerator,density.denominator
            m3=[(b*direct[0]-(b-a)*prefix[1])//a,-(-(b*direct[1]-(b-a)*prefix[0])//a)]
            for label,val in (('M1_forward_binary',m1_fwd),('M1_inverse_eta',m1_inv),('M3_factorial',m3)):
                cut_hash.update(f'{label}:{val};'.encode())
                if P in (V,T):
                    more.setdefault(str(P),{}).setdefault(name,{})[label]=val
                if i==0:
                    col='M3_'+str(anchor) if label=='M3_factorial' else label
                    if col in old_columns:
                        diff=abs(sum(val)/(2*Ubits)-track['values'][idx][old_columns.index(col)])
                        assert diff<5e-14
                        normalizer_maxdiff=max(normalizer_maxdiff,diff)
            lower=stage[i][0]+all_prime[i][0]-pstage[i][1]
            upper=stage[i][1]+all_prime[i][1]-pstage[i][0]
            delta=(total[i][0]-upper,total[i][1]-lower)
            counts[i]['positive' if delta[0]>0 else 'negative' if delta[1]<0 else 'contains_zero']+=1
            cut_hash.update(f'{P},{i},{stage[i]},{lower},{upper},{delta}\n'.encode())
            if P in (V,T):
                snaps.setdefault(str(P),{})[name]={'raw':stage[i].copy(),'after_prime_admission':[lower,upper],
                                                   'completed_minus_after':list(delta)}
            if i==0:
                for h,(value,col) in enumerate(((sum(stage[i])/(2*Ubits),iraw),((lower+upper)/(2*Ubits),im2))):
                    errors[h]=max(errors[h],abs(value-track['values'][idx][col]))
    assert max(errors)<5e-14 and stage==total
    rail_variance={}
    for band,groups in rail_groups.items():
        rail_variance[band]={}
        for i,eye in enumerate(EYES):
            mid=[sum(groups['R'+str(z)][i])/(2*Ubits) for z in RAILS]
            mean=math.fsum(mid)/4
            rail_variance[band][eye]=math.fsum((x-mean)**2 for x in mid)*k**1.5/4
    vi=bisect_left(cuts,V)
    assert cuts[vi]==V
    return {'track':track['track'],'V':V,'T':T,'k':k,'scale_chart':list(factorial_chart(V)),
            'order_chart':list(factorial_chart(k)),'frontiers':len(cuts),'exact_frontier_interval_sha256':cut_hash.hexdigest(),
            'forecasts':snaps,'dyadic_and_density':more,'normalizer_maxdiff':normalizer_maxdiff,'frozen_density':str(density),
            'factorial_rail_intervals':rail_groups,'scaled_rail_variance':rail_variance,'completed':dict(zip(EYES,total)),'frontier_signs':dict(zip(EYES,counts)),
            'historical_max_binary64_differences':errors,'tiles':[[j,t,*r] for (j,t),r in by_tile.items()],
            'exact_prime_D_PA':{str(j):str(v) for j,v in floor_sums.items()},'species_intervals':by_species,
            'moment_test':ruler_moment_test(cat,V,T,k)}


def ruler_replay(tracks):
    maximum=max(max(t['T'],t['V']) for t in tracks)
    cat=ruler_catalog(maximum)
    marks=inspect_marks(maximum)
    runs=[factorial_track(t,cat) for t in tracks]
    controls=[t for t in runs if t['track'].startswith('quartic')]
    matches=[]
    for t in runs:
        if t['track'].startswith('quartic'): continue
        j,A,r=t['scale_chart']
        pool=[c for c in controls if c['scale_chart'][0]==j]
        if not pool:
            matches.append([t['track'],None,None])
            continue
        closest=min(pool,key=lambda c:(abs(c['scale_chart'][2]-r),c['V']))
        matches.append([t['track'],closest['track'],str(Fraction(abs(r-closest['scale_chart'][2]),A))])
    return {'sum_kflex':sum_kflex_checks(),'unit':str(historical.UNIT),'eyes':list(EYES),'full_marks':marks,'tracks':runs,'matches':matches}


def dispatch():
    mp.mp.dps=76
    a=run_a()
    # Store shared generating-product rows once. The four clipped spectral columns
    # depend on T and stay with their track; every cutoff has an explicit table join.
    common=[{} for _ in range(4)]
    for tr in a['tracks']:
        for j,sp in enumerate(tr['s']):
            clip_rows=[]
            for P,row in zip(tr['P'],sp['rows']):
                shared=row[:4]+row[8:]
                key=str(P)
                assert common[j].get(key,shared)==shared
                common[j][key]=shared
                clip_rows.append(row[4:8])
            sp['rows']=clip_rows
        tr['s_columns']=[f'M3_clipped_{A}' for A in ANCHORS]
    a['common_s_columns']=['E_P','E_P/binary','E_P*binary','E_P*exp(drift)']+[f'M3_full_{A}' for A in ANCHORS]
    a['common_s_by_P']=common
    a['baseline']=baseline()
    a['comparison']=compare_tracks(a['tracks'])
    a['factorial_ruler']=ruler_replay(a['tracks'])
    b=run_b()
    c=run_c()
    b['squarefree_model_ranks']=[]
    for e in (1,2,3):
        b['squarefree_model_ranks'].append({'e':e,'rank3_full_minus_head':e**2*(3-e),
            'rank3_prime_minus_head':3*e-1,'rank5_full_minus_head':-e**3*(10-5*e+e**2),
            'rank5_prime_minus_head':-(1-5*e+10*e**2)})
    # For an unrestricted product the coefficient of a newly adjoined prime is exactly -e.
    b['missing_single_prime']={str(e):[(-1)**j*comb(e,j) for j in range(1,e+1)] for e in (1,2,3)}
    gates={'A_historical_replay':True,'A_phase_and_lane_conservation':True,
           'A_flog_strictly_fewer_moments':all(z['h_pair'][0]<z['h_pair'][1] for z in a['comparison']),
           'A_flog_strictly_lower_variance':all(z['scaled_band_variance_pair'][0]<z['scaled_band_variance_pair'][1] for z in a['comparison']),
           'B_rational_recurrences':all(v['step_tests'] for v in b['recurrences']),
           'B_gamma_step':True,'B_unit_power_images':True,'B_higher_prime_tail_order':False,
           'B_unmodified_prime_indicator_survives_lift':all(row['ranks']['e2']['B'][6]==row['ranks']['e2']['B'][1] for row in b['rank_balance']),
           'B_fourth_power_extinction_with_only_W_cubed':False,
           'C_integer_wave_sums':True,'C_twelve_real_root_certificates':len(c['primary'])==12,
           'C_Jensen_disk_and_three_root_brackets':len(c['C2'])==33 and all(row['Jensen_interval_signs_checked'] for row in c['C2'])}
    for op in a['tracks'][0]['gates']:
        gates[f'A_all_frontiers_unit_{op}']=all(t['gates'][op]['scaled_max']<=1 for t in a['tracks'])
        gates[f'A_at_V_unit_{op}']=all(t['gates'][op]['scaled_at_V']<=1 for t in a['tracks'])
    gates['A_M2_descendant_lower_bound']=any(t['M2_descendant_witness']['p_count'] for t in a['tracks'])
    gates['factorial_ruler_Lean_coset_and_D_PA']=True
    gates['factorial_ruler_same_k_fold_saves_order_vs_resolved_unsigned']=any(t['moment_test']['orders'][2] < t['moment_test']['orders'][1] for t in a['factorial_ruler']['tracks'] if None not in t['moment_test']['orders'])
    findings={('R17B-POS-' if v else 'R17B-GUARD-')+k.replace('_','-'):v for k,v in gates.items()}
    source_paths=[SG/name for name in ('reciprocal_prime_step.md','complex_gamma_anchor.md','factorial_owner_balance.md','quartic_squarefree_prime_floor.md','two_window_prime_floor.md','check_reciprocal_prime_step.py','check_squarefree_owners.py','check_split_window.py')]
    source_paths.extend([ROOT/'FlickerWaveform/SquariorialCuborial_Anchor_Lighthouse.lean',ROOT/'Goldbach/Research/PairedContinuation/OperationalWaveSumCommRingAndWalkBridge.lean',ROOT/'Goldbach/Research/PairedContinuation/GCircuitDiodeAndRationalWeierstrassBridge.lean'])
    source_paths.extend(ROOT/z for z in ('FlickerWaveform/PrefixCoset_Definition.lean','Goldbach/Research/PairedContinuation/ExactFlickerInfinitePnPlusOneClosure.lean','Topologies/SignedCoordinateGridTopology.lean','Topologies/ModularSignatures.lean','ExactSpecies/Catalan/CatalanWeightingFunctions.lean','ExactSpecies/PrimeEX/PrimeExDefinitions.lean','ExactSpecies/RSC_canonicalDefinitions.lean','ExactSpecies/ExactSpecies_canonicalDefinitions.lean','RiemannHypothesis/Research/EFTWeilLcmAnchorAndMultipoleBridge.lean'))
    source_paths.extend(ROOT/z for z in ('Goldbach/Research/PairedContinuation/ZeroOracleShadowWeaveAndKorialCalculusBridge.lean','Goldbach/Research/SemiprimeDifference.lean','RiemannHypothesis/Research/ERHComplexTrivialZerosQAMAndIntegralB4Bridge.lean'))
    sources={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in source_paths}
    return {'A':a,'B':b,'C':c,'gates':gates,'finding_ids':findings,'upstream_sha256':sources}


def canonical(obj):
    return json.dumps(obj,sort_keys=True,allow_nan=False,separators=(',',':')).encode()


if __name__=='__main__':
    results=dispatch()
    digest=hashlib.sha256(canonical(results)).hexdigest()
    pack={'tier':'C','results':results,'all_checks_ok':True,'native_operator_receipts':dict(OPS),'results_sha256':digest}
    payload=canonical(pack)+b'\n'
    (HERE/'receipt_r17b_bisected_majorarc_sqcub_wavesum.json').write_bytes(payload)
    print(digest,hashlib.sha256(payload).hexdigest(),len(payload),flush=True)

