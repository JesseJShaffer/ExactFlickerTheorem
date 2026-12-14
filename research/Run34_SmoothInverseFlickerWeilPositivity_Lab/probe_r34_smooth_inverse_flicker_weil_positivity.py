"""Run 34. Finite compact-support Weil forms on native Flicker tiles."""
from __future__ import annotations

import hashlib
import json
import math
import os
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np


# R34_BASIS_SECTION

from functools import lru_cache


def _r34_basis_name(basis):
    name=str(basis).lower().replace('-','_')
    if name in ('a','killed','pole_killed','bpk','basis_a'):
        return 'A'
    if name in ('b','raw','paired','pole_paired','bpp','basis_b'):
        return 'B'
    raise ValueError('Unknown compact basis '+str(basis))


@lru_cache(maxsize=None)
def _r34_b7_integer(segment):
    """Polynomial for 7! B7(segment+v), 0<=v<=1, in ascending powers."""
    if segment < -4 or segment >= 4:
        return (0,)*8
    return tuple(math.comb(7,i)*sum(((-1 if j%2 else 1)*math.comb(8,j)
        *math.prod([segment+4-j]*(7-i)) for j in range(segment+5))) for i in range(8))


@lru_cache(maxsize=None)
def _r34_limb(segment,k,derivative):
    tapes=(_r34_b7_integer(segment-k),_r34_b7_integer(segment+k))
    return tuple((tapes[0][i+derivative]+tapes[1][i+derivative])*
        math.prod(range(i+1,i+derivative+1)) if i+derivative<=7 else 0 for i in range(8))


def r34_kernel_coeff(h,basis,k,segment):
    """Physical U_k polynomial on signed segment x/h=segment+v, 0<=v<=1."""
    if not isinstance(k,(int,np.integer)) or k<0:
        raise ValueError('Expected a nonnegative integer shift.')
    if not isinstance(segment,(int,np.integer)) or h<=0:
        raise ValueError('Expected a positive h and an integer spline segment.')
    if isinstance(h,(int,np.integer)):
        h=Fraction(int(h))
    k,segment=int(k),int(segment)
    a=_r34_limb(segment,k,0);factor=math.factorial(7)
    if _r34_basis_name(basis)=='B':
        return tuple(h*v/factor for v in a)
    d2=_r34_limb(segment,k,2);d4=_r34_limb(segment,k,4)
    return tuple((v4/(h*h*h)-v2/(2*h)+h*v0/16)/factor for v0,v2,v4 in zip(a,d2,d4))


@lru_cache(maxsize=48)
def _r34_float_tapes(h,basis,dimension):
    # Construct coefficients in exact arithmetic at the represented binary h,
    # then round each just once. Ordinary Horner only sees local |v|<=1.
    h=Fraction.from_float(h)
    segs=[]
    for m in range(2*dimension+2):
        tapes=[r34_kernel_coeff(h,basis,k,m) for k in range(2*dimension-1)]
        active=np.asarray([k for k,v in enumerate(tapes) if any(v)],np.intp)
        co=np.asarray([[float(v) for v in tapes[k]] for k in active],dtype=np.float64)
        segs.append((active,co))
    return tuple(segs)


def r34_kernels(x,h,basis,dimension=8):
    """All 2m−1 shifted kernels for m even translated basis functions."""
    if not isinstance(dimension,(int,np.integer)) or dimension<1:
        raise ValueError('Expected a positive integer spline dimension.')
    h=float(h);basis=_r34_basis_name(basis)
    a=np.asarray(x,dtype=np.float64).reshape(-1)
    if h<=0 or not np.isfinite(h) or not np.all(np.isfinite(a)):
        raise ValueError('Spline arguments must be finite and h positive.')
    t=np.abs(a)/h;out=np.zeros((len(a),2*dimension-1),dtype=np.float64)
    for m,(idx,co) in enumerate(_r34_float_tapes(h,basis,dimension)):
        at=np.flatnonzero((t>=m)&(t<m+1))
        if not len(at):continue
        v=(t[at]-m)[:,None];y=co[:,7]
        for j in range(6,-1,-1):y=y*v+co[:,j]
        out[np.ix_(at,idx)]=y
    return out


def r34_matrix(v):
    """Fold 2m−1 even shift coordinates into an m by m matrix."""
    a=np.asarray(v)
    if a.ndim<1 or not a.shape[-1]%2:
        raise ValueError('Expected an odd, positive number of shift coordinates.')
    i=np.arange((a.shape[-1]+1)//2)
    return a[...,np.abs(i[:,None]-i[None,:])]+a[...,i[:,None]+i[None,:]]


@lru_cache(maxsize=None)
def _r34_limb_sizes(derivative,dimension=8):
    terms=[_r34_limb(m,k,derivative) for m in range(2*dimension+2) for k in range(2*dimension-1)]
    z=math.factorial(7)
    return (Fraction(max(sum(map(abs,t)) for t in terms),z),
            Fraction(max(sum(i*abs(c) for i,c in enumerate(t)) for t in terms),z))


def r34_kernel_error(h,basis,x_abs_error=0,h_abs_error=0,dimension=8):
    """Uniform outward absolute binary64 error per U_k, given external input errors."""
    h=Fraction.from_float(float(h));dx=Fraction(x_abs_error);dh=Fraction(h_abs_error)
    if h<=0 or dh<0 or dx<0 or dh>=h or not isinstance(dimension,(int,np.integer)) or dimension<1:
        raise ValueError('Invalid input error interval.')
    u=Fraction(1,1<<53);tiny=Fraction(1,1<<1074)
    lo=h-dh;z0,j0=_r34_limb_sizes(0,dimension)
    M,L,H=h*z0,h*j0,z0
    if _r34_basis_name(basis)=='A':
        z2,j2=_r34_limb_sizes(2,dimension);z4,j4=_r34_limb_sizes(4,dimension)
        M=M/16+z2/(2*h)+z4/(h*h*h)
        L=L/16+j2/(2*h)+j4/(h*h*h)
        H=z0/16+z2/(2*lo*lo)+3*z4/(lo*lo*lo*lo)
    # The largest shift is 2m−2 and B7 has radius four.
    # Otherwise one active argument bounds the represented x/h used in division.
    edge=2*dimension+2
    max_y=max(Fraction(edge+1),(edge*(h+dh)+dx)/h)
    yerr=(dx+max_y*dh)/lo+max_y*u+tiny
    bound=Fraction(16)*u*M/(1-16*u)+L*yerr+H*dh+32*tiny
    return float(np.nextafter(float(bound),np.inf))


def _r34_poly_eval(co,v):
    y=0
    for a in reversed(co):y=y*v+a
    return y


def _r34_direct_cubic(left,s,h,killed):
    """Independent degree-3 truncated-power integrand at left+v-s."""
    v=left-s
    if v< -2 or v>=2:return [Fraction(0)]*4
    out=[Fraction(0)]*4
    for j in range(5):
        arg=v+2-j
        if arg<0:continue
        f=Fraction((-1 if j%2 else 1)*math.comb(4,j),6)
        for i in range(4):
            val=f*math.comb(3,i)*math.prod([arg]*(3-i))
            out[i]+=(-val/4 if killed else val)
            if killed and i>=2:out[i-2]+=i*(i-1)*val/(h*h)
    return out


def _r34_direct_convolution(shift,h,basis):
    knots=sorted(set(Fraction(j)+s for j in range(-2,3) for s in (0,shift)))
    value=Fraction();killed=_r34_basis_name(basis)=='A'
    for l,r in zip(knots,knots[1:]):
        p=_r34_direct_cubic(l,0,h,killed);q=_r34_direct_cubic(l,shift,h,killed)
        v=r-l
        for i,ci in enumerate(p):
            for j,cj in enumerate(q):
                value+=ci*cj*math.prod([v]*(i+j+1))/(i+j+1)
    return h*value


def r34_basis_checks():
    """Synthetic source-independent controls, safe before the prospective seal."""
    joins=conv=rounded=0;fractional=(Fraction(0),Fraction(1,3),Fraction(7,4),Fraction(9,2),Fraction(37,2))
    for kind,continuity in (('A',2),('B',6)):
        for h in (Fraction(1,3),Fraction(7,13)):
            for k in range(15):
                for m in range(-1,19):
                    left=r34_kernel_coeff(h,kind,k,m-1);right=r34_kernel_coeff(h,kind,k,m)
                    for j in range(continuity+1):
                        at1=sum(left[i]*math.prod(range(i-j+1,i+1)) for i in range(j,8))
                        assert at1==math.factorial(j)*right[j];joins+=1
            for y in fractional:
                for k in (0,1,4,7,14):
                    iv=r34_kernel_coeff(h,kind,k,math.floor(y))
                    value=_r34_poly_eval(iv,y-math.floor(y))
                    target=sum((_r34_direct_convolution(y+s,h,kind) for s in (-k,k)),Fraction())
                    assert value==target;conv+=1
            # Exact rational controls for rounded physical inputs, knots and clipping.
            hh=float(h);xs=np.array([float(h*Fraction(j,9)) for j in range(-167,168)])
            yy=r34_kernels(xs,hh,kind);bound=r34_kernel_error(hh,kind);hf=Fraction.from_float(hh)
            for pos in range(0,len(xs),7):
                yn=Fraction.from_float(float(xs[pos]))/hf;m=math.floor(yn)
                for k in range(15):
                    want=_r34_poly_eval(r34_kernel_coeff(hf,kind,k,m),yn-m)
                    assert abs(Fraction.from_float(float(yy[pos,k]))-want)<=Fraction.from_float(bound)
                    rounded+=1
    toy=np.arange(15)
    assert all(r34_matrix(toy)[i,j]==toy[abs(i-j)]+toy[i+j] for i in range(8) for j in range(8))
    return dict(exact_knot_derivative_checks=joins,independent_cubic_convolution_checks=conv,
                exact_rational_binary64_checks=rounded,double_origin_shift=True)


# R34_ARITHMETIC_SECTION

R34_SPECIES = ('UNIT', 'P_A', 'P_B', 'SQ_A', 'SQ_B', 'SQ_SQ', 'C_A',
               'SQ_A_C_A', 'SQ_B_C_A', 'C_C', 'P_SQ', 'P_C', 'SQ_C', 'P_SQ_C')
R34_SINGLE = (1, 3, 4, 6, 7, 8)


def b_pulse_z(n, divisor):
    return n // divisor - (n - 1) // divisor


def _r34_fold(top,unbounded=False):
    """Propagate both summation bands and recover each positive root by subtraction."""
    # All summands are nonnegative and their partial sums are bounded by the
    # terminal cube. Use unbounded integers before this bound exceeds int64.
    top = int(top)
    lim = int(np.iinfo(np.int64).max)
    dtype = np.int64 if top*top*top<=lim and not unbounded else object
    d = np.arange(top + 1, dtype=dtype)
    triangular = np.cumsum(d)
    previous = triangular - d
    square = previous + previous + d
    old = np.r_[np.int64(0), square[:-1]]
    upper = np.cumsum(old + old + square) + previous
    step = old + triangular
    step[1:] -= 1
    fold = np.cumsum(step)
    assert np.array_equal(upper - fold - fold, d)
    assert np.array_equal(upper[1:] // d[1:], square[1:])
    assert np.all(upper[1:] % d[1:]==0)
    assert np.all((fold[1:]+fold[1:])%d[1:]==0)
    assert np.array_equal((fold[1:]+fold[1:])//d[1:],square[1:]-1)
    return square, upper, fold


def r34_sources(top):
    """Each address requests its first firing source, then replays its smaller cofactor."""
    if not isinstance(top,(int,np.integer)) or not 2<=int(top)<int(np.iinfo(np.intp).max):
        raise ValueError('The positive dense carrier requires 2≤top and top+1 representable as a NumPy dimension.')
    top = int(top)
    sq, upper, fold = _r34_fold(top)
    sqs = sq.tolist()
    owner_dtype = np.int32 if top<=np.iinfo(np.int32).max else np.int64
    least = np.ones(top + 1, dtype=owner_dtype)
    supply = []
    pulses = 0
    for n in range(2, top + 1):
        owner = n
        for p in supply:
            if sqs[p] > n:
                break
            pulses += 1
            if b_pulse_z(n, p):
                owner = p
                break
        least[n] = owner
        if owner == n:
            supply.append(n)
    addr = np.arange(top + 1)
    depth = np.zeros(top + 1, dtype=np.int8)
    rest = np.ones(top + 1, dtype=owner_dtype)
    trial_squarefree = np.ones(top+1,dtype=bool)
    trial_squarefree[0] = False
    fields = np.zeros((5, top + 1), dtype=np.int16)
    start = 2
    while start <= top:
        ns = addr[start:min(2 * start, top + 1)]
        p = least[ns]
        u = ns // p
        assert np.all(p * u == ns) and np.all(u < start)
        repeated = least[u] == p
        trial_squarefree[ns] = trial_squarefree[u] & (b_pulse_z(u,p)==0)
        e = np.where(repeated, 1 + depth[u], 1)
        depth[ns] = e
        rest[ns] = np.where(repeated, rest[u], u)
        cubic = np.minimum(e % 2, e // 2)
        squares = e // 2 - cubic
        has_square = (squares > 0).astype(np.int16)
        fields[:, ns] = fields[:, rest[ns]] + np.array(
            [e % 2 - cubic, has_square, cubic, has_square * cubic, squares])
        start *= 2
    k, j, ell, shared, block = fields
    j0 = j - shared
    species = np.select([(k+j+ell)==0, (j+ell==0)&(k==1), j+ell==0,
                         (k+ell==0)&(j==1)&(block==1), (k+ell==0)&(j==1), k+ell==0,
                         (k+j0==0)&(ell==1)&(shared==0), (k+j0==0)&(ell==1)&(block==1),
                         (k+j0==0)&(ell==1), k+j0==0, ell==0, j0==0, k==0],
                        range(13), default=13).astype(np.int8)
    single = np.isin(species, R34_SINGLE)
    assert np.array_equal(single, (k+j+ell-shared)==1)
    depth[~single] = 0
    base = np.where(single, least, 0).astype(owner_dtype)
    # The factorial-valuation difference at n minus n-1 is the exact depth.
    # This replay visits individual fibers after the physical owner census.
    replays = 0
    for p in supply:
        v, e = p, 1
        while v <= top:
            divisor = p
            valuation = 0
            while divisor <= v:
                valuation += b_pulse_z(v, divisor)
                divisor *= p
            assert valuation == e == depth[v] and base[v] == p
            replays += 1
            v *= p
            e += 1
    assert replays == int(single.sum())
    counts = np.bincount(species[1:], minlength=14)
    ps_sq = (k==0)&(ell==0)&(addr>=2)
    assert np.array_equal(np.flatnonzero(ps_sq),sq[2:math.isqrt(top)+1])
    assert np.array_equal(ps_sq&single,(depth>0)&(depth%2==0))
    square_alias = np.flatnonzero(ps_sq&~single)
    # At W=1 the positive-carrier marker specializations use h=a=1.
    # Each disabled marker removes precisely the terms with positive exponent.
    def specialize(u,v,w):
        allowed = addr>=1
        for mark,exponent in ((u,k),(v,j0),(w,ell)):
            if mark==0:
                allowed &= exponent==0
        return allowed
    all_one = specialize(1,1,1)
    all_square = specialize(0,1,0)
    squarefree = specialize(1,0,0)
    derivative = squarefree & (k==1)
    assert all_one.sum()==top and np.array_equal(all_square,ps_sq|(addr==1))
    assert np.array_equal(squarefree,trial_squarefree) and np.array_equal(derivative,depth==1)
    receipt = dict(limit=top, positive_source_tests=pulses, single_depth_replays=replays,
                   fold_integer_dtype=str(upper.dtype),owner_integer_dtype=str(least.dtype),
                   species_counts={name:int(v) for name,v in zip(R34_SPECIES, counts)},
                   pure_leaves=[R34_SPECIES[i] for i in R34_SINGLE],
                   depth_counts=[int(np.count_nonzero(depth==1)),
                                 int(np.count_nonzero((depth>0)&(depth%2==0))),
                                 int(np.count_nonzero((depth>1)&(depth%2==1)))],
                   ps_sq_count=int(ps_sq.sum()),ps_sq_multisource_count=len(square_alias),
                   ps_sq_multisource_first=int(square_alias[0]) if len(square_alias) else None,
                   five_marker_W1_counts=dict(all_one=int(all_one.sum()),square_01011=int(all_square.sum()),
                       squarefree_10011=int(squarefree.sum()),u_derivative_at_zero_00011=int(derivative.sum()),
                       pure_even_Weil=int(np.count_nonzero(ps_sq&single)),square_unit=1),
                   fold_witness=[top,int(sq[-1]),int(upper[-1]),int(fold[-1])])
    return dict(prime=base, depth=depth, is_prime=depth==1, least=least,
                primes=supply, species=species, registers=fields, square=sq,cube=upper,
                ps_sq=ps_sq,kflexp1=sq-(upper-fold-fold),
                receipt=receipt)


def _r34_chiral(n):
    counts = np.bincount(n % 12, minlength=12)
    return dict(mod12=counts.tolist(), chi4_plus=int(counts[[1,5,9]].sum()),
                chi4_minus=int(counts[[3,7,11]].sum()), chi4_zero=int(counts[::2].sum()))


def _r34_abel(values):
    """Right summation by parts; leave the terminal summand present on a sliver."""
    if not len(values):
        return dict(rows=0,total=0,prefix_abs_max=0,slope_l1=0,linear=0)
    partial = np.cumsum(values, dtype=object if values.dtype==object else np.int64)
    inner = partial[:-1]
    terminal = int(partial[-1])
    linear = int(np.dot(values, np.arange(len(values),dtype=np.int64)))
    assert linear == (len(values)-1)*terminal - int(inner.sum())
    norm = int(np.abs(inner).sum())
    extremal = np.r_[np.int64(0), -np.cumsum(np.sign(inner))]
    assert int(np.dot(values,extremal)) - terminal*int(extremal[-1]) == norm
    return dict(rows=len(values),total=terminal,prefix_abs_max=int(np.abs(inner).max(initial=0)),
                slope_l1=norm,linear=linear)


def _r34_parseval(n, qs):
    """The #125 channelHitCount functional on this actual finite set."""
    h = [int(b_pulse_z(n,q).sum()) for q in qs]
    err = [Fraction(t*q-len(n),q) for q,t in zip(qs,h)]
    energy = sum((v*v for v in err),Fraction())
    expanded = sum((t*t - 2*len(n)*Fraction(t,q) + Fraction(len(n)*len(n),q*q)
                    for q,t in zip(qs,h)), Fraction())
    assert expanded == energy
    return dict(rows=len(n),hits=h,energy=str(energy))


def r34_tiles(X, W, src):
    """The prefix uses the prime indicator; tail masks use one common radical denominator."""
    assert 1 <= W <= len(src['least'])-1 and 2 <= X <= len(src['least'])-1
    X,W = int(X),int(W)
    primes = src['primes']
    factors = []
    w = W
    while w > 1:
        p = int(src['least'][w])
        factors.append(p)
        while b_pulse_z(w,p):
            w //= p
    rad = math.prod(factors)
    phi = math.prod(p-1 for p in factors)
    # All partial degree coefficients are bounded by phi times the number
    # of subsets of the anchor alphabet. Cover dot products and Abel tests.
    bound = phi*(1<<len(factors))
    exact_dtype = np.int64 if W*max(W,bound)*bound<int(np.iinfo(np.int64).max) else object
    copies = np.arange(W, W+W, dtype=np.int64)
    slot = copies-W
    seen = np.ones(W, dtype=exact_dtype)
    coeff = [seen.copy()]
    expected_sq = [1]
    orths = []
    single_abel = {}
    for p in factors:
        # kFlexp(p,1) is the doubled triangular band preceding p.
        root = int(src['square'][p])
        preceding_twice = int(src['kflexp1'][p])
        assert Fraction(preceding_twice,root) == Fraction(p-1,p)
        q0,r0 = divmod(W,p)
        carry,rem = np.divmod(r0+slot,p)
        assert np.array_equal(copies, p*(q0+carry)+rem)
        hit = b_pulse_z(copies,p)
        orth = (p*hit-1).astype(exact_dtype,copy=False)
        assert np.array_equal(orth+p*(1-hit), np.full(W,p-1))
        for prior in orths:
            assert int(np.dot(prior,orth)) == 0
        assert not int(orth.sum()) and int(np.dot(orth,orth)) == W*(p-1)
        orths.append(orth)
        seen *= 1-hit
        acc = [np.zeros_like(orth) for _ in range(len(coeff)+1)]
        energies = [0]*len(acc)
        for degree,v in enumerate(coeff):
            acc[degree] += (p-1)*v
            acc[degree+1] -= orth*v
            energies[degree] += (p-1)*(p-1)*expected_sq[degree]
            energies[degree+1] += (p-1)*expected_sq[degree]
        coeff,expected_sq = acc,energies
        a = _r34_abel(orth)
        assert a['prefix_abs_max']==p-1 and a['slope_l1']*2==W*(p-1)
        single_abel[str(p)] = a
    assert np.array_equal(sum(coeff),rad*seen) and int(seen.sum())*rad == W*phi
    for i,v in enumerate(coeff):
        assert int(v.sum()) == (0 if i else W*phi)
        assert int(np.dot(v,v)) == W*expected_sq[i]
        for u in coeff[:i]:
            assert int(np.dot(v,u)) == 0
    null = np.zeros(W, dtype=exact_dtype)
    first = coeff[1] if factors else null
    second = coeff[2] if len(coeff)>2 else null
    higher = sum(coeff[3:],null.copy())
    ac = rad*seen-phi
    assert np.array_equal(first+second+higher,ac)
    assert int(np.dot(ac,ac)) == W*phi*(rad-phi)
    n = np.arange(2,X+1,dtype=np.int64)
    tw,rs = np.divmod(n,W)
    for p,orth in zip(factors,orths):
        slope,phase = divmod(W,p)
        carry,rem = np.divmod(tw*phase+rs,p)
        assert np.array_equal(n,p*(tw*slope+carry)+rem)
        assert np.array_equal(orth[rs],p*b_pulse_z(n,p)-1)
    tail = tw>=1
    first_wave = 2 if W==1 else 1
    full,sliver = divmod(max(0,X-first_wave*W+1),W)
    on_sliver = tail & (tw==full+first_wave)
    assert int(on_sliver.sum())==sliver
    is_prime = src['is_prime'][n]
    anchor_clear = seen[rs].astype(bool)
    lost = tail & anchor_clear & ~is_prime
    repair = tail & ~anchor_clear & is_prime
    owner = src['least'][n].astype(np.int64)
    qo = owner[lost]
    lo = n[lost]
    qW,rW = np.divmod(W,qo)
    carry,rem = np.divmod(tw[lost]*rW + rs[lost],qo)
    assert np.all(rem==0) and np.all(qo*(tw[lost]*qW+carry)==lo)
    assert np.all(qo*qo<=lo) and np.all(b_pulse_z(W,qo)==0)
    assert np.all(b_pulse_z(W,n[repair])==1)
    # 16-M3 uses all candidate divisors below W. Once n reaches W*W,
    # a composite with its first owner at or above W also survives that product.
    inv_prod = is_prime | (owner>=W)
    assert np.all(inv_prod[tail&(n<W*W)] == is_prime[tail&(n<W*W)])
    samples = []
    ids = np.flatnonzero(tail)
    for ix in sorted(set([int(ids[i]) for i in (0,len(ids)//2,-1)])) if len(ids) else []:
        x = int(n[ix])
        ds = np.arange(2,min(W,x),dtype=np.int64)
        direct = bool(np.all(b_pulse_z(x,ds)==0))
        assert direct==bool(inv_prod[ix])
        samples.append([x, int(anchor_clear[ix]), int(direct), int(is_prime[ix])])
    correction = repair.astype(np.int64)-lost.astype(np.int64)
    ints = dict(prefix=rad*(~tail&is_prime).astype(exact_dtype),dc=phi*tail.astype(exact_dtype),
                first=first[rs]*tail,second=second[rs]*tail,higher=higher[rs]*tail,
                unanchored=rad*correction.astype(exact_dtype),sliver_ac=ac[rs]*on_sliver)
    assert np.array_equal(sum(ints[k] for k in ('prefix','dc','first','second','higher','unanchored')),
                          rad*is_prime.astype(np.int64))
    high = [p for p in primes if p<=math.isqrt(X) and W%p!=0]
    counts = np.bincount(qo,minlength=math.isqrt(X)+1)
    assert sum(int(counts[p]) for p in high)==int(lost.sum())
    divisors = [d for d in range(1,math.isqrt(W)+1) if b_pulse_z(W,d)]
    divisors = sorted(set(divisors+[W//d for d in divisors]))
    # For every d dividing W, each run of d slots visits the residues 0..d-1.
    # Save the exact multiplicity and centered sum, including nonprime divisors.
    all_div = []
    for d in divisors:
        hits = int(b_pulse_z(copies,d).sum())
        assert hits*d==W
        all_div.append([d,hits,d*hits-W])
    by_name = dict(first=first,second=second,higher=higher,all=ac)
    receipt = dict(X=X,W=W,radical=rad,anchor_primes=factors,phi_ratio=str(Fraction(phi,rad)),
        common_denominator=rad,first_tail_wave=first_wave,tail_full_tiles=full,tail_sliver=sliver,
        empty_anchor_alphabet=(W==1),
        full_theorem_tiles=min(full,W-1),prefix_rows=int((~tail).sum()),
        prefix_primes=int((~tail&is_prime).sum()),tail_primes=int((tail&is_prime).sum()),
        unanchored_lpf_counts=[[p,int(counts[p])] for p in high],
        tail_anchor_clear_composites=int(lost.sum()),captured_prime_repairs=n[repair].tolist(),
        full_inverse_above_horizon_false_positives=int((tail&inv_prod&~is_prime).sum()),
        inverse_samples_x_anchor_clear_all_divisors_prime=samples,all_divisor_zero_mean=all_div,
        full_degree_l2_numerators=[W*v for v in expected_sq],
        every_address_shear_rows=(X-1)*len(factors),
        abel_unit_slope_counterexample=([W,factors[0],single_abel[str(factors[0])]['linear'],
            single_abel[str(factors[0])]['prefix_abs_max']] if W>2 else []),
        full_ac_l2=str(Fraction(W*phi*(rad-phi),rad*rad)),
        sliver_ac_l2=str(Fraction(int(np.dot(ac[:sliver],ac[:sliver])),rad*rad)),
        abel_numerators={k:dict(full=_r34_abel(v),sliver=_r34_abel(v[:sliver])) for k,v in by_name.items()},
        single_source_abel=single_abel,
        parseval_captured=dict(full_tile=_r34_parseval(copies,factors),
            full_anchor_clear=_r34_parseval(copies[seen!=0],factors),all_tail=_r34_parseval(n[tail],factors),
            sliver=_r34_parseval(n[on_sliver],factors),tail_prime=_r34_parseval(n[tail&is_prime],factors)),
        parseval_uncaptured=dict(sources=high,tail_anchor_clear=_r34_parseval(n[tail&anchor_clear],high),
            all_tail=_r34_parseval(n[tail],high),sliver=_r34_parseval(n[on_sliver],high)),
        chiral=dict(primes=_r34_chiral(n[is_prime]),anchor_clear_tail=_r34_chiral(n[tail&anchor_clear]),
                    unanchored_debit=_r34_chiral(lo),even_depth=_r34_chiral(n[(src['depth'][n]>0)&(src['depth'][n]%2==0)]),
                    odd_higher=_r34_chiral(n[(src['depth'][n]>1)&(src['depth'][n]%2==1)])))
    return dict(masks={key:arr.astype(np.float64)/rad for key,arr in ints.items()}, numerators=ints, receipt=receipt)


def r34_folded_product(d,u,src):
    """Place the cofactor by two independent additive difference readings."""
    square,cube=src['square'],src['cube']
    d = int(d)
    u = np.asarray(u,dtype=np.intp)
    assert d>=2 and np.all(u>=d) and np.all(u<=(len(square)-1)//d)
    width=u-d
    assert np.all(width>=0)
    sqdiff=square[u+d]-square[width]
    n,quarter_rem=sqdiff//4,sqdiff%4
    unequal=width!=0
    gap=cube[u[unequal]]-cube[d]
    secant,secant_rem=gap//width[unequal],gap%width[unequal]
    assert not np.any(quarter_rem) and not np.any(secant_rem)
    assert np.array_equal(secant-square[u[unequal]]-square[d],n[unequal])
    assert np.all(n[~unequal]==square[d]) and np.array_equal(n,d*u)
    return n.astype(np.intp,copy=False)


def r34_cofactor_ledger(X,W,src,tile):
    """Generate each anchor-clear composite once by its least source d and physical cofactor u."""
    audit = tile['receipt']
    assert (X,W)==(audit['X'],audit['W'])
    full = audit['tail_full_tiles']
    first_wave = audit['first_tail_wave']
    after_full = first_wave+full
    captured = audit['anchor_primes']
    owner = np.zeros(X+1,dtype=src['least'].dtype)
    losses = np.zeros(X//W+1,dtype=np.int64)
    rows = []
    examples = []
    sampled_sizes = set()
    controls = []
    k,_,ell,_,blocks = src['registers']
    multiplicity = k+2*blocks+3*ell
    class_counts = np.zeros(14,dtype=np.int64)
    size_counts = np.zeros(3,dtype=np.int64)
    examined = 0
    def example(d,u):
        u = int(u)
        n = int(r34_folded_product(d,np.asarray([u]),src)[0])
        t,r = divmod(n,W)
        quotient,rem = divmod(n,d)
        a,b = divmod(W,d)
        carry,phase = divmod(t*b+r,d)
        assert quotient==u==t*a+carry and rem==phase==0
        return dict(n=n,d_source=d,u_cofactor=u,t_wave=t,r_slot=r,
                    square_gap_over_four=[int(src['square'][u+d]-src['square'][u-d]),4],
                    cubic_gap_secant=([int(src['cube'][u]-src['cube'][d]),u-d] if u>d else None),
                    placement_method='square_and_cubic_secant' if u>d else 'equal_source_square',
                    tile_kind='full' if t<after_full else 'sliver',n_div_d=[quotient,rem],
                    W_div_d=[a,b],shear_carry_phase=[carry,phase],u_species=R34_SPECIES[src['species'][u]],
                    u_factor_count_with_multiplicity=int(multiplicity[u]),square_onset=(u==d))
    for d in src['primes']:
        if d>math.isqrt(X):
            break
        if b_pulse_z(W,d):
            continue
        u = np.arange(max(d,(W+d-1)//d),X//d+1,dtype=np.int64)
        clear = np.ones(len(u),dtype=bool)
        for p in captured:
            cofactor_hit = b_pulse_z(u,p)
            assert np.array_equal(cofactor_hit,b_pulse_z(d*u,p))
            clear &= cofactor_hit==0
        examined += len(u)
        clear_count = int(clear.sum())
        u = u[clear & (src['least'][u]>=d)]
        n = r34_folded_product(d,u,src)
        if len(n):
            assert np.all(n[1:]>n[:-1]) and np.all(owner[n]==0)
            owner[n] = d
            t,r = np.divmod(n,W)
            dst_q,dst_r = np.divmod(n,d)
            wa,wb = divmod(W,d)
            carry,phase = np.divmod(t*wb+r,d)
            assert np.array_equal(dst_q,u) and np.array_equal(t*wa+carry,u)
            assert not np.any(dst_r) and not np.any(phase)
            losses += np.bincount(t,minlength=len(losses))
            kind = np.minimum(multiplicity[u],3)-1
            assert np.all(kind>=0) and np.array_equal(kind==0,src['is_prime'][u])
            sizes = np.bincount(kind,minlength=3)
            size_counts += sizes
            class_counts += np.bincount(src['species'][u],minlength=14)
            for j in range(3):
                if sizes[j] and j not in sampled_sizes:
                    examples.append(example(d,u[np.flatnonzero(kind==j)[0]]))
                    sampled_sizes.add(j)
            if W==30 and d==7:
                for v in (7,49):
                    if d*v<=X:
                        assert np.any(u==v)
                        controls.append(example(d,v))
        else:
            t = np.empty(0,dtype=np.int64)
        square = W<=d*d<=X
        assert int(np.count_nonzero(u==d))==int(square)
        rows.append([d,clear_count,len(u),int(np.count_nonzero(t<after_full)),int(np.count_nonzero(t>=after_full)),int(square)])
    # Destination labels enter only after the source/cofactor construction has finished.
    found = owner[2:]!=0
    addresses = np.flatnonzero(found)+2
    assert np.array_equal(found,tile['numerators']['unanchored']==-audit['common_denominator'])
    assert np.all(src['least'][addresses]==owner[addresses]) and not np.any(src['is_prime'][addresses])
    # Every prime dividing W is at most W, so the tail contains a captured
    # prime precisely when W is prime and its first address has been reached.
    repairs = [p for p in captured if W<=p<=X]
    assert np.array_equal(np.flatnonzero(tile['numerators']['unanchored']>0)+2,repairs)
    repair_by_tile = {p//W:1 for p in repairs}
    assert sum(losses)==len(addresses)==int(class_counts.sum())==int(size_counts.sum())
    def phase_row(n,d):
        wave_quotient, wave_remainder = divmod(W,d)
        t,r = divmod(n,W)
        carry,rem = divmod(t*wave_remainder+r,d)
        quotient = t*wave_quotient+carry
        assert (quotient,rem)==divmod(n,d)
        threshold,depth = d,0
        while threshold<=n and b_pulse_z(n,threshold):
            threshold *= d
            depth += 1
        return dict(n=n,t_wave=t,r_slot=r,d_source=d,quotient=quotient,u_cofactor=quotient if rem==0 else None,
                    rem=rem,source_depth=depth,composite_owner=int(owner[n]),species=R34_SPECIES[src['species'][n]])
    phase = []
    if examples:
        v = examples[0]['n']
        phase = [phase_row(t,examples[0]['d_source']) for t in (v-W,v,v+W) if first_wave*W<=t<=X]
    same_slot = []
    if W == 30 and X >= 343:
        same_slot = [phase_row(n,7) for n in (43,133,343)]
        assert all(x['r_slot']==13 for x in same_slot)
        assert [x['source_depth'] for x in same_slot] == [0, 1, 3]
        assert [x['composite_owner'] for x in same_slot] == [0, 7, 7]
        assert [x['species'] for x in same_slot] == ['P_A', 'P_B', 'C_A']
    loss_by_tile = {int(t):int(losses[t]) for t in np.flatnonzero(losses)}
    return dict(loss_by_tile=loss_by_tile,repair_by_tile=repair_by_tile,receipt=dict(
        X=X,W=W,examined_cofactors=examined,anchor_transfer_tests=examined*len(captured),
        source_row_columns=['d','anchor_clear_candidates','least_source_owned','full','sliver','d_squared_in_tail'],
        source_rows=rows,losses=len(addresses),full_losses=int(losses[first_wave:after_full].sum()),
        sliver_losses=int(losses[after_full:].sum()),losses_by_tile_sha256=hashlib.sha256(losses.astype('<i8').tobytes()).hexdigest(),
        cofactor_species={s:int(v) for s,v in zip(R34_SPECIES,class_counts)},
        cofactor_prime_semiprime_three_or_more=size_counts.tolist(),examples=examples,
        captured_prime_repairs=repairs,physical_phase_examples=phase,
        anchor30_controls=controls,same_slot_different_physical_copies=same_slot))


def r34_carrier_audit():
    """Off-ladder physical controls, including the empty anchor and clipped square onsets."""
    src = r34_sources(65536)
    assert (int(src['prime'][-1]),int(src['depth'][-1]))==(2,16)
    for small,wide in zip(_r34_fold(256),_r34_fold(256,unbounded=True)):
        assert np.array_equal(small,wide)
    assert r34_anchors(2,r34_sources(2))==(2,2)
    bank = np.arange(4098,dtype=np.int64)
    true_prime = np.zeros(len(bank),dtype=bool)
    true_lpf = np.ones(len(bank),dtype=np.int64)
    for n in range(2,len(bank)):
        v = n
        exps = []
        for d in range(2,math.isqrt(n)+1):
            e = 0
            while b_pulse_z(v,d):
                v //= d
                e += 1
            if e:
                exps.append((d,e))
            if v==1:
                break
        if v>1:
            exps.append((v,1))
        true_lpf[n] = exps[0][0]
        true_prime[n] = len(exps)==1 and exps[0][1]==1
        k,j,ell,s,block = map(int,src['registers'][:,n])
        assert k+j-s+ell==len(exps) and k+2*block+3*ell==sum(e for _,e in exps)
        assert int(src['depth'][n])==(exps[0][1] if len(exps)==1 else 0)
        types = {('P' if e==1 else 'SQ' if e%2==0 else 'C') for _,e in exps}
        if len(types)>1:
            expected = '_'.join(t for t in ('P','SQ','C') if t in types)
        elif len(exps)>1:
            expected = {'P':'P_B','SQ':'SQ_SQ','C':'C_C'}[next(iter(types))]
        else:
            e = exps[0][1]
            expected = {1:'P_A',2:'SQ_A',3:'C_A',5:'SQ_A_C_A'}.get(e,'SQ_B' if e%2==0 else 'SQ_B_C_A')
        assert R34_SPECIES[src['species'][n]]==expected
    checked = 0
    for W in (1,2,5,7,8,12,18,25,30,35,49,64):
        captured = [p for p in src['primes'] if p<=W and b_pulse_z(W,p)]
        first_free = next(p for p in src['primes'] if not b_pulse_z(W,p))
        first_unseen = next(p for p in src['primes'] if p>=W)
        for X in sorted({2,max(2,W-1),max(2,W),max(2,2*W-1),2*W,2*W+1,
                         first_free*first_free-1,first_free*first_free,W*W+1}):
            tile = r34_tiles(X,W,src)
            led = r34_cofactor_ledger(X,W,src,tile)
            n = bank[2:X+1]
            clear = np.ones(len(n),dtype=bool)
            for p in captured:
                clear &= b_pulse_z(n,p)==0
            free_comp = clear & ~true_prime[n]
            assert not np.any(free_comp & (n<first_free*first_free))
            if X>=first_free*first_free:
                assert free_comp[first_free*first_free-2]
            loss = np.bincount(n[(n>=W)&free_comp]//W,minlength=X//W+1)
            assert {int(t):int(loss[t]) for t in np.flatnonzero(loss)}==led['loss_by_tile']
            assert led['receipt']['captured_prime_repairs']==[int(v) for v in n[(n>=W)&~clear&true_prime[n]]]
            assert tile['receipt']['tail_full_tiles']*W+tile['receipt']['tail_sliver']==int((n>=W).sum())
            actual_inv = np.ones(len(n),dtype=bool)
            for d in range(2,min(W,X)):
                actual_inv &= (n<=d)|(b_pulse_z(n,d)==0)
            assert np.array_equal(actual_inv,true_prime[n]|(true_lpf[n]>=W))
            assert not np.any(actual_inv&~true_prime[n]&(n<first_unseen*first_unseen))
            checked += 1
        # At the first omitted prime's square the native all-divisor product has no firing source.
        address = first_unseen*first_unseen
        assert not any(b_pulse_z(address,d) for d in range(2,W))
    return dict(off_ladder_tile_cells=checked,independent_factor_addresses=len(bank)-2,
                unit_anchor_first_physical_wave=2,highest_control=[65536,2,16],
                folded_integer_backend_comparison=256,standalone_X2_lcm=[2,2])


def r34_theorem_notes():
    return [
        '### Exact finite-carrier statements for Lean v2.9.0',
        '**Existing declarations.** GRH8, `isSingleSourceFlicker_iff_primePow`, identifies the support at n≥1. '
        'The positive depth splits disjointly into 1, positive even depths, and odd depths at least 3. '
        'Each physical address contributes its own base-prime weight ln p. '
        'The five-marker specialization `zEFT5Marker_deriv_u_zero_and_sphere_weil_bridge` identifies the all-square '
        'Dirichlet channel with the doubled-argument L-function. On n=m² the even-depth Weil channel adds Λ(m). '
        'Consequently Jacobi reciprocity of the universal square train supplies a test kernel and the signed dilations '
        'in this run recover its weighted restriction. Cancellation with the archimedean digamma form requires a further identity or inequality.',
        '**Two inverse products.** In 16-M3, `invFlickerProd W n` ranges over every integer d with 2≤d<W and d<n. '
        'Its prime-detector theorem uses 2≤n<W². The tile corollary assumes W≥2, q≥1 and q+1≤W. '
        'By comparison let r_W(n)=∏_{p∣W}(1−b_pulse_z(n,p)), using distinct prime divisors. This function has period W '
        'at every n and mean Φ=∏(p−1)/p on every full tile. For example W=30, n=49 lies below W²; the all-divisor '
        'product sees 7 while r_W(49)=1. For prime W the point n=W² tests sharpness of the strict horizon.',
        '**Anchor, clipping and signs.** Write Φ per slot and A_W(n)=r_W(n)−Φ. The identity '
        '1−b(n,p)=kFlexp(p,1)/p²−wOrth(p,n,0)/p expands the product exactly, including every product of distinct centered channels. '
        'Each nonconstant product sums to zero on a full W-tile by coprime-coordinate counting. Include its actual sum on the final sliver. '
        'On the physical tail let S contain the exact anchor-clear composites, and let E contain the primes in the tail dividing W. '
        'Then 1_prime=Φ+A_W−1_S+1_E. Generate S source-first by choosing a prime d∤W and an anchor-clear cofactor u '
        'with max(d,⌈W/d⌉)≤u≤⌊X/d⌋ and least prime factor of u at least d. The physical product n=du has least prime d, '
        'and the anchor detector takes equal values on du and u since all primes dividing W are coprime to d. Each n∈S has one such pair. '
        'At W=30 the source d=7 and cofactors 7 and 49 produce 49 and 343 on waves t=1 and t=11 respectively. '
        'If W contains every prime through B, these owners satisfy B<d≤⌊√X⌋. Weighted sums of 1_S may have either sign because G may change sign.',
        '**Abel and #125.** For a length-K tile or clipped tile write a_j for the channel, b_j for its physical Gram weight, '
        'and C_j=Σ_{i≤j}a_i. Then Σa_j b_j=C_{K−1}b_{K−1}+Σ_{j<K−1} C_j(b_j−b_{j+1}). '
        'A full aligned wOrth(d) tile with d∣W has C_j cycling through d−1,d−2,…,0. The sharp bound is '
        'W(d−1)max|Δb|/2; a linear b attains equality. Using max|C| alone with max|Δb| omits the summation. '
        'For b(t)=2 log(t)G(log t)/√t its derivative is 2t^(−3/2)[(1−log(t)/2)G(log t)+log(t)G′(log t)]. '
        'This gives an extra inverse address in the slope estimate relative to the amplitude envelope with G and G′ controlled. '
        'The #125 energy is Σ_q(hit_q−|R|/q)² on a stated unweighted set R. Distinct captured prime channels are orthogonal on a full frame, '
        'with squared norm W(p−1). A variable weight, a prime restriction or a clipped boundary changes the inner product. '
        'Converting that arithmetic energy to an operator bound needs a weighted transfer estimate.',
        '**Chirality.** Σ over primes decomposes additively across residue classes modulo 12, with 2 and 3 retained at their own addresses. '
        'On odd addresses χ₄ is ±1 and splits the two signs into disjoint supports. Multiplication by those indicator functions '
        'gives orthogonal projections in unweighted address space. The finite test-coordinate matrices are compressions against '
        'the physical kernels Gᵢⱼ(log n). Their ranges require a separate orthogonality or invariant-subspace identity; '
        'disjoint addresses alone do not imply that the matrix products vanish. The signed character twist is a different quadratic form.',
        '### Exact remaining all-support implication',
        'For support [−L,L] put X=exp(2L), F_g(n)=2 ln(n) G(ln n)/√n and P_g(b)=Σ_tail b(n)F_g(n). '
        'Let D(g)=W_pole+W_arch−W_even−W_odd3−W_prime,prefix−P_g(Φ), where W_odd3 denotes the odd-power term starting at depth 3. '
        'Then W(g)=D(g)−P_g(A_W)+P_g(1_S)−P_g(1_E). The necessary and sufficient one-sided inequality at each g is '
        '−P_g(1_S) ≤ D(g)−P_g(A_W)−P_g(1_E). It includes all uncaptured first owners, the clipped last tile, and any exceptional prime. '
        'Quantify over every L and every admissible g, using an anchor W=W(L) whose exact prefix and tail are both included. '
        'If an exact anchor makes S empty, the entire signed placement estimate moves into the other terms.',
        'Equivalently write W=D+R with R=−P_g(A_W)+P_g(1_S)−P_g(1_E). On a finite space with D positive definite '
        'the sharp PSD condition is λ_min(D^(−1/2) R D^(−1/2))≥−1. '
        'The stronger sufficient test ‖D^(−1/2) R D^(−1/2)‖<1 supplies strict positivity. '
        'Large positive perturbation eigenvalues are compatible with positivity. For indefinite D, test W directly against a positive '
        'reference Gram, or prove R(g)≥−D(g) on every vector. A positive auxiliary form chosen for whitening must be added and subtracted exactly. '
        'The full Weil criterion needs nonnegativity; a single strict constant uniform in all widths and dimensions is a stronger sufficient result.',
        'At fixed L the convolution Gram and the finite prime sum pass to limits under compact-support C¹ approximation. '
        'The arch numerator G(0)−G(x) is O(x) at zero, giving the same continuity. Use knot meshes tending to zero, enough translations to cover '
        'the physical interval, and density in the test space used by the chosen Weil criterion. The raw even generators here span finite sections. '
        'Pole-killed tests have both exponential moments zero, equal conditions in the even sector. The raw basis recovers that lost direction. '
        'If the criterion uses arbitrary real tests, an odd sector or a reduction to even tests must also be supplied. The same kernel tapes yield '
        'the odd-sector shifted Gram U_|i−j|−U_{i+j} for i,j≥1. Continuous variation of L with a fixed number of columns supplies no such density proof.',
        '**Quartet transfer.** In 16-M3 the six squared segments sum to 16γ²+4(2β−1)². The excess is positive for β≠1/2. '
        'For β>1/2 the map u(s)=1−1/s satisfies |u(s)|<1; the reflected partner lies on the opposite side. '
        'GRH48b transfers a positive Rayleigh bound with its stated hypotheses and its critical-line implication assumes the zeros already lie there. '
        'A reverse zero-exclusion argument needs the explicit-formula identity on a separating test class and an off-line witness with the entire '
        'remaining zero sum controlled. The quartet energy alone supplies no map from a finite Gram eigenvalue to a numerical exclusion region.',
        '**Promotion scope.** The finite-product expansion, clipped first-owner identity, weighted three-way split, Abel formula and the '
        'conditional whitening implication are direct candidates for formalization on arbitrary finite supports. The pinned #125, GRH8 and 16-M3 '
        'statements supply the indicated existing lemmas. The interval quadrature, tested dimensions and observed margins are Tier (C) evidence. '
        'The universal one-sided residual bound and transfer to a complete Weil test class remain mathematical hypotheses.'
    ]


def r34_weighted_tiles(X,W,src,tiles,weights,kernel_values):
    """Apply Abel to the actual weighted spline products at all 36 distinct entries."""
    audit = tiles['receipt']
    assert (X,W)==(audit['X'],audit['W']) and X<len(src['least'])
    weights = np.asarray(weights,dtype=np.float64)
    kernels = np.asarray(kernel_values,dtype=np.float64)
    assert weights.shape==(X-1,) and kernels.shape==(X-1,15)
    rad = audit['common_denominator']
    full,sliver = audit['tail_full_tiles'],audit['tail_sliver']
    i,j = np.triu_indices(8)
    start = min(max(W-2,0),X-1)
    # Each (i,j) uses exactly the U_{|i-j|}+U_{i+j} mirrored kernel.
    physical = np.take(kernels[start:],j-i,axis=1)+np.take(kernels[start:],i+j,axis=1)
    physical *= weights[start:,None]
    ncell = len(i)
    f = physical[:full*W].reshape(full,W,ncell)
    clip = physical[full*W:]
    assert len(clip)==sliver
    delta = np.diff(f,axis=1)
    if full:
        ad = np.abs(delta)
        variation = ad.sum(axis=1)
        slope = ad.max(axis=1,initial=0)
        del ad
    fm = np.where(i==j,1,2)
    def section_norm(a):
        return float(np.sqrt(np.dot(fm,a*a)))
    out = {}
    ints = tiles['numerators']
    orders = np.zeros((full,ncell))
    edge_orders = np.zeros(ncell)
    for name in ('first','second','higher','all'):
        if name=='all':
            num = ints['first'][start:]+ints['second'][start:]+ints['higher'][start:]
        else:
            num = ints[name][start:]
        direct = np.zeros((full,ncell))
        peak = None
        residual = 0.0
        comparisons = 0
        if full and np.any(num[:W]):
            a = num[:W].astype(np.float64)/rad
            c = np.cumsum(num[:W])
            assert c[-1]==0
            c = c[:-1].astype(np.float64)/rad
            direct = np.einsum('tjk,j->tk',f,a)
            abel = -np.einsum('tjk,j->tk',delta,c)
            bound = np.minimum(np.abs(c).max()*variation,np.abs(c).sum()*slope)
            residual = float(np.abs(direct-abel).max())
            scale = 1+np.abs(f).max()*np.abs(a).sum()
            assert residual<=128*np.finfo(float).eps*W*scale
            positive = bound>0
            comparisons = int(positive.sum())
            if comparisons:
                ratio = np.divide(np.abs(abel),bound,out=np.full_like(bound,-1),where=positive)
                tq,entry = np.unravel_index(int(np.argmax(ratio)),ratio.shape)
                best = float(ratio[tq,entry])
                assert best<=1+128*np.finfo(float).eps*W
                peak = dict(ratio=best,q=int(tq)+audit['first_tail_wave'],i=int(i[entry]),j=int(j[entry]),
                            weighted=float(direct[tq,entry]),bound=float(bound[tq,entry]))
        edge = np.zeros(ncell)
        edge_error = 0.0
        if sliver:
            a = num[full*W:].astype(np.float64)/rad
            c = np.cumsum(num[full*W:]).astype(np.float64)/rad
            edge = a @ clip
            abel = c[-1]*clip[-1]-c[:-1] @ np.diff(clip,axis=0)
            edge_error = float(np.abs(edge-abel).max())
            assert edge_error<=128*np.finfo(float).eps*sliver*(1+np.abs(clip).max()*np.abs(a).sum())
        total = direct.sum(axis=0)
        if name!='all':
            orders += direct
            edge_orders += edge
        out[name] = dict(full_weighted_upper=total.tolist(),sliver_weighted_upper=edge.tolist(),
            full_frobenius=section_norm(total),sliver_frobenius=section_norm(edge),
            nonzero_full_bounds=comparisons,tightest=peak,max_full_abel_error=residual,
            max_sliver_abel_error=edge_error)
    def on_tiles(a):
        body = a[:full*W].reshape(full,W)
        return np.einsum('tjk,tj->tk',f,body), a[full*W:] @ clip
    # Recover each full tile's prime matrix from independently summed DC, AC and LPF pieces.
    # The pointwise integer proof in r34_tiles covers arbitrary weights; these are its spline tests.
    fp,ep = on_tiles(src['is_prime'][start+2:X+1])
    fd,ed = on_tiles(ints['dc'][start:].astype(np.float64)/rad)
    fu,eu = on_tiles(ints['unanchored'][start:].astype(np.float64)/rad)
    errors = dict(full_orders=float(np.abs(orders-direct).max(initial=0)),
                  sliver_orders=float(np.abs(edge_orders-edge).max(initial=0)),
                  full_prime=float(np.abs(fp-(fd+orders+fu)).max(initial=0)),
                  sliver_prime=float(np.abs(ep-(ed+edge_orders+eu)).max(initial=0)))
    amp = 1+np.abs(physical).max(initial=0)
    assert max(errors.values())<=128*np.finfo(float).eps*W*W*amp
    return dict(X=X,W=W,full_tiles=full,sliver_rows=sliver,unique_entries=ncell,
                full_tile_entries=full*ncell,upper_order='row major, 0<=i<=j<8',
                max_reconstruction_errors=errors,channels=out)


def r34_quartet_controls():
    """Six index pairs, retaining multiplicities when the quartet lies on the line."""
    cases = []
    for b in (Fraction(1,3),Fraction(1,2),Fraction(3,4)):
        g = Fraction(12,5)
        pts = [(b,g),(b,-g),(1-b,g),(1-b,-g)]
        d = [(x-u)*(x-u)+(y-v)*(y-v) for t,(x,y) in enumerate(pts) for u,v in pts[t+1:]]
        excess = sum(d)-16*g*g
        assert len(d)==6 and excess==4*(2*b-1)*(2*b-1)
        sphere = ((b-1)*(b-1)+g*g)/(b*b+g*g)
        assert (sphere<1)==(2*b>1) and (sphere==1)==(2*b==1)
        cases.append(dict(beta=str(b),gamma=str(g),six_squared_segments=list(map(str,d)),
                          energy=str(sum(d)),excess=str(excess),u_squared=str(sphere)))
    return cases


def r34_disk_margins(margin=None, reference='G(0)', label=None):
    """Transport a finite certified Rayleigh value to the same test under #085."""
    b0 = Fraction(_r34_b7_integer(0)[0], math.factorial(7))
    b1 = Fraction(_r34_b7_integer(1)[0], math.factorial(7))
    ratios = [abs(Fraction(_r34_b7_integer(0)[order] * math.factorial(order),
                           math.factorial(7)) / b0) for order in (2, 4, 6)]
    # Direct L² integration of the squared cubic derivatives independently checks the B7 signs.
    energies = []
    for order in range(4):
        degree = 3 - order
        energy = Fraction(0)
        for seg in range(-2, 2):
            cs = [Fraction(math.comb(degree,j) *
                    sum(((-1 if k % 2 else 1) * math.comb(4,k) *
                         math.prod([seg + 2 - k] * (degree - j)) for k in range(seg + 3))),
                    math.factorial(degree)) for j in range(degree + 1)]
            energy += sum((v * w / (i + j + 1) for i,v in enumerate(cs) for j,w in enumerate(cs)), Fraction(0))
        energies.append(energy)
        raw = Fraction(_r34_b7_integer(0)[2 * order] * math.factorial(2 * order), math.factorial(7))
        assert energy == (-raw if order % 2 else raw)
    assert energies[0] == b0 and [q / b0 for q in energies[1:]] == ratios
    a, b, c = ratios
    profile_area = sum((Fraction(coeff, (degree + 1) * math.factorial(7))
                        for j in range(4) for degree, coeff in enumerate(_r34_b7_integer(j))), Fraction(0)) / b0
    assert profile_area == Fraction(1, 2) / b0 == Fraction(315, 302)
    def upper_at(h):
        hh = h * h
        deviation = 16 * a / hh + 32 * b / (hh * hh)
        gradient = a / hh + 8 * b / (hh * hh) + 16 * c / (hh * hh * hh)
        return 17 * gradient - profile_area * h + (8 * h + 20) * deviation
    # h^6 F(h), evaluated at rationals to bracket the unique positive zero of F.
    polynomial = (-profile_area,0,128*a,337*a,256*b,776*b,0,272*c)
    def sign_polynomial(t):
        value = Fraction(0)
        for coeff in polynomial:
            value = value * t + coeff
        return value
    scale = 1 << 48
    lo, hi = 0, scale
    while sign_polynomial(Fraction(hi,scale)) > 0:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if sign_polynomial(Fraction(mid,scale)) > 0:
            lo = mid
        else:
            hi = mid
    bracket = [Fraction(lo,scale),Fraction(hi,scale)]
    assert sign_polynomial(bracket[0]) > 0 and sign_polynomial(bracket[1]) <= 0
    first_integer = lo // scale + 1
    if sign_polynomial(first_integer) >= 0:
        first_integer += 1
    assert sign_polynomial(first_integer - 1) >= 0 > sign_polynomial(first_integer)
    upper = upper_at(first_integer)
    assert [b1 / b0, a, b, c] == [Fraction(1191,2416),Fraction(210,151),
                                   Fraction(840,151),Fraction(6300,151)]
    assert upper == Fraction(-18146513, 15288750) and upper_at(20) == Fraction(-63923769,6040000)
    # Evaluate #085, its reflected source and the six-edge excess over rationals.
    controls = []
    for beta, gamma in ((Fraction(1,2), Fraction(1)), (Fraction(3,4), Fraction(1)),
                        (Fraction(1,4), Fraction(1))):
        n = beta * beta + gamma * gamma
        u, v = 1 - beta / n, gamma / n
        r2 = u * u + v * v
        invden = (1-u)*(1-u)+v*v
        partner_n = (1-beta)*(1-beta)+gamma*gamma
        assert (u/r2,v/r2) == (1-(1-beta)/partner_n, gamma/partner_n)
        assert (1-r2)/invden == 2*beta-1
        excess = 4*(2*beta-1)*(2*beta-1)
        controls.append([str(beta),str(gamma),str(u),str(v),str(r2),str(excess)])
    if isinstance(margin, (Fraction,np.generic)):
        margin = str(margin) if isinstance(margin,Fraction) else margin.item()
    out = {'reference':reference,'label':label,'given_Rayleigh_margin':margin,
           'transport':'W_disk(H_g)=W_real(g); the given lower endpoint uses the same pulled-back reference quadratic form.',
           'quartet_controls_beta_gamma_Re_u_Im_u_norm2_excess':controls,
           'powered_obstruction':{'basis':['A','B'],'central_column':0,'all_h_at_least':first_integer,
             'normalized_upper':str(upper),'all_h_at_least_20_upper':str(upper_at(20)),
             'negative_slope_asymptotic_upper':str(-profile_area),'exact_normalized_limit':str(-profile_area),
             'positive_root_enclosure':list(map(str,bracket)),'positive_root_ticks':[lo,hi],
             'root_tick_unit':scale,'h6F_coefficients_descending':list(map(str,polynomial)),
             'root_condition':'F(h)<0 above the unique positive root; first integer with F(h)<0 is derived by exact signs.',
             'B7_at_0':str(b0),'B7_at_1':str(b1),'derivative_energy_ratios':list(map(str,ratios))}}
    if reference == 'G(0)':
        out['disk_reference']='(1/(8π)) integral_0^{2π} |H_g(exp(iθ))|² / sin²(θ/2) dθ'
    return out


def r34_disk_notes():
    return [
        '### An all-support counterexample for the archimedean form minus the two powered channels',
        'Take the central raw cardinal cubic b_h(x)=B₃(x/h), or the central pole-killed g_h=b_h″−b_h/4. '
        'Let G=g_h⋆g̃_h, C=G(0)=‖g_h‖² and h>0. Both central columns occur in every tested dimension. '
        'A doubled central generator has the same normalized Rayleigh value. The following bound holds for every h≥15, '
        'including widths between sampling points: (W_arch−W_even−W_odd3)/C ≤ −18146513/15288750 < −1.18. '
        'For every h≥20 the upper bound improves to −63923769/6040000 < −10.58. '
        'The limit after division by h is exactly −315/302. This disproves an all-support '
        'positive lower bound for this partial form separately on each basis. It leaves the full Weil form a separate question.',
        'Write K(t)=B₇(t)/B₇(0). The eightfold box convolution is nonnegative, symmetric and decreasing on [0,4]. '
        'This last property follows by differentiating the next box convolution into the difference of its two translated endpoints. '
        'Thus K(t)≥r=B₇(1)/B₇(0)=1191/2416 on 0≤t≤1. The raw normalized autocorrelation is exactly K(x/h). '
        'For the killed test G(x)/h=B₇(t)/16−B₇″(t)/(2h²)+B₇⁽⁴⁾(t)/h⁴. '
        'The positive derivative energies of the cubic divided by ‖B₃‖² are a=210/151, b=840/151, c=6300/151 '
        'at orders 1,2,3. They follow from (−1)ʲ B₇⁽²ʲ⁾(0)/B₇(0). Shifted autocorrelations of a derivative '
        'are bounded by their value at zero. Since C≥hB₇(0)/16, |G(x)/C−K(x/h)|≤E=16a/h²+32b/h⁴ everywhere.',
        'The identity 1−G(x)/C=‖g_h−T_x g_h‖²/(2C) bounds this quantity between zero and x²‖g_h′‖²/(2C). '
        'Integration by parts gives ‖g_h′‖²/C≤J=a/h²+8b/h⁴+16c/h⁶ on both bases. '
        'The integral of x² exp(−x/2)/(1−exp(−2x)) on the positive ray is 2Σ_{k≥0}(2k+1/2)⁻³<17 '
        'by an integral bound for Σ_{k≥1}k⁻³. Therefore 0≤W_arch/C−(ψ(1/4)−lnπ)≤17J. '
        'The limiting constant is less than −4, by ψ(1/4)=−γ−π/2−3ln2 with ln2>2/3 and lnπ>1. '
        'For the raw test alone, nonnegative kernels plus J=a/h² already force negativity for every h≥3.',
        'Factorial valuations give exactly ln(M!)=Σ_{m≤M}Λ(m)⌊M/m⌋. Consequently ln(M!)/M≤ΣΛ(m)/m≤2ln(M!)/M. '
        'The lower comparison ln(M!)/M≥ln M−1 follows by integrating ln t. For M=⌊exp(ht/2)⌋ define '
        'S(t)=Σ_{m≤M}Λ(m)/m≥ht/2−2, because ⌊v⌋≥v/2 for v≥1. Abel summation against the full decreasing K gives '
        '2∫₀⁴K dS=2∫₀⁴S(−dK)≥h∫₀⁴K(t)dt−4, using K(4)=0, K(0)=1 and S(0)=0. '
        'The area is 1/[2B₇(0)]=315/302 by unit mass and even symmetry, also checked by exact knot integration. '
        'The full even-depth channel has m≤⌊exp(2h)⌋; replacing K with G/C therefore gives '
        'W_even/C≥(315/302)h−4−8hE. For the odd depths at least three the total absolute scalar weight '
        'is ≤4Σ_{n≥2}ln(n)n^(−3/2)<20 by the integral test. Since K≥0, this yields W_odd3/C≥−20E. '
        'Combining gives the upper bound 17J−(315/302)h+(8h+20)E, strictly decreasing in h. '
        'For the pole-killed test, full positivity would therefore require the signed depth-one prime term divided by C '
        'to lie at or below this negative bound along the same dilations. All comparisons use only physical prime-power '
        'weights, factorial valuations and compact spline energies.',
        'In expanded form F(h)=−Ah+128a/h+337a/h²+256b/h³+776b/h⁴+272c/h⁶ with A=315/302. '
        'It decreases strictly from positive infinity to negative infinity. The general condition for the negative certificate '
        'is h above its unique positive zero. The receipt brackets this zero between adjacent rational ticks of size 2⁻⁴⁸ '
        '(approximately 14.47751180280436) by using exact signs of h⁶F(h). The first integer above it is 15.',
        'The matching bound comes from factorials at adjacent dyadic addresses. Put Ψ(M)=Σ_{m≤M}Λ(m). '
        'Every pᵉ in (2^(j−1),2^j] contributes ln p to ln binom(2^j,2^(j−1)) by its factorial valuation; '
        'all other valuation summands are nonnegative. The binomial is at most 2^(2^j). Summing these dyadic bounds '
        'gives Ψ(M)≤4M ln2 for all M≥1. The identity for ln(M!) then yields '
        '0≤Σ_{m≤M}Λ(m)/m−ln(M!)/M=M⁻¹Σ_{m≤M}Λ(m){M/m}≤4ln2, with braces denoting fractional part. '
        'For M=⌊exp(ht/2)⌋ the floor error satisfies 0≤ht/2−ln M<ln(1+1/M)≤ln2. Consequently '
        'ht/2−1−ln2≤S(t)≤ht/2+4ln2. Abel summation now places the normalized raw even-depth sum in '
        '[Ah−2(1+ln2), Ah+8ln2]. Passing to the killed normalized profile adds at most 8hE to either error. '
        'The odd-depth contribution is bounded absolutely by 20 since |G(x)|≤C, and the arch contribution converges '
        'to ψ(1/4)−lnπ. Thus (W_arch−W_even−W_odd3)/(hC) tends to −A on each basis. This argument derives '
        'both bounds directly from factorial valuations and introduces no prime distribution assumption.',
        '### Transport of the finite Rayleigh inequality to the #085 circle',
        'Define T_g(s)=∫g(x) exp((s−1/2)x)dx and H_g(u)=T_g(1/(1−u)). At finite s≠0 the coordinate u=1−1/s '
        'satisfies 1−|u|²=(2Re(s)−1)/|s|². The critical line maps to the circle excluding the point u=1 at infinity. '
        'A quartet in s maps to u, its conjugate, its reciprocal and the reciprocal conjugate. The explicit-formula '
        'zero term T_g(s) times the conjugate of T_g(1−conj(s)) becomes H_g(u) times the conjugate of H_g(1/conj(u)). '
        'Only on the equator do those two evaluation points coincide. Their off-circle product can have either real sign.',
        'On u=exp(iθ), s=1/2+(i/2)cot(θ/2) with |dt/dθ|=1/[4sin²(θ/2)]. Plancherel gives '
        'C=G(0)=(1/8π)∫₀²π |H_g(exp(iθ))|²/sin²(θ/2) dθ. Hence every certified bound '
        'W(g)≥λG(0) is exactly the same bound on its stated disk-test span with this weighted equator norm. '
        'A bound relative to another Gram uses the pullback of that particular Gram. The six-edge excess in these coordinates is '
        '4(1−|u|²)²/|1−u|⁴, equal to 4(2β−1)². A spectral lower endpoint for the whole tested form yields no individual '
        'bound on |u| without a separating test and control of the remaining spectral contributions.'
    ]


def r34_scaling_notes():
    return [
        '### A negative direction for the original DC on widening compact splines',
        'Let B₃ be the centered unit-mass cardinal cubic and B₇=B₃∗B₃. The raw central coordinate c=e₀ '
        'has g(t)=2B₃(t/h), G(x)=4hB₇(x/h) and positive half-support H=4h. Eight box convolutions give the '
        'bilateral tilt M(s)=∫G(x)exp(sx)dx=4h²[sinh(sh/2)/(sh/2)]⁸. The paired pole P=2M(1/2) is '
        'asymptotic to 2048 exp(2h)/h⁶. Its exact tilted mean M′(1/2)/M(1/2)=4h coth(h/4)−16 '
        'includes the endpoint taper.',
        'Fix W≥2, put Φ=φ(W)/W, and let f(t)=2log(t)G(log t)/√t. The spline satisfies ‖G‖∞=O(h) '
        'and ‖G′‖∞=O(1), hence ∫₁^∞|f′|=O(h) for h≥1 by differentiation. This total variation bounds '
        'the unit-interval sum–integral error. Omitting t<W costs O_W(h). Changing variables gives '
        '∫₁^∞f(t)dt=2∫₀ᴴ x exp(x/2)G(x)dx=2M′(1/2)+O(h) since the negative half-line costs O(h). '
        'The arch is O(h) using the bounded slope in its difference integral near zero and the integrable tail beyond one. '
        'The prime prefix costs O_W(h). All higher powers together cost O(h(1+H²)) by Σ_{e≥2}p^(−e/2)≤1/[p(1−1/√2)] '
        'and Σ_{2≤m≤exp(H/2)}(log m)/m=O(1+H²). Therefore the original DC obeys '
        'D/P=1−Φ[4h coth(h/4)−16]+o_W(1)→−∞. This holds for every fixed anchor on the lab scaling h=ln X/18.',
        'The periodic anchor-clear indicator minus Φ has partial sums bounded by W. Abel bounds its weighted sum '
        'by O_W(h). For the true prime term, primes in (m,2m] divide the central binomial coefficient, hence '
        'θ(2m)−θ(m)≤2m log 2. Dyadic summation yields θ(t)=Σ_{p≤t}log p≤4t log 2. Here U(t)=G(log t)/√t '
        'decreases on t≥1 because convolution with a centered box preserves evenness and monotonicity on the '
        'positive axis. Summation by parts bounds 2Σ_p(log p)U(p) by 8log 2 [U(1)+∫₁^∞U]=O(P). '
        'The exact source/cofactor identity now gives composite debit divided by P equal to '
        'Φ[4h coth(h/4)−16]+O_W(1), while the weighted periodic AC divided by P vanishes.',
        '**Growing lcm anchors.** Take primes p→∞, B=p−1, W=lcm(1,…,B), M=⌊√p⌋, X=MW, H=ln X and h=H/18. '
        'The next lcm is pW>X, so W is the actual largest lcm anchor. For each prime ℓ, each factorial floor '
        'subtraction in the valuation of binom(B−1,k) is 0 or 1 and at most ⌊log_ℓ B⌋ levels contribute. '
        'Thus binom(B−1,k) divides W, and its largest value is at least 2^(B−1)/B. This gives '
        'ln W≥(B−1)ln 2−ln B. To bound Φ from below retain 1/2 and multiply by (1−1/n) over all odd n from 3 '
        'through B. Since log(1−1/n)≥−1/(n−1), the harmonic sum yields Φ≥1/(2√(eB)). Consequently ΦH→∞ '
        'and ln M<h eventually.',
        'The raw m=8 coordinate c=e₇ has G(x)=h[2B₇(x/h)+B₇(x/h−14)+B₇(x/h+14)]≥0. Its pole '
        'P=2h²[2+2cosh(7h)][sinh(h/4)/(h/4)]⁸ is asymptotic to 512√X/h⁶. For 0≤y≤h the outer limb '
        'is exactly G(H−y)=y⁷/(7!h⁶). The interval [Xexp(−2),Xexp(−1)] lies in the tail eventually and '
        'contains at least a fixed positive multiple of X integers. Its contribution to the Φ term is '
        'at least c ΦH√X/h⁶ for an absolute c>0. The arch is O(h) by the same spline bounds. The prefix '
        'and all higher powers enter D with a minus sign and are nonnegative on this ray. '
        'Hence D/P≤1−c′ΦH+o(1)→−∞ along these growing anchors.',
        'The physical tail [W,X] lies entirely on the outer limb. For large W its weight '
        'f(t)=2log(t)(H−log t)⁷/(7!h⁶√t) is nonnegative and decreasing. On any integer interval the '
        'anchor-clear count differs from Φ times its length by at most 2·2^ω(W), by expanding the product '
        'of distinct source pulses and bounding each floor error. Since 2≤ℓ^(1/4) for primes ℓ≥16, '
        '2^ω(W)≤C W^(1/4). Abel bounds the absolute weighted periodic AC by 2·2^ω(W) f(W)=o(1). '
        'The same θ bound for decreasing U gives a tail prime bound C[WU(W)+∫_W^X U]=O(P), since '
        '∫_W^X U≤P/2 and WU(W)/P=O((ln M)⁷/√M)→0. Thus the exact composite debit satisfies '
        'debit/P≥c′ΦH−O(1)→∞. Each address has one source d∤W and one anchor-clear physical cofactor u '
        'whose least factor is at least d. This argument gives a negative direction for the original DC. '
        'Finite cells also refute blanket positivity of the owner-centered DC. An adaptive choice of '
        'positive metric and the one-sided signed inequality for the full Weil form remain open.'
    ]


# R34_ARCH_SECTION

from mpmath.ctx_iv import MPIntervalContext


@lru_cache(maxsize=1)
def _arch_iv34():
    iv = MPIntervalContext()
    iv.dps = 45
    return iv


@lru_cache(maxsize=8)
def _arch_environment34(panels=6):
    iv = _arch_iv34()
    degree = 24
    if not isinstance(panels, int) or panels < 6 or panels % 6:
        raise ValueError('Expected six panels per analytic disk subdivision.')
    # The exact normalized integral of each rational Lagrange cardinal.
    weights = []
    for i in range(degree + 1):
        coeff, denom = [1], 1
        for j in range(degree + 1):
            if i == j:
                continue
            coeff = ([-j * coeff[0]] +
                     [coeff[k - 1] - j * coeff[k] for k in range(1, len(coeff))] +
                     [coeff[-1]])
            denom *= i - j
        total, term = Fraction(0), 1
        for k, c in enumerate(coeff):
            total += Fraction(term * c, (k + 1) * denom)
            term *= degree
        weights.append(total)
    assert sum(weights) == 1
    for k in range(degree + 1):
        assert sum(w * math.prod([Fraction(j, degree)] * k)
                   for j, w in enumerate(weights)) == Fraction(1, k + 1)
    full = [Fraction(0)] * (panels * degree + 1)
    for panel in range(panels):
        for j, w in enumerate(weights):
            full[panel * degree + j] += w / panels
    nodes = []
    for i, w in enumerate(full):
        v = iv.mpf(i) / (panels * degree)
        term = iv.mpf(w.numerator) / w.denominator
        moments = [term]
        for _ in range(7):
            moments.append(moments[-1] * v)
        nodes.append((v, moments))
    # Each segment has J=panels/6 disk subdivisions of analytic radius h/J.
    rho = Fraction(1, 12)
    error = (1 + sum(map(abs, weights))) * math.prod([rho] * (degree + 1)) / (1 - rho)
    return iv, nodes, iv.mpf(error.numerator) / error.denominator


@lru_cache(maxsize=7)
def _arch_moments34(X):
    if not isinstance(X, (int, np.integer)) or X < 2:
        raise ValueError('A positive Weil width requires an integer horizon X≥2.')
    X = int(X)
    iv = _arch_iv34()
    h = iv.log(X) / 18
    subdivisions = int(h.b) + 1
    radius = h / subdivisions
    assert radius.b <= 1
    panels = 6 * subdivisions
    iv, nodes, error = _arch_environment34(panels)
    zero = iv.mpf(0)
    moments = []
    for segment in range(18):
        arch, pole = [zero] * 8, [zero] * 8
        for i, (v, powers) in enumerate(nodes):
            x = h * (segment + v)
            q = iv.exp(-x / 2)
            if segment == 0 and i == 0:
                kernel = iv.mpf(1)
            else:
                kernel = 2 * q / (1 - q * q * q * q)
                if segment == 0:
                    kernel *= x
            pole_kernel = 2 * (q + 1 / q)
            for j, w in enumerate(powers):
                arch[j] += kernel * w
                pole[j] += pole_kernel * w
        moments.append(([h * t for t in arch], [h * t for t in pole]))
    # Beyond 18h the spline is zero and only G(0) survives in the arch integral.
    square = X * X
    tail_ratio = iv.mpf(1) / square
    tail_terms, denominator = 0, 1
    while denominator < (1 << 150):
        denominator *= square
        tail_terms += 1
    term, series = iv.mpf(1), zero
    for n in range(tail_terms):
        series += term / (4 * n + 1)
        term *= tail_ratio
    tail = 4 / iv.sqrt(X) * (series + iv.mpf([0, 1]) * term / ((4 * tail_terms + 1) * (1 - tail_ratio)))
    arch_dc = -iv.euler - iv.pi / 2 - 3 * iv.log(2) - iv.log(iv.pi) + tail
    arch_bound = 2 / (1 - iv.exp(-radius / 6))
    pole_bound = 4 * iv.exp((18 * h + radius) / 2)
    return iv, h, moments, error * h, arch_dc, arch_bound, pole_bound, panels, tail_terms


def _arch_center34(iv, val):
    mid = float(val.mid)
    if not math.isfinite(mid):
        raise OverflowError('The certified interval center exceeds binary64 output range.')
    exact_radius = abs(val - iv.mpf(mid)).b
    radius = math.nextafter(float(exact_radius), math.inf) if exact_radius > 0 else 0.0
    if not math.isfinite(radius):
        raise OverflowError('The certified interval radius exceeds binary64 output range.')
    return mid, radius


def r34_arch(X, h, basis):
    """Certified real arch, paired pole and Gram at h=ln(X)/18."""
    iv, width, moments, unit_error, dc, arch_bound, pole_bound, panels, tail_terms = _arch_moments34(X)
    declared_width = float(width.mid)
    if not math.isfinite(h) or abs(h - declared_width) > math.ulp(declared_width):
        raise ValueError('h must be the specified physical width.')
    zero, symm = iv.mpf(0), iv.mpf([-1, 1])
    out = {key: [] for key in ('arch', 'pole', 'gram', 'arch_errors', 'pole_errors', 'gram_errors')}
    pole_checks, pole_resid, arch_quadrature = [], [], []
    q = iv.exp(width / 4)
    transform = math.prod([(q - 1 / q) / (width / 2)] * 8)
    for k in range(15):
        value0 = r34_kernel_coeff(width, basis, k, 0)[0]
        A, P = dc * value0, zero
        AE, PE = zero, zero
        for j, (ma, mp) in enumerate(moments):
            tape = r34_kernel_coeff(width, basis, k, j)
            scale = sum((abs(c) * (1 << i) for i, c in enumerate(tape)), zero)
            P += sum((c * b for c, b in zip(tape, mp)), zero)
            PE += unit_error * pole_bound * scale
            if j:
                A += value0 * ma[0] - sum((c * b for c, b in zip(tape, ma)), zero)
                AE += unit_error * arch_bound * (abs(value0) + scale)
            else:
                # (G(0)-G(x))/x at x=0 is a polynomial in v on the first segment.
                poly = [-c / width for c in tape[1:]]
                A += sum((c * b for c, b in zip(poly, ma)), zero)
                AE += unit_error * 4 * sum((abs(c) * (1 << i) for i, c in enumerate(poly)), zero)
        arch_quadrature.append(float(AE.b))
        A += symm * AE
        if _r34_basis_name(basis) == 'A':
            closed_pole = zero
        else:
            e = iv.exp(k * width / 2)
            closed_pole = 2 * width * width * (e + 1 / e) * transform
        diff = P + symm * PE - closed_pole
        pole_checks.append(bool(diff.a <= 0 and diff.b >= 0))
        pole_resid.append(float(abs(P - closed_pole).b))
        for name, value in [('arch', A), ('gram', value0), ('pole', closed_pole)]:
            mid, err = _arch_center34(iv, value)
            out[name].append(mid)
            out[name + '_errors'].append(err)
    for name in ('arch', 'gram', 'pole'):
        out[name] = np.asarray(out[name], dtype=float)
        out[name + '_error'] = max(out[name + '_errors'])
    out['pole_quadrature_matches'] = all(pole_checks)
    out['pole_quadrature_residual_max'] = max(pole_resid)
    out['kernel_quadrature_remainder_max'] = max(arch_quadrature)
    out['quadrature_panels_per_segment'] = panels
    out['arch_geometric_tail_terms'] = tail_terms
    return out


def _r34_root_sources(R):
    mu, owner = [0, 1][:R + 1], [0, 0][:R + 1]
    for m in range(2, R + 1):
        # Division-difference first incidence retrieves the earlier prime source.
        p = next((q for q in range(2, math.isqrt(m) + 1)
                  if m // q - (m - 1) // q), m)
        rest = m // p
        mu.append(0 if rest // p - (rest - 1) // p else -mu[rest])
        owner.append(p if rest == 1 or owner[rest] == p else 0)
    return mu, owner


def _r34_jacobi_enclosure(t, tail_bits=150):
    """Direct positive theta series with an explicit absolute error budget."""
    iv = _arch_iv34()
    if not t > 0 or not isinstance(tail_bits,int) or tail_bits < 1:
        raise ValueError('Jacobi evaluation requires positive temperature and positive precision.')
    tolerance = iv.mpf(1) / (1 << tail_bits)
    def tail(cut):
        first = cut + 1
        spacing = 2 * first + 1
        return 2 * iv.exp(-iv.pi * t * first * first) / (-iv.expm1(-iv.pi * t * spacing))
    cut = 0
    bound = tail(cut)
    while bound.b > tolerance:
        cut = 2 * cut + 1
        bound = tail(cut)
    value = 1 + 2 * sum((iv.exp(-iv.pi * t * m * m) for m in range(1, cut + 1)), iv.mpf(0))
    return value + iv.mpf([0, 1]) * bound, cut


def r34_theta_controls(X=60060):
    """All-square Jacobi identity and finite dilation projection to weighted prime powers."""
    iv = _arch_iv34()
    R = math.isqrt(X)
    mu, owner = _r34_root_sources(R)
    logs = {p: iv.log(p) for p in set(owner) if p}
    rows = []
    for nt, dt in ((1, 8), (1, 3), (1, 1), (4, 3)):
        t = iv.mpf(nt) / dt
        theta, cut = _r34_jacobi_enclosure(t)
        dual, dual_cut = _r34_jacobi_enclosure(1 / t)
        jac_diff = theta - dual / iv.sqrt(t)
        samples = [iv.exp(-iv.pi * t * m * m) for m in range(R + 1)]
        raw = sum(samples[1:], iv.mpf(0))
        direct = sum((logs[owner[m]] * samples[m] for m in range(2, R + 1) if owner[m]), iv.mpf(0))
        dilated = {}
        for u in range(2, R + 1):
            if owner[u]:
                block = iv.mpf(0)
                for d in range(1, R // u + 1):
                    if not mu[d]:
                        continue
                    step = u * d
                    if step not in dilated:
                        dilated[step] = sum((samples[step * j] for j in range(1, R // step + 1)), iv.mpf(0))
                    block += mu[d] * dilated[step]
                dilated[-u] = block * logs[owner[u]]
        dd = sum((v for i, v in dilated.items() if i < 0), iv.mpf(0)) - direct
        def pair(x):
            mid, rad = _arch_center34(iv, x)
            return [mid, rad]
        rows.append({'t': [nt, dt], 'positive_and_reciprocal_theta_cuts':[cut, dual_cut],
                     'universal_Jacobi': pair(theta), 'finite_positive_squares':pair(raw),
                     'weighted_even_powers':pair(direct), 'Jacobi_difference':pair(jac_diff),
                     'signed_dilation_difference':pair(dd), 'Jacobi_overlap':bool(jac_diff.a <= 0 <= jac_diff.b),
                     'dilation_overlap':bool(dd.a <= 0 <= dd.b), 'separated':bool(raw.a > direct.b)})
    return {'X': X, 'max_root': R, 'theta_cut':max(max(t['positive_and_reciprocal_theta_cuts']) for t in rows),
            'theta_tail_bits':150, 'rows':rows, 'positive_square_measure_includes_unit':True,
            'checks':{'Jacobi_theta_reciprocity':all(t['Jacobi_overlap'] for t in rows),
            'signed_dilations_reconstruct_weighted_square':all(t['dilation_overlap'] for t in rows),
            'universal_and_prime_square_values_separated' if R else 'both_finite_square_measures_empty':
                all(t['separated'] for t in rows) if R else all(t['finite_positive_squares']==t['weighted_even_powers']==[0,0] for t in rows)}}


def r34_theta_spline(X, src, physical_logs, kernel_values, basis, h):
    """The universal-square chart and an independent signed Poisson dilation of each Weil entry."""
    if not isinstance(X, (int, np.integer)) or X < 2:
        raise ValueError('A positive Weil width requires an integer horizon X≥2.')
    iv = _arch_iv34()
    width = iv.log(X) / 18
    R = math.isqrt(X)
    mu, owner = _r34_root_sources(R)
    assert len(physical_logs) == X - 1 and kernel_values.shape == (X - 1, 15)
    assert all(int(src['prime'][m]) == owner[m] and int(src['prime'][m * m]) == owner[m]
               for m in range(2, R + 1))
    zero, one = iv.mpf(0), iv.mpf(1)
    logs = [zero] + [iv.log(i) for i in range(1, R + 1)]
    def outward(x):
        upper = abs(x).b
        return math.nextafter(float(upper), math.inf) if upper > 0 else 0.0
    xerr = max((outward(2 * logs[m] - float(physical_logs[m * m - 2])) for m in range(2, R + 1)), default=0.0)
    herr = outward(width - float(h))
    kerr = r34_kernel_error(h, basis, xerr, herr)
    universal, direct = [zero] * 15, [zero] * 15
    lambda_sum, unit_sum = zero, zero
    independent = {}
    tape = {}
    for m in range(2, R + 1):
        weight = 2 * one / m
        unit_sum += weight
        amp = logs[owner[m]] if owner[m] else zero
        lambda_sum += weight * amp
        phase = 2 * logs[m] / width
        # A true integer knot needs only its exact polynomial endpoint.
        if int(phase.a) != int(phase.b):
            knot = int(phase.b)
            if math.prod([m * m] * 18) == math.prod([X] * knot):
                phase = iv.mpf(knot)
        segs = range(max(0, int(phase.a)), min(18, int(phase.b)) + 1)
        direct_row = []
        for k in range(15):
            kernel = iv.mpf(float(kernel_values[m * m - 2, k]))
            universal[k] += kernel * weight
            direct[k] += kernel * weight * amp
            candidates = []
            for s in segs:
                if s == 18:
                    candidates.append(zero)
                    continue
                if (k,s) not in tape:
                    tape[k,s] = r34_kernel_coeff(width, basis, k, s)
                candidates.append(_r34_poly_eval(tape[k,s],phase - s))
            hull = iv.mpf([min(x.a for x in candidates),max(x.b for x in candidates)])
            direct_row.append(hull * weight)
        independent[m] = direct_row
    dil = {}
    for u in range(2, R + 1):
        if owner[u]:
            for d in range(1, R // u + 1):
                if mu[d]:
                    a = u * d
                    dil[a] = dil.get(a, zero) + mu[d] * logs[owner[u]]
    signed = [zero] * 15
    for a, amplitude in dil.items():
        rows = [independent[a * j] for j in range(1, R // a + 1)]
        for k in range(15):
            signed[k] += amplitude * sum((row[k] for row in rows), zero)
    symm = iv.mpf([-1, 1]) * iv.mpf(kerr)
    raw_boxes = []
    for k, a in enumerate(universal):
        angle_sum = sum((row[k] for row in independent.values()), zero)
        physical = a + symm * unit_sum
        lo, hi = max(angle_sum.a, physical.a), min(angle_sum.b, physical.b)
        assert lo <= hi
        raw_boxes.append(iv.mpf([lo, hi]))
    raw_bounds = [_arch_center34(iv, a) for a in raw_boxes]
    tracked = [v + symm * lambda_sum - z for v,z in zip(direct,signed)]
    unweighted_difference = [_arch_center34(iv, a - z) for a,z in zip(raw_boxes,signed)]
    return {'universal':np.asarray([c for c,e in raw_bounds]),
            'universal_error':max(e for c,e in raw_bounds),
            'receipt':{'max_root':R,'universal_excludes_unit':True,
                'x_abs_error':xerr,'h_abs_error':herr,'endpoint_kernel_radius':kerr,
                'matched_coordinates':sum(bool(v.a<=0<=v.b) for v in tracked),
                'signed_dilation_check':all(bool(v.a<=0<=v.b) for v in tracked),
                'max_center_discrepancy':max(outward(v-z) for v,z in zip(direct,signed)),
                'max_tracked_difference_bound':max(outward(v) for v in tracked),
                'signed_weighted_centers_and_radii':[_arch_center34(iv,v) for v in signed],
                'universal_minus_weighted_centers_and_radii':unweighted_difference,
                'universal_confirmed_by_both_spline_evaluations':True,'exact_signed_divisor_groups':len(dil)}}


def r34_arch_notes():
    return [
        'Each spline segment uses its exact degree-seven tape at the interval width h=ln(X)/18. '
        'For the first segment we divide its polynomial difference G(0)−G(x) by x symbolically. '
        'The remaining regular factor x exp(x/2)/sinh(x) has removable value 1. '
        'Beyond ln X the arch tail is (4G(0)/√X) Σ X^(−2n)/(4n+1). The first K terms are used, where X^(2K)≥2¹⁵⁰, '
        'with the remaining positive series bounded by X^(−2K)/[(4K+1)(1−X⁻²)].',
        'Choose J=floor(h_upper)+1 and analytic disk radius R=h/J≤1. Each segment has 6J equal panels and rational '
        '25-node Lagrange weights verified on all monomials through degree 24. The sample radius divided by R is exactly 1/12. '
        'If the integrand has modulus ≤M on that disk, '
        'the integral error per unit length is ≤(1+Σ|wᵢ|) M (1/12)²⁵/(1−1/12), by Taylor truncation and polynomial exactness. '
        'There |v|≤2. On the first segment put x=t+iy, |y|≤1. The identity |sinh x|²=sinh²t+sin²y and |sin y|≥5|y|/6 '
        'give |x exp(x/2)/sinh x|≤6exp(1/2)/5 for t≤1. For t≥1 it is at most 2(t+1)exp(−t/2)/(1−exp(−2))<4. '
        'Every later disk has Re(x)≥R/12, giving kernel bound 2/(1−exp(−R/6)). Real interval rounding uses 45 decimal digits. '
        'All entry radii include conversion to the stored binary64 centers.',
        'The independent paired-pole transform of B is 4h² cosh(kh/2) [sinh(h/4)/(h/4)]⁸. '
        'For A, integration by parts at both Laplace frequencies gives exact zero. Both values are checked against the physical knot integrals.',
        'The universal positive-square Jacobi test uses Θ(t)=1+2Σ exp(−πtm²), with Θ(t)=Θ(1/t)/√t. '
        'At each positive temperature the omitted tail after K is at most 2exp(−πt(K+1)²)/(1−exp(−πt(2K+3))); '
        'the direct and reciprocal series each stop when their bound is at most 2⁻¹⁵⁰. '
        'The finite weighted even-prime-power measure on n=m² has root amplitude Λ(m). Its independent signed dilation check '
        'uses Σ_u Λ(u) Σ_d μ(d) Σ_l f((udl)²) with udl≤⌊√X⌋. The inner divisor sum isolates l=d=1 after grouping by dl. '
        'This reconstructs the weighted square pulse for arbitrary scalar samples f and distinguishes it from the single universal theta measure.',
        'For each of the 15 spline kernels U, set F(t)=2U(2 ln|t|)/|t| for t≠0 and F(0)=0. '
        'It is real, even, compactly supported away from zero and C², including at the support boundaries. '
        'With Fourier convention exp(−2πiξt), the universal positive-square sum at dilation a is '
        'Σ_{j≥1}F(aj)=[a⁻¹Σ_k F̂(k/a)−F(0)]/2. Two integrations by parts give absolute convergence of the dual series. '
        'This is the Poisson formula whose Gaussian specialization gives Jacobi reciprocity. '
        'The finite signed dilation of these universal kernels at a=ud with coefficients Λ(u)μ(d) reconstructs the '
        'actual even-depth Weil form. At every support the probe compares its independent interval spline evaluation '
        'with the native physical prime-square entries and measures the difference from the undilated universal positive squares m≥2.'
    ]


R34_EIG_SCALE=1000000000
_R34_FORM_UNIT=1<<88


def _r34_rat(x):
    if isinstance(x,np.generic):x=x.item()
    return Fraction(x)


class R34Ball:
    """Exact rational centers and independent absolute errors of 2m−1 shifts."""
    __slots__=('values','error','_unit','_int_center','_int_error','_forms')

    def __init__(self,values,error=0):
        self.values=tuple(map(_r34_rat,values))
        if np.ndim(error)==0:
            self.error=(_r34_rat(error),)*len(self.values)
        else:
            self.error=tuple(map(_r34_rat,error))
        if not len(self.values)%2 or len(self.error)!=len(self.values) or min(self.error)<0:
            raise ValueError('A Gram ball needs 2m−1 centers and matching nonnegative radii.')
        c=[];e=[];unit=_R34_FORM_UNIT
        if not any(self.error):
            for x in self.values:
                unit*=Fraction(x.denominator,unit).numerator
        else:
            magnitude=max(abs(x)+r for x,r in zip(self.values,self.error))
            # Keep at least the default 88 relative bits for a whole tiny form.
            bits=magnitude.denominator.bit_length()-magnitude.numerator.bit_length()
            unit <<= max(0,bits-1)
        self._unit=unit
        for x,r in zip(self.values,self.error):
            a=x.numerator*unit;b=x.denominator
            n=(2*a+b)//(2*b)
            # Charge center rounding before discarding the exact denominators.
            t=abs(a-b*n)*r.denominator+unit*r.numerator*b
            c.append(n);e.append(-(-t//(b*r.denominator)))
        self._int_center=tuple(c);self._int_error=tuple(e);self._forms={}

    def __add__(self,other):
        if not isinstance(other,R34Ball):
            return self if other==0 else NotImplemented
        if len(self.values)!=len(other.values):raise ValueError('Shift dimensions differ.')
        return R34Ball((x+y for x,y in zip(self.values,other.values)),
                       tuple(x+y for x,y in zip(self.error,other.error)))

    __radd__=__add__

    def __sub__(self,other):
        if not isinstance(other,R34Ball):
            return self if other==0 else NotImplemented
        if len(self.values)!=len(other.values):raise ValueError('Shift dimensions differ.')
        return R34Ball((x-y for x,y in zip(self.values,other.values)),
                       tuple(x+y for x,y in zip(self.error,other.error)))

    def __neg__(self):
        return R34Ball((-x for x in self.values),self.error)

    def __mul__(self,k):
        k=_r34_rat(k)
        return R34Ball((k*x for x in self.values),tuple(abs(k)*r for r in self.error))

    __rmul__=__mul__

    def __truediv__(self,k):
        return self*(1/_r34_rat(k))

    def cut(self,m):
        return r34_float_matrix(self,m)


def r34_ball(values,error=0):
    return R34Ball(values,error)


def r34_plus(a,b):
    return a+b


def r34_minus(a,b):
    return a-b


def r34_scale(a,k):
    return a*k


def r34_float_matrix(a,m):
    if not 1<=m<=(len(a.values)+1)//2:raise ValueError('Gram dimension exceeds the shift carrier.')
    return r34_matrix(np.array(a.values,dtype=np.float64))[:m,:m]


def _r34_pd_det(mat):
    """The successive fraction-free pivots are the leading principal minors."""
    a=[list(row) for row in mat];n=len(a);prev=1
    for k in range(n):
        pivot=a[k][k]
        if pivot<=0:return 0
        for i in range(k+1,n):
            u=a[k][i]
            for j in range(i,n):
                a[i][j]=(a[i][j]*pivot-u*a[k][j])//prev
        prev=pivot
    return prev


def _r34_bareiss_pd(mat):
    return _r34_pd_det(mat)>0


def _r34_pd_floor(form,m):
    """For a positive lower corner L, 1/tr(L⁻¹) is a rational spectral floor."""
    mid,diag,_,_=_r34_form(form,m)
    lo=[[v-(diag[i] if i==j else 0) for j,v in enumerate(row)] for i,row in enumerate(mid)]
    det=_r34_pd_det(lo)
    if not det:return None
    co=sum(_r34_pd_det([[v for j,v in enumerate(row) if j!=i] for k,row in enumerate(lo) if k!=i])
           for i in range(m))
    return Fraction(det,form._unit*co)


def _r34_form(a,m):
    if m in a._forms:return a._forms[m]
    if not hasattr(a,'_int_center') or not 1<=m<=(len(a._int_center)+1)//2:
        raise ValueError('Dimension is absent from this Gram carrier.')
    c,e=a._int_center,a._int_error
    mid=tuple(tuple(c[abs(i-j)]+c[i+j] for j in range(m)) for i in range(m))
    # For every symmetric perturbation with |E_ij|<=e_ij, the
    # inequality 2|v_i v_j|<=v_i^2+v_j^2 gives -D<=E<=D.
    diag=tuple(sum(e[abs(i-j)]+e[i+j] for j in range(m)) for i in range(m))
    low=tuple(tuple(v-(diag[i] if i==j else 0) for j,v in enumerate(row)) for i,row in enumerate(mid))
    high=tuple(tuple(v+(diag[i] if i==j else 0) for j,v in enumerate(row)) for i,row in enumerate(mid))
    floats=tuple(_r34_float_form(mat,a._unit) for mat in (low,high))
    result=(mid,diag,_r34_bareiss_pd(low),floats)
    a._forms[m]=result
    return result


def _r34_float_form(mat,unit):
    if unit.bit_length()<1000 and all(abs(v).bit_length()<1000 for row in mat for v in row):
        return np.asarray(mat,dtype=np.float64)/float(unit)
    def cv(v):
        try:
            return float(Fraction(v,unit))
        except OverflowError:
            return math.inf if v>0 else -math.inf
    return np.array([[cv(v) for v in row] for row in mat])


def _r34_mat_pair(A,B,m):
    a,ea,_,fa=_r34_form(A,m)
    b,eb,spd,fb=_r34_form(B,m)
    ratio=Fraction(B._unit,A._unit)
    def times(mat,diag,c):
        if c==1:return mat,diag
        return tuple(tuple(c*v for v in row) for row in mat),tuple(c*v for v in diag)
    a,ea=times(a,ea,ratio.numerator)
    b,eb=times(b,eb,ratio.denominator)
    return a,ea,b,eb,spd,fa,fb


def _r34_last_tick(accept,t,step):
    """Largest accepted position along step (+1 or −1), independent of t."""
    if accept(t):
        left,right=0,1
        while accept(t+step*right):
            left,right=right,right+right
    else:
        left,right=-1,0
        while not accept(t+step*left):
            left,right=left+left,left
    while right-left>1:
        mid=(left+right)//2
        if accept(t+step*mid):left=mid
        else:right=mid
    return t+step*left


@lru_cache(maxsize=2048)
def r34_spec(A,B,m):
    """Outward min/max generalized eigenvalues and symmetric norm, in integer ticks."""
    from scipy.linalg import eigvalsh
    a,ea,b,eb,spd,fa,fb=_r34_mat_pair(A,B,m)
    if not spd:return None
    scale=R34_EIG_SCALE
    # Floating corner eigenvalues suggest tight endpoints for the Loewner
    # boxes. Only the integer signs below determine the output.
    try:
        minus=[eigvalsh(fa[0],v,check_finite=False) for v in fb]
        plus=[eigvalsh(fa[1],v,check_finite=False) for v in fb]
        guess=(min(v[0] for v in minus),max(v[0] for v in plus),
               min(v[-1] for v in minus),max(v[-1] for v in plus))
    except (ValueError,np.linalg.LinAlgError,OverflowError):
        guess=(0,0,0,0)
    endpoints=[]
    for j,pred in enumerate(guess):
        goes_up=j%2==1
        positive=(j==0 or j==3)
        sign=(1 if j<2 else -1)
        side=(-1 if positive else 1)
        def accepts(t):
            diag=[side*(scale*x+abs(t)*y) for x,y in zip(ea,eb)]
            mat=[[sign*(scale*x-t*y)+(diag[i] if i==jj else 0)
                  for jj,(x,y) in enumerate(zip(ar,br))] for i,(ar,br) in enumerate(zip(a,b))]
            return _r34_bareiss_pd(mat)==positive
        raw=float(pred)*scale
        t=(math.ceil(raw) if goes_up else math.floor(raw)) if math.isfinite(raw) else 0
        endpoints.append(int(_r34_last_tick(accepts,t,-1 if goes_up else 1)))
    l,r,s,t=endpoints
    assert l<=r and s<=t and l<=t
    return {'min':[l,r],'max':[s,t],'norm':[max(0,-r,s),max(-l,t)]}


def r34_spec_checks():
    def axis(k,v):
        out=[0]*15;out[k]=v;return out
    identity=r34_ball(axis(0,1))
    signed=r34_ball(axis(0,-2));diag=r34_ball(axis(2,1))
    n=0
    for m in (2,4,6,8):
        for A,value in ((identity,1),(signed,-2)):
            res=r34_spec(A,identity,m)
            for key,v in (('min',value),('max',value),('norm',abs(value))):
                lo,hi=res[key];assert lo<=v*R34_EIG_SCALE<=hi;n+=1
    wide=r34_ball(axis(2,1),Fraction(1,100))
    res=r34_spec(wide,identity,2)
    for s in (-1,1):
        z=Fraction(s,100)
        # A coherent perturbation of just the 0th shift keeps this example diagonal.
        for key,v in (('min',z),('max',1+z)):
            lo,hi=res[key];assert lo<=v*R34_EIG_SCALE<=hi;n+=1
    assert r34_spec(diag,diag,2) is None
    assert r34_spec(identity,r34_ball(axis(0,1),Fraction(1)),8) is None
    assert not _r34_bareiss_pd([[1,2],[2,1]])
    assert _r34_bareiss_pd([[2,3,1],[3,5,1],[1,1,2]])
    dimensions=(3,9,13)
    for dim in dimensions:
        size=2*dim-1
        base=r34_ball([1]+[0]*(size-1))
        # The last shift reaches only the final diagonal. The base has
        # diagonal 2,1,...,1, so this diagonal pencil is exactly soluble.
        top=r34_ball([0]*(size-1)+[3])+base*Fraction(7,11)
        e=r34_spec(top,base,dim)
        assert all(e[key][0]<=v*R34_EIG_SCALE<=e[key][1] and e[key][1]-e[key][0]<=1
                   for key,v in [('min',Fraction(7,11)),('max',Fraction(40,11))])
        assert _r34_pd_floor(base,dim)==Fraction(2,2*dim-1)
        k=size-1
        assert r34_kernel_coeff(1,'B',k,k)[0]==_r34_direct_convolution(0,Fraction(1),'B')
        kk=r34_kernels([k],1,'B',dimension=dim)
        assert kk.shape==(1,size) and abs(kk[0,k]-float(Fraction(151,315)))<=r34_kernel_error(1,'B',dimension=dim)
    tiny=base*Fraction(1,1<<150)
    assert r34_spec(tiny,tiny,13)['min'][0]>0
    ts=r34_tiny_floor(tiny,base,3)
    assert 0<ts['ticks'][0]<=Fraction(ts['unit'],1<<150)<=ts['ticks'][1]
    for initial in (-100000,0,193,100000):
        assert _r34_last_tick(lambda x:x<193,initial,1)==192
        assert _r34_last_tick(lambda x:x>=193,initial,-1)==193
    return dict(exact_known_extrema_checked=n,indefinite_and_uncertain_metric_guards=2,
                arbitrary_dimension_diagonal_and_spline_checks=list(dimensions),
                exact_tiny_form_sign=ts,initial_proposal_independence_tests=8,
                minimum_denominator_scale=_R34_FORM_UNIT,eigen_ticks=R34_EIG_SCALE)


def r34_spectral_notes():
    return [
        'An m-column mirrored basis uses 2m−1 rational shift centers and absolute errors. The integer denominator starts at 2⁸⁸, adapts to the magnitude of a small interval form, and includes every input denominator for an exact form. Center rounding is charged to the radii. With Dᵢᵢ=Σⱼeᵢⱼ, every true symmetric matrix lies between A−D and A+D by 2|vᵢvⱼ|≤vᵢ²+vⱼ². The chiral residual test derives its physical metric floor from the exact positive lower corner L, using 1/tr(L⁻¹)=det(L)/Σᵢdet(L without row and column i). A small form therefore has its own certified scale.',
        'For a metric B the exact positive leading principal minors of B−D_B certify strict positivity. At a trial tick t/10⁹ let C=A−(t/10⁹)B and E=D_A+|t/10⁹|D_B. Positive definiteness of C−E proves a lower bound on the minimum generalized eigenvalue. Failure of positive definiteness of C+E supplies the complementary upper bound by the Rayleigh principle. Applying the same tests to −C gives both bounds on the maximum. The operator norm follows from the two extremal intervals. All four sign decisions use fraction-free integer elimination on the leading principal minors. Floating eigenvalues only suggest trial ticks. A metric whose lower enclosure fails the positivity test receives no generalized certificate.',
        'The normalization by the autocorrelation at zero has an independent all-width lower bound. The cubic cardinal correlations at successive nonnegative shifts 0,1,2,3 are h·(2416,1191,120,1)/5040. Their trigonometric polynomial in u=cos θ is (2176+2376u+480u²+8u³)/5040, increasing on [−1,1] and at least 17/315. The squared coefficient sum after reflection is 4c₀²+2Σⱼ₊ cⱼ², at least twice the original squared norm. Finite Parseval thus gives B_raw≥(34h/315)I. Integration by parts gives ∫(b″−b/4)²=∫(b″)²+½∫(b′)²+∫b²/16, so B_killed≥(17h/2520)I. The positivity of the actual Weil form is a separate test.'
    ]


_R34_RASTER_UNIT = 1 << 32


@lru_cache(maxsize=8192)
def _r34_gamma_index(n):
    target = math.log(n)
    a, b = 1.0, 2.0
    while math.lgamma(1+b) < target:
        b += b
    for _ in range(48):
        c = (a+b)/2
        if math.lgamma(1+c) < target:
            a = c
        else:
            b = c
    return (a+b)/2


def _r34_radius_ticks(num, den):
    return (2*abs(num)*_R34_RASTER_UNIT+den)//(2*den)


@lru_cache(maxsize=512)
def _r34_refined_cubic(ks):
    """Resolve fourth-derivative jumps on the fine mesh, then reflect the source."""
    if tuple(sorted(set(ks)))!=ks or len(ks)!=5 or ks[0]<-9 or ks[-1]>9:
        raise ValueError('The frozen eight-column chart needs five distinct ordered knots in [-9,9].')
    a, b = ks[0], ks[-1]
    jumps = {n: Fraction(6*(b-a), math.prod(t-n for t in ks if t != n)) for n in ks}
    co = {}
    for n in range(a, b+1):
        co[n] = (jumps.get(n, 0) + 4*co.get(n-1, 0) - 6*co.get(n-2, 0)
                 + 4*co.get(n-3, 0) - co.get(n-4, 0))
    assert all(co[n] == 0 for n in range(b-3, b+1))
    assert min(co.values()) >= 0 and sum(co.values()) == Fraction(b-a, 4)
    # Independent rational truncated-power check on every occupied knot interval.
    mesh = (1, -4, 6, -4, 1)
    def cube(x):
        return x*x*x if x > 0 else 0
    for n in range(a,b):
        x = n+Fraction(2,5)
        direct = sum(j*cube(x-t) for t,j in jumps.items())
        fine = sum(c*sum(w*cube(x-t-k) for k,w in enumerate(mesh)) for t,c in co.items() if c)
        assert direct == fine
    return tuple(Fraction(co.get(j-2,0))+(co.get(-j-2,0) if j else 0) for j in range(8))


def r34_frontier_order(slots):
    """Visit both ends, then bisect all remaining integer rank intervals by level."""
    from collections import deque
    if slots<1:
        raise ValueError('At least one rank is needed.')
    ranks=[0] if slots==1 else [0,slots-1]
    spans=deque([(0,slots-1)])
    while spans:
        left,right=spans.popleft()
        if right-left<=1:
            continue
        mid=(left+right)//2
        ranks.append(mid)
        spans.extend(((left,mid),(mid,right)))
    return ranks


def r34_rulers(X,src):
    """Freeze actual cubic knot sets from a source-only, equator-folded raster."""
    from bisect import bisect_left, bisect_right
    from itertools import accumulate, combinations
    primes = src['primes'][:bisect_right(src['primes'],X)]
    M = len(primes)
    fac, j = 1, 2
    while fac*j <= X//2:
        fac *= j
        j += 1
    prim = 1
    for p in primes:
        if prim*p > X//2:
            break
        prim *= p
    cut = bisect_right(primes,prim)
    assert M and 0<=cut<=M
    unit = _R34_RASTER_UNIT
    gx0,gx1 = _r34_gamma_index(2),_r34_gamma_index(X)
    radii = dict(Flog=[],Plog=[],Glog=[])
    for i,p in enumerate(primes,1):
        radii['Flog'].append((_r34_radius_ticks(p-fac,p+fac),1))
        n,d = (2*i-1-2*cut,2*cut) if i<=cut else (2*(i-cut)-1,2*(M-cut))
        radii['Plog'].append((_r34_radius_ticks(n,d),1))
        r = 0.0 if X==2 else abs(2*(_r34_gamma_index(p)-gx0)/(gx1-gx0)-1)
        radii['Glog'].append((int(round(unit*r)),int(round(unit*math.exp(-2*r*r)))))
    result = {}
    for name in ('uniform','Flog','Plog','Glog'):
        cuts = []
        if name != 'uniform':
            items = sorted(radii[name])
            cum = list(accumulate(w for _,w in items))
            def quant(a,b):
                return items[bisect_left(cum,(a*cum[-1]+b-1)//b)][0]
            cuts = [quant(i,8) for i in range(1,9)]
            visited = [0]
            for rank in r34_frontier_order(8)[1:]:
                target=quant(rank,7)
                choices=[k for k in range(1,8) if k not in visited]
                visited.append(min(choices,key=lambda k:(abs(k*unit-7*target),k)))
        else:
            visited = list(range(8))
        knots, rows = [], []
        for frontier in visited:
            right = frontier+2
            if name == 'uniform' or frontier == 0:
                ks = tuple(range(right-4,right+1))
            else:
                width = min(2*frontier+4,7,5+3*cuts[frontier]//unit)
                left = right-width
                q = (cuts[1],cuts[3],cuts[5])
                def dist(triple):
                    errors = [unit*(v-left)-width*t for v,t in zip(triple,q)]
                    return (sum(a*a for a in errors),triple)
                middle = min(combinations(range(left+1,right),3),key=dist)
                ks = (left,)+middle+(right,)
            row = _r34_refined_cubic(ks)
            assert row[frontier] > 0 and not any(row[frontier+1:])
            assert -9 <= ks[0] < ks[-1] <= 9
            knots.append(list(ks))
            rows.append([str(v) for v in row])
        det = math.prod(Fraction(row[j]) for j,row in zip(visited,rows))
        result[name] = dict(name=name,knots=knots,transform=rows,
            positive_half_greville_before_reflection=[str(Fraction(sum(ks[1:4]),3)) for ks in knots],
            frontiers=visited,ranks={str(m):m for m in (2,4,6,8)},abs_full_determinant=str(det),
            same_uniform_span={str(m):set(visited[:m])==set(range(m)) for m in (2,4,6,8)},
            radial_octile_ticks=cuts,raster_scale=unit,source_count=M,
            quantile_visit_ranks=r34_frontier_order(8) if name!='uniform' else list(range(8)),
            selection_anchor=(fac if name=='Flog' else prim if name=='Plog' else None),
            weight=('exp(-2r*r) rounded to 2^-32' if name=='Glog' else 'one'),
            knot_unit='h=ln(X)/18')
    return result


class _R34RulerForm:
    def __init__(self,unit=_R34_FORM_UNIT):
        self._forms = {}
        self._unit = unit


def _r34_put_form(holder, mid, errors, m):
    at = tuple(tuple(row[:m]) for row in mid[:m])
    diag = tuple(sum(row[:m]) for row in errors[:m])
    def side(sign):
        return tuple(tuple(v+(sign*diag[i] if i==j else 0) for j,v in enumerate(row))
                     for i,row in enumerate(at))
    lo,hi = side(-1),side(1)
    floats = tuple(_r34_float_form(x,holder._unit) for x in (lo,hi))
    holder._forms[m] = (at,diag,_r34_bareiss_pd(lo),floats)


@lru_cache(maxsize=128)
def _r34_ruler_weights(key):
    t = [list(map(Fraction,row)) for row in key]
    den = 1
    for row in t:
        for x in row:
            den *= Fraction(x.denominator,den).numerator
    w = [[(x*den).numerator for x in row] for row in t]
    pairs = []
    for i in range(8):
        rr = []
        for j in range(i+1):
            co = [0]*15
            for a,u in enumerate(w[i]):
                if u:
                    for b,v in enumerate(w[j]):
                        co[abs(a-b)] += u*v
                        co[a+b] += u*v
            rr.append(tuple((k,c) for k,c in enumerate(co) if c))
        pairs.append(rr)
    return den*den,pairs


@lru_cache(maxsize=512)
def _r34_ruler_transform(ball,key):
    d, pairs = _r34_ruler_weights(key)
    c,e = ball._int_center,ball._int_error
    mid = [[0]*8 for _ in range(8)]
    err = [[0]*8 for _ in range(8)]
    for i,row in enumerate(pairs):
        for j,co in enumerate(row):
            a = sum(v*c[k] for k,v in co)
            n = (2*a+d)//(2*d)
            width = sum(abs(v)*e[k] for k,v in co)+abs(a-d*n)
            mid[i][j] = mid[j][i] = n
            err[i][j] = err[j][i] = -(-width//d)
    form = _R34RulerForm(ball._unit)
    for m in (2,4,6,8):
        _r34_put_form(form,mid,err,m)
    return form


@lru_cache(maxsize=32)
def _r34_euclidean(dimension=8):
    form = _R34RulerForm()
    mid = [[_R34_FORM_UNIT*int(i==j) for j in range(dimension)] for i in range(dimension)]
    errs=[[0]*dimension for _ in range(dimension)]
    for m in range(1,dimension+1):
        _r34_put_form(form,mid,errs,m)
    return form


def _r34_small_singular(form,m):
    a,diag,_,_ = _r34_form(form,m)
    unit, tscale = form._unit, 1<<50
    shift = max(diag)
    sq = [[sum(x*y for x,y in zip(a[i],a[j]))*tscale*tscale for j in range(m)] for i in range(m)]
    def positive(t):
        k = t*unit
        return _r34_bareiss_pd([[v-(k*k if i==j else 0) for j,v in enumerate(row)] for i,row in enumerate(sq)])
    if not positive(0):
        return Fraction(0),Fraction(shift,unit)
    x = np.linalg.eigvalsh(_r34_float_form(a,unit))
    t = max(0,int(min(abs(v) for v in x)*tscale))
    if positive(t):
        lo=t
        step=1
        while positive(t+step):
            step+=step
        hi=t+step
    else:
        hi=t
        step=1
        while not positive(max(0,t-step)):
            step+=step
        lo=max(0,t-step)
    while hi-lo>1:
        mid=(lo+hi)//2
        if positive(mid):
            lo=mid
        else:
            hi=mid
    return max(Fraction(0),Fraction(lo,tscale)-Fraction(shift,unit)),Fraction(hi,tscale)+Fraction(shift,unit)


@lru_cache(maxsize=128)
def _r34_inverse_square_cap(key,m):
    """Exact upper bound on the squared spectral norm of the inverse chart."""
    T = [[Fraction(v) for v in row[:m]] for row in key[:m]]
    if any(Fraction(v) for row in key[:m] for v in row[m:]):
        raise ValueError('The requested chart does not span the cardinal prefix.')
    a = [row+[Fraction(int(i==j)) for j in range(m)] for i,row in enumerate(T)]
    for k in range(m):
        pivot = next(i for i in range(k,m) if a[i][k])
        a[k],a[pivot] = a[pivot],a[k]
        scale = a[k][k]
        a[k] = [v/scale for v in a[k]]
        for i,row in enumerate(a):
            if i!=k and row[k]:
                a[i] = [v-row[k]*w for v,w in zip(row,a[k])]
    inv = [row[m:] for row in a]
    assert all(sum(x*y for x,y in zip(row,col))==int(i==j)
               for i,row in enumerate(T) for j,col in enumerate(zip(*inv)))
    it = list(zip(*inv))
    def row_norm(A):
        return max(sum(abs(x) for x in row) for row in A)
    def gram_norm(A):
        return max(sum(abs(sum(u*v for u,v in zip(r,s))) for s in A) for r in A)
    return min(row_norm(inv)*row_norm(it),gram_norm(inv),gram_norm(it))


@lru_cache(maxsize=512)
def _r34_cardinal_sigma(main,m):
    eu=r34_spec(main,_r34_euclidean(),m)
    if eu['min'][0]>0:
        return Fraction(eu['min'][0],R34_EIG_SCALE),'positive_definite'
    if eu['max'][1]<0:
        return Fraction(-eu['max'][1],R34_EIG_SCALE),'negative_definite'
    sl,_ = _r34_small_singular(main,m)
    mat=_r34_form(main,m)[0]
    if sl>0:
        # Every center-to-true segment lies in the same nonsingular Weyl ball.
        if _r34_bareiss_pd(mat):
            return sl,'positive_definite'
        if _r34_bareiss_pd([[-v for v in row] for row in mat]):
            return sl,'negative_definite'
        return sl,'indefinite'
    return sl,'unresolved'


def r34_condition(main,pert,m,chart):
    """Certify ordinary Euclidean condition and AC/DC norm on the actual chart."""
    if len(main.values)!=15 or len(pert.values)!=15 or str(m) not in chart['ranks']:
        raise ValueError('The frozen ruler charts apply to their declared eight-column benchmark prefixes.')
    key = tuple(tuple(row) for row in chart['transform'])
    M,P = (main,pert) if chart['name']=='uniform' else (
        _r34_ruler_transform(main,key),_r34_ruler_transform(pert,key))
    eu = r34_spec(M,_r34_euclidean(),m)
    scale = R34_EIG_SCALE
    ll,lu = eu['min']
    hl,hu = eu['max']
    status = ('positive_definite' if _r34_form(M,m)[2] else
              'negative_definite' if hu<0 else 'indefinite' if lu<0<hl else 'unresolved')
    if ll>0:
        sl,su = Fraction(ll,scale),Fraction(lu,scale)
    elif hu<0:
        sl,su = Fraction(-hu,scale),Fraction(-hl,scale)
    else:
        sl,su = _r34_small_singular(M,m)
    common = chart['same_uniform_span'][str(m)]
    transfer = None
    if common and sl==0 and chart['name']!='uniform':
        cardinal_lo,cardinal_sign = _r34_cardinal_sigma(main,m)
        if cardinal_lo>0:
            cap = _r34_inverse_square_cap(key,m)
            sl = cardinal_lo/cap
            assert sl<=su
            status = cardinal_sign
            transfer = dict(cardinal_sigma_lower=str(cardinal_lo),inverse_norm_squared_upper=str(cap))
            to_ticks = math.floor(sl*scale)
            if status in ('positive_definite','indefinite'):
                hl=max(hl,to_ticks)
            if status in ('negative_definite','indefinite'):
                lu=min(lu,-to_ticks)
            if status=='positive_definite':
                ll=max(ll,to_ticks)
            if status=='negative_definite':
                hu=min(hu,-to_ticks)
    if status=='unresolved' and sl>0 and lu<=0<=hl:
        # Nonsingularity converts the weak endpoint sign bounds to two strict signs.
        status='indefinite'
    nn,nu = eu['norm']
    lower = max(scale,math.floor(Fraction(nn)/su)) if su>0 else None
    upper = math.ceil(Fraction(nu)/sl) if sl>0 else None
    local = r34_spec(P,M,m)
    canonical = r34_spec(pert,main,m) if common else None
    if common and status=='unresolved':
        base = r34_spec(main,_r34_euclidean(),m)
        if base['max'][1] < 0:
            status='negative_definite'
        elif base['min'][1]<0<base['max'][0]:
            status='indefinite'
    if canonical and local:
        assert all(max(canonical[k][0],local[k][0])<=min(canonical[k][1],local[k][1]) for k in ('min','max','norm'))
    cert=canonical or local
    if cert:
        status='positive_definite'
    rho=cert['norm'] if cert else None
    return dict(status=status,min_ticks=[ll,lu],max_ticks=[hl,hu],condition_ticks=[lower,upper],
                rho_ticks=rho,margin_ticks=[scale-rho[1],scale-rho[0]] if rho else None,
                sigma_min_rational=[str(sl),str(su)],tick_scale=scale,
                common_span=common,coordinate_check=bool(local and canonical),
                conditioning_congruence_transfer=transfer)


def r34_ruler_notes():
    return [
        'Run 14B W1 measured a positive meridian sampling Gram. Its Plog_step condition ranged from 20.67 to 29.86. The Flog and Glog ranges were 34.61–331.95 and 29.89–42359.68. A bound of 35 from Plog_step therefore applies only to those measured sampling matrices. Here the signed Weil/DC condition is measured directly in the coefficient norm of each chart.',
        'Rulers freeze at each source cutoff before evaluating any target. Flog folds the Cayley radial address |p−A|/(p+A) about the factorial equator A, the greatest factorial ≤X/2. Plog centers the prime half-ranks separately below and above the largest primorial ≤X/2, giving that primorial the equator phase. Glog centers the normalized real inverse Γ(1+w)=p between w(2) and w(X); exp(−2r²) weights its radial quantiles. Floating Gamma only chooses a discrete knot chart. All freeze to explicit integer knot vectors and exact rational transforms on h=ln(X)/18. Each basis function is the sum of its physical compact spline and its reflection; the signed Greville abscissae are a reflected pair.',
        'For distinct knots k₀,…,k₄ the cubic has fourth-derivative jumps 6(k₄−k₀)/∏_{j≠i}(kⱼ−kᵢ). Deconvolution by the cardinal jump sequence (1,−4,6,−4,1) gives the printed rational transform T. Every row reaches its own largest nonzero cardinal index. Distinct such indices certify independence for each nested prefix. Congruence T M Tᵀ retains the signed form. Ordinary Euclidean conditioning uses σmax/σmin, with the squared center and a Weyl error interval also covering indefinite matrices. For a shared span and inverse U=T⁻¹, σmin(T M Tᵀ)≥σmin(M)/‖U‖₂². The transfer computes U exactly and takes the least of ‖U‖₁‖U‖∞, ‖UᵀU‖∞ and ‖UUᵀ‖∞ as a certified upper bound on ‖U‖₂². Positive-metric AC/DC ratios use the generalized Rayleigh quotient. At full rank eight all charts act on the same function space, so the generalized norm is identical, while the Euclidean condition can change.'
    ]


# R34_DRIVER_SECTION
import gmpy2 as gy


R34_X = (30, 210, 720, 2310, 10000, 30030, 60060)
R34_M = (2, 4, 6, 8)
R34_FIXED = (30, 210, 720, 2310)
R34_LOG = 1 << 109
R34_UNIT = 1 << 80
R34_COEFF = 1 << 88
R34_LIMB = 1 << 18
R34_ROOT = Path(__file__).resolve().parents[2]
R34_DIR = Path(__file__).resolve().parent
R34_PINS = {
    'FlickerWaveform/SignedExactFlicker.lean': '43381f6aa0ec25f05350b23a30eea1ea928fbdc5553cecae664f8df5412e426e',
    'LegendreClosure/KorialFTDMFilterBank.lean': '2791f028baab81b37197bb00d2e0ec6599fab89fdf570dca1e9ad9d9be87cd35',
    'RiemannHypothesis/SingleSourceFlickerAndGaussBurau.lean': 'ad2fc079bd1a72b110ed9b45df5a87dd2f87b6312d89d67d5004c3c619263dd1',
    'RiemannHypothesis/ComplexBridge/ComplexExactFlickerAndSmoothBridge.lean': '18c6a2ed7b15799f1e38e72e7a9dbcecb939df52672e841e6ce6e6f9506c5e5a',
    'RiemannHypothesis/Research/WaveObstructionInverseFlickerGapTimingAndLKB4QuartetBridge.lean': 'e6ab5d3d2c62401f70bb748371bab6849e32b635de5ac6abf8c38d647ac5562b',
    'RiemannHypothesis/Research/SmoothFlickerWaveSetPoissonAndSphereBridge.lean': '44f155313dfc8f95bd2172a77cb6280a4d477868e01fc005c9152d2dc30fd814',
    'RiemannHypothesis/Research/CompactSupportZeroTailWeilPositivityBridge.lean': '829f0a4aed3648fd5ca91d5b847555181674097085d7a3ee0e573da48f70eeb2'}
R34_ARCHIVES = {
    '16B':'6e456d5222dc70a2b6c80e46ddd2434565b2099c16cb84c13080b82ceb1f8add',
    '25':'92cd482dfd3c15964791b100277767231fbf8eb8f8c6aa74af68b1c41d4138c3',
    '26':'99e3873717d53c9522ad9f9a3b35c010b84f60e1045686a50af783db26779ea1',
    '27':'01eb0782db5829dd0c2389d8f8b8cfa5f9d9af9b49cb63677c63f49552a00463',
    '28':'6e7505ca0d2b4fd7fd4f78b7be8a10e5864ac651cc7fd77dae3ac59457ca5e5e',
    '29':'51b56637bf199e0042762cfd1b7a155178237ab34ce02897f09fed5a5bc2ff18',
    '30':'143045b40f83b59e096aa80a544a51d43aaef0861bd0d8672667215780d88d71',
    '31':'0190cc2db6be78b3f962d1a734b21e5dec34c9be43a60e89a1557f027cb14852',
    '32':'2367995e9f8e8fe0106fb91710fb05ef3b5d2f499f7e49052e18f8b46998e6b7'}


def r34_bytes(obj):
    def native(value):
        if isinstance(value,np.generic):
            return value.item()
        if isinstance(value,Fraction):
            return str(value)
        raise TypeError(type(value).__name__)
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(',', ':'),allow_nan=False,default=native).encode()


def r34_sha(data):
    return hashlib.sha256(data).hexdigest()


def r34_inputs(archives=False):
    if not archives:
        actual = {p:r34_sha((R34_ROOT/p).read_bytes()) for p in R34_PINS}
        assert actual == R34_PINS
        return actual
    result = {}
    for rid,expected in R34_ARCHIVES.items():
        files=list((R34_ROOT/'research').glob('Run'+rid+'_*/receipt_*.json'))
        assert len(files)==1
        digest=r34_sha(files[0].read_bytes())
        assert digest == expected, (rid,digest,expected)
        result[str(files[0].relative_to(R34_ROOT))]=digest
    return result


def r34_syntax():
    import ast
    tree=ast.parse(Path(__file__).read_text(encoding='utf8'))
    powers=sum(isinstance(node,ast.Pow) for node in ast.walk(tree))
    forbidden_calls=sum(isinstance(node,ast.Call) and
        ((isinstance(node.func,ast.Name) and node.func.id in {'pow','complex','gcd'}) or
         (isinstance(node.func,ast.Attribute) and node.func.attr in {'gcd','mpc','power'}))
        for node in ast.walk(tree))
    imaginary=sum(isinstance(node,ast.Constant) and type(node.value).__name__=='complex' for node in ast.walk(tree))
    assert powers==forbidden_calls==imaginary==0
    return {'exponent_operators':powers,'forbidden_calls':forbidden_calls,'imaginary_literals':imaginary}


def r34_array_sha(data):
    # An unsigned Python integer next to a negative one can otherwise promote to binary64.
    values=data if isinstance(data,np.ndarray) else np.asarray(data,dtype=object)
    if values.dtype.kind not in ('b','i','u','O') or (values.dtype.kind=='O'
            and any(not isinstance(v,(int,np.integer,bool,np.bool_)) for v in values.flat)):
        raise ValueError('A pulse-array fingerprint requires integer numerators.')
    i64=np.iinfo(np.int64)
    if not values.size or (int(values.min())>=i64.min and int(values.max())<=i64.max):
        return r34_sha(np.ascontiguousarray(values,dtype='<i8').tobytes())
    return r34_sha(r34_bytes({'shape':list(values.shape),'signed_integers':[int(v) for v in values.flat]}))


def r34_anchors(X,src):
    b,W=1,1
    assert 1<=X<len(src['prime'])
    while b<X:
        n=b+1
        p=int(src['prime'][n])
        new=W*(p or 1)
        if new>X:
            break
        b,W=n,new
    return b,W


def r34_mask_ints(tile):
    rad=tile['receipt']['common_denominator']
    if 'numerators' in tile:
        return tile['numerators']
    # Legacy records only carry binary64 values. Their pointwise error times
    # the denominator must be strictly below half an integer for reconstruction.
    if any(np.any(np.abs(np.spacing(vals))*rad>=0.5) for vals in tile['masks'].values()):
        raise ValueError('Integer mask numerators are needed at this precision.')
    out={key:np.rint(vals*rad).astype(np.int64) for key,vals in tile['masks'].items()}
    assert all(np.array_equal(out[key].astype(np.float64)/rad,vals) for key,vals in tile['masks'].items())
    return out


def r34_local_center(X,W,src,tile):
    """Predict tile mass from exact anchor-clear and physical cofactor incidences before any Weil evaluation."""
    masks=r34_mask_ints(tile)
    rad=tile['receipt']['common_denominator']
    n=np.arange(2,X+1,dtype=np.int64)
    full=np.zeros_like(n)
    edge=np.zeros_like(n)
    counts=[]
    edge_width=1
    cofactor=r34_cofactor_ledger(X,W,src,tile)
    for t in range(tile['receipt']['first_tail_wave'],X//W+1):
        start=t*W
        stop=min(start+W,X+1)
        interval=slice(start-2,stop-2)
        signed=sum(int(np.sum(masks[k][interval])) for k in ('dc','first','second','higher'))
        repair=cofactor['repair_by_tile'].get(t,0)
        signed+=rad*(repair-cofactor['loss_by_tile'].get(t,0))
        P,rem=divmod(signed,rad)
        length=stop-start
        primes=src['is_prime'][start:stop].astype(np.int64)
        assert rem==0 and P==int(np.sum(primes))
        (full if length==W else edge)[interval]=P
        if length<W:
            edge_width=length
        prefix=np.cumsum(length*primes-P,dtype=object if length*length>int(np.iinfo(np.int64).max) else np.int64)
        assert prefix[-1]==0
        counts.append([t,length,P,int(np.max(np.abs(prefix)))])
    record={'tile_count':len(counts),'rows_sha256':r34_sha(r34_bytes(counts)),'cofactor_ledger':cofactor['receipt'],
        'samples':counts if len(counts)<5 else [counts[0],max(counts,key=lambda e:Fraction(e[3],e[1])),counts[-1]],
        'max_prefix_discrepancy':str(max((Fraction(z,l) for _,l,_,z in counts),default=Fraction(0)))}
    return {'center_full':(full,W),'center_sliver':(edge,edge_width)},record


def r34_forecast(widths=R34_X):
    pins=r34_inputs()
    if not widths or any(X<2 for X in widths):
        raise ValueError('The physical Weil chart needs positive widths with X at least two.')
    source=r34_sources(max(max(widths),max(R34_FIXED)))
    forecasts={}
    for X in widths:
        B,W=r34_anchors(X,source)
        current={}
        for anchor in sorted(set(R34_FIXED+(W,))):
            tile=r34_tiles(X,anchor,source)
            masks=r34_mask_ints(tile)
            center,metadata=r34_local_center(X,anchor,source,tile)
            current[str(anchor)]={'incidences':tile['receipt'],'owner_center':metadata,
                  'signed_numerator_sha256':{k:r34_array_sha(v) for k,v in masks.items()}}
        forecasts[str(X)]={'lcm_B':B,'lcm_W':W,'anchors':current,'equator_rulers':r34_rulers(X,source),
            'single_source_base_sha256':r34_array_sha(source['prime'][2:X+1]),
            'depth_sha256':r34_array_sha(source['depth'][2:X+1])}
    pre={'kernel_sha256':pins,'source':source['receipt'],'windows':forecasts,
         'definition':'Even mirrored centered cubic shifts j=0..7 at h=ln X/18. Full measure = pole + arch - 2 sum prime powers. Ordered signed tile amplitudes fixed before Gram reads.',
         'dimensions':list(R34_M),'basis':['A','B'],'indicator_order':['prefix','dc','first','second','higher','unanchored'],
         'coding_artifact_controls':{'source_horizons':[65536,131072],'small_moment_horizons':[2,27],
             'set_carrier':'W=30,d=11,A=30*10^100+13; 10^80 complete 2310-periods with a clipped split',
             'pure_depth':1000,'scope':'Source sets, polynomial moments, directed intervals and exact rational forms.'},
         'probe_sha256':r34_sha(Path(__file__).read_bytes())}
    return source,pre


def r34_logs(top):
    """Outward MPFR division/atanh and opposite-direction square roots at every address."""
    marks=[1]*(top+1)
    f,k=1,1
    for n in range(1,top+1):
        if n==f*(k+1):
            k+=1
            f*=k
        marks[n]=f
    logs=[]
    roots=[]
    precision=max(R34_LOG.bit_length(),R34_UNIT.bit_length())+2*top.bit_length()+24
    for mode in (gy.RoundDown,gy.RoundUp):
        with gy.context(gy.get_context(),precision=precision,round=mode):
            by_mark={f:2*gy.atanh(gy.mpfr(f-1)/(f+1)) for f in set(marks)}
            ll=[0]*(top+1)
            rr=[0]*(top+1)
            for n in range(1,top+1):
                f=marks[n]
                number=by_mark[f]+2*gy.atanh(gy.mpfr(n-f)/(n+f))
                ll[n]=int(gy.floor(number*R34_LOG) if mode==gy.RoundDown else gy.ceil(number*R34_LOG))
                rr[n]=gy.sqrt(n)
            logs.append(ll)
            roots.append(rr)
    lo,hi=logs
    assert all(a<=b for a,b in zip(lo,hi)) and lo[2]>0
    w0=[]
    for mode,ls,rt in ((gy.RoundDown,lo,roots[1]),(gy.RoundUp,hi,roots[0])):
        with gy.context(gy.get_context(),precision=precision,round=mode):
            values=[0]*(top+1)
            for n in range(1,top+1):
                wt=(gy.mpfr(ls[n])*(2*R34_UNIT)/R34_LOG)/rt[n]
                values[n]=int(gy.floor(wt) if mode==gy.RoundDown else gy.ceil(wt))
            w0.append(values)
    assert all(0<=a<=b for a,b in zip(*w0))
    # Decimal conversion and the factorial transition use the same interval.
    assert (math.factorial(2)//math.factorial(1))*(math.factorial(5)//math.factorial(4))==10
    return lo,hi,w0[0],marks,w0[1]


def r34_local_moments(X,logdata,cardinal_columns=8):
    """Per physical address compute eight downward fixed-point phase moments and split into limbs."""
    lo,hi,wt,marks,weight_hi=logdata
    denom=lo[X]+hi[X]
    if cardinal_columns<1:
        raise ValueError('The mirrored cubic family requires at least one column.')
    segment_count=2*(cardinal_columns+1)
    h=Fraction(denom,2*segment_count*R34_LOG)
    segments=[]
    limb_bits=R34_LIMB.bit_length()-1
    assert 1<<limb_bits==R34_LIMB
    max_weight=max(weight_hi[2:X+1])
    limb_count=max(1,(max_weight.bit_length()+limb_bits-1)//limb_bits)
    moment_count=len(_r34_b7_integer(0))
    table=np.empty((X-1,moment_count*limb_count),dtype=np.int64)
    ambiguous=0
    for row,n in enumerate(range(2,X+1)):
        numer=segment_count*(lo[n]+hi[n])
        s=min(segment_count-1,numer//denom)
        if ((s and segment_count*lo[n]<s*hi[X])
                or (s<segment_count-1 and segment_count*hi[n]>=(s+1)*lo[X])):
            raw=math.prod([n]*segment_count)
            while s and raw<math.prod([X]*s):
                s-=1
            while s<segment_count-1 and raw>=math.prod([X]*(s+1)):
                s+=1
            ambiguous+=1
        v=max(0,min(R34_UNIT,((numer-s*denom)*R34_UNIT)//denom))
        segments.append(s)
        term=wt[n]
        record=[]
        for _ in range(moment_count):
            z=term
            for j in range(limb_count):
                record.append(z & (R34_LIMB-1))
                z >>=limb_bits
            assert z==0
            term=term*v//R34_UNIT
        table[row]=record
    assert segments==sorted(segments)
    edges=np.searchsorted(segments,np.arange(segment_count+1))
    max_log_width=max(hi[n]-lo[n] for n in range(2,X+1))
    max_weight_width=max(weight_hi[n]-wt[n] for n in range(2,X+1))
    return h,table,edges,{'factorial':marks[X],'within_factorial':X-marks[X],
        'lnX_outward_ticks':[lo[X],hi[X]],'log_unit':R34_LOG,'ambiguous_knots_resolved':ambiguous,
        'max_log_width_ticks':max_log_width,'max_weight_width_ticks':max_weight_width,
        'max_weight_upper_ticks':max_weight,'segments':len(edges)-1,'moment_count':moment_count}


def r34_moment_sum(table,edges,channels):
    mats=np.stack([arr for arr,_ in channels.values()])
    max_mask=max(abs(int(mats.min())),abs(int(mats.max())))
    moment_count=len(_r34_b7_integer(0))
    limb_count=table.shape[1]//moment_count
    assert table.shape[1]==moment_count*limb_count
    segments=len(edges)-1
    nums=np.zeros((len(channels),segments,moment_count),dtype=object)
    # Each integer dot product is bounded before entering the fixed-width path.
    block=np.iinfo(np.int64).max//(max(1,max_mask)*(R34_LIMB-1))
    mats=mats.astype(np.int64 if block else object,copy=False)
    for j,(a,b) in enumerate(zip(edges,edges[1:])):
        if a==b:
            continue
        packed=np.zeros((len(channels),table.shape[1]),dtype=object)
        step=min(b-a,block) if block else b-a
        for first in range(a,b,step):
            last=min(first+step,b)
            packed+=(mats[:,first:last] @ table[first:last]).astype(object)
        packed=packed.reshape(len(channels),moment_count,limb_count)
        for d in reversed(range(limb_count)):
            nums[:,j,:]=nums[:,j,:]*R34_LIMB+packed[:,:,d].astype(object)
    return nums.reshape(len(channels),segments*moment_count)


def r34_moment_enclosure(basis,width,envelope):
    """Outward per-address error from log/weight intervals and rational polynomial tapes."""
    lo,hi=width['lnX_outward_ticks']
    segments=width['segments']
    count=width['moment_count']
    scale=width['log_unit']
    h_lower=Fraction(lo,scale*segments)
    h_error=Fraction(hi-lo,2*scale*segments)
    weight=Fraction(width['max_weight_upper_ticks'],R34_UNIT)
    weight_error=Fraction(width['max_weight_width_ticks'],R34_UNIT)
    # For a/b at the midpoint, a<=b. Clipping to [0,1] cannot enlarge this error.
    phase_error=(Fraction(segments*(width['max_log_width_ticks']+hi-lo),2*lo)
                 +Fraction(1,R34_UNIT))
    moment_error=weight_error+(count-1)*(weight*phase_error+Fraction(1,R34_UNIT))
    columns=segments//2-1
    variation_h=_r34_limb_sizes(0,columns)[0]
    if _r34_basis_name(basis)=='A':
        h2=h_lower*h_lower
        variation_h=(variation_h/16+_r34_limb_sizes(2,columns)[0]/(2*h2)
                     +3*_r34_limb_sizes(4,columns)[0]/(h2*h2))
    coeff_error=weight*count/R34_COEFF
    return envelope*moment_error+coeff_error+weight*h_error*variation_h


def r34_measures(h,basis,moments,channels,width):
    count=width['moment_count']
    segments=width['segments']
    shift_count=segments-3
    tape=np.empty((segments*count,shift_count),dtype=object)
    envelope=Fraction(0)
    for s in range(segments):
        for k in range(shift_count):
            cs=r34_kernel_coeff(h,basis,k,s)
            envelope=max(envelope,sum(map(abs,cs)))
            for j,c in enumerate(cs):
                tape[count*s+j,k]=math.floor(c*R34_COEFF)
    raw=moments@tape
    unit_error=r34_moment_enclosure(basis,width,envelope)
    width.setdefault('certified_per_address_error',{})[basis]=str(unit_error)
    out={}
    for idx,(name,(mask,den)) in enumerate(channels.items()):
        lo,hi=int(mask.min()),int(mask.max())
        if len(mask)*max(abs(lo),abs(hi))<=np.iinfo(np.int64).max:
            numerator=int(np.abs(mask).sum())
        else:
            numerator=sum(abs(int(v)) for v in mask)
        mass=Fraction(numerator,den)
        centers=[Fraction(int(v),R34_COEFF*R34_UNIT*den) for v in raw[idx]]
        out[name]=r34_ball(centers,mass*unit_error)
    return out


def r34_depth_lcm(max_depth,src):
    if not 1<=max_depth<len(src['prime']):
        raise ValueError('The depth ladder needs the source alphabet through its final rung.')
    return math.prod(int(p) for p in src['prime'][2:max_depth+1] if p)


def r34_depth_channels(X,src):
    n=np.arange(2,X+1,dtype=np.int64)
    e=src['depth'][2:X+1].astype(np.int64)
    max_depth=int(e.max())
    # lcmAnchor(D): the rung j contributes p precisely when j is a positive power of p.
    depth_den=r34_depth_lcm(max_depth,src)
    assert all(depth_den%i==0 for i in range(1,max_depth+1))
    dtype=object if depth_den>np.iinfo(np.int64).max else np.int64
    den=np.where(e>0,e,1).astype(dtype)
    a=(e==1).astype(np.int64)
    channels={'p1':(a,1),'even_pp':(np.where((e>1)&(e%2==0),depth_den//den,0),depth_den),
              'odd_pp':(np.where((e>=3)&(e%2==1),depth_den//den,0),depth_den)}
    for res in (1,5,7,11):
        channels['rail'+str(res)]=((a*(n%12==res)).astype(np.int64),1)
    channels['ramified']=((a*((n==2)|(n==3))).astype(np.int64),1)
    # Direct independent support from consecutive powers and their owner.
    replay=np.zeros(X-1,dtype=np.int64)
    for p in src['primes']:
        if p>X:
            break
        x,depth=p,1
        while x<=X:
            assert not replay[x-2] and int(src['prime'][x])==p
            replay[x-2]=depth
            x,depth=x*p,depth+1
    assert np.array_equal(replay,e)
    return channels


def r34_owner_moments(start,stop,W,d,anchor_primes,src,degree=0,exact_depth=None):
    """Binomial moments of W-clear composite copies with first owner d on [start,stop)."""
    from operator import index
    start,stop,W,d,degree=map(index,(start,stop,W,d,degree))
    exact_depth=None if exact_depth is None else index(exact_depth)
    if not 2<=start<=stop or W<1 or degree<0 or (exact_depth is not None and exact_depth<1):
        raise ValueError('Invalid half-open positive carrier, anchor, degree or source depth.')
    factors=set(map(index,anchor_primes))
    if not 2<=d<len(src['is_prime']) or not src['is_prime'][d]:
        raise ValueError('The first owner requires a certified prime source.')
    anchor_rest=W
    for p in factors:
        if not 2<=p<len(src['is_prime']) or not src['is_prime'][p] or not b_pulse_z(W,p):
            raise ValueError('Expected the prime support of the wave anchor.')
        while b_pulse_z(anchor_rest,p):
            anchor_rest//=p
    if anchor_rest!=1:
        raise ValueError('Incomplete wave-anchor prime support.')
    zeros=[0]*(degree+1)
    if d in factors:
        return zeros
    factors.update(p for p in src['primes'] if p<d)
    onset=max(start,d*d)
    if onset>=stop:
        return zeros
    stride=d
    if exact_depth is not None:
        # A copy at exact depth e is d^e times an integer that clears the d pulse.
        factors.add(d)
        for _ in range(1,exact_depth):
            stride*=d
            if stride>=stop:
                return zeros
    lower=(onset+stride-1)//stride
    upper=(stop+stride-1)//stride
    if lower>=upper:
        return zeros
    terms=[(1,1)]
    for p in sorted(factors):
        new_terms=[(a*p,-sign) for a,sign in terms if a*p<upper]
        terms.extend(new_terms)
    moments=zeros
    for a,sign in terms:
        left=(lower+a-1)//a
        right=(upper+a-1)//a
        if left==right:
            continue
        # Each struck subset pulls back to n=stride*a*j; t,r=divmod(n,W), u=n/d, rem=0.
        # Newton's forward-difference identity sums the polynomial on the quotient interval.
        step=stride*a
        for k in range(degree+1):
            diff=[math.comb(step*i,k) for i in range(k+1)]
            for order in range(k+1):
                moments[k]+=sign*diff[0]*(math.comb(right,order+1)-math.comb(left,order+1))
                diff=[v-u for u,v in zip(diff,diff[1:])]
    return moments


def r34_owner_set_checks(pre):
    ledgers=[a for w in pre['windows'].values() for a in w['anchors'].values()]
    required={409}
    for a in ledgers:
        required.update(a['incidences']['anchor_primes'])
        required.update(row[0] for row in a['owner_center']['cofactor_ledger']['source_rows'])
    src=r34_sources(max(required))
    samples=0
    for start,stop,W,anchor in ((2,388,1,()),(2,250,11,(11,)),(31,373,12,(2,3)),
                                (121,122,30,(2,3,5)),(45,45,30,(2,3,5)),(104,370,35,(5,7))):
        for d in (2,3,5,7,11,13):
            for depth in (None,1,2,3):
                explicit=[]
                for n in range(start,stop):
                    if src['is_prime'][n] or src['least'][n]!=d or any(b_pulse_z(n,p) for p in anchor):
                        continue
                    u,rem=divmod(n,d)
                    t,r=divmod(n,W)
                    assert not rem and d*u==t*W+r
                    if depth is not None:
                        v=n
                        e=0
                        while b_pulse_z(v,d):
                            v//=d
                            e+=1
                        if e!=depth:
                            continue
                    explicit.append(n)
                actual=r34_owner_moments(start,stop,W,d,anchor,src,3,depth)
                assert actual==[sum(math.comb(n,k) for n in explicit) for k in range(4)]
                samples+=1
    # Check two separated source rows on each actual forecast against the emitted placements.
    row_tests=0
    for w in pre['windows'].values():
        for a in w['anchors'].values():
            ledger=a['owner_center']['cofactor_ledger']
            rows=ledger['source_rows']
            if not rows:
                continue
            X,W=ledger['X'],ledger['W']
            for row in {tuple(rows[0]),tuple(rows[-1])}:
                anchor=a['incidences']['anchor_primes']
                left=min(X+1,max(W,2))
                assert r34_owner_moments(left,X+1,W,row[0],anchor,src)==[row[2]]
                row_tests+=1
    t=int('1'+'0'*100)
    k=int('1'+'0'*80)
    A=30*t+13
    B=A+2310*k
    # In one 2310-block there are 48 admissible cofactors mod 210 for owner 11.
    def progression_moments(offset):
        first=A+offset
        stride=2310
        return [k,k*first+stride*math.comb(k,2),
                k*math.comb(first,2)+(stride*first+math.comb(stride,2))*math.comb(k,2)
                +stride*stride*math.comb(k,3)]
    offsets=[]
    for offset in range(2310):
        n=A+offset
        u,rem=divmod(n,11)
        wave,slot=divmod(n,30)
        assert n==30*wave+slot==11*u+rem
        if rem==0 and all(not b_pulse_z(u,p) for p in (2,3,5,7)):
            offsets.append(offset)
    # Independent period translation verifies the count and sum of physical addresses.
    assert len(offsets)==48
    entire=r34_owner_moments(A,B,30,11,(2,3,5),src,2)
    assert entire==[sum(column) for column in zip(*(progression_moments(v) for v in offsets))]
    assert entire[0]==48*k
    split=A+2310*(k//3)+817
    lhs=r34_owner_moments(A,split,30,11,(2,3,5),src,2)
    rhs=r34_owner_moments(split,B,30,11,(2,3,5),src,2)
    assert entire==[a+b for a,b in zip(lhs,rhs)]
    # Abel error for the affine weight f(n)=n-last at a nonperiodic right boundary.
    end=B+17
    lo=(A+10)//11
    hi=(end+10)//11
    last=11*(hi-1)
    rho=math.prod(Fraction(int(src['kflexp1'][p]),int(src['square'][p])) for p in (2,3,5,7))
    card,total=r34_owner_moments(A,end,30,11,(2,3,5),src,1)
    plain=11*(hi-lo)*(lo+hi-1)//2-last*(hi-lo)
    signed_discrepancy=total-last*card-rho*plain
    prefix_bound=(1<<len((2,3,5,7)))-1
    variation=11*(hi-lo-1)
    assert abs(card-rho*(hi-lo))<=prefix_bound and abs(signed_discrepancy)<=prefix_bound*variation
    off=1<<1000
    assert r34_owner_moments(off,off+1,3,2,(3,),src,1,1000)==[1,off]
    assert r34_owner_moments(off,off+1,3,2,(3,),src,0,999)==[0]
    return {'enumerated_fibers':samples,'checked_forecast_source_rows':row_tests,
            'large_carrier':{'start':str(A),'stop':str(B),'split':str(split),'W':30,'d':11,
                             'period':2310,'clear_per_period':len(offsets),'binomial_moments':list(map(str,entire))},
            'affine_Abel_on_clipped_end':{'density':str(rho),'uniform_prefix_bound':prefix_bound,
                                          'signed_error':str(signed_discrepancy),'variation':str(variation)},
            'exact_depth_1000_at_singleton':1}


def r34_generalization_checks(pre):
    plan=pre['coding_artifact_controls']
    src=r34_sources(max(plan['source_horizons']))
    depth_examples=[]
    for X in plan['source_horizons']:
        channels=r34_depth_channels(X,src)
        e=int(src['depth'][X])
        key='odd_pp' if e%2 else 'even_pp'
        weights,den=channels[key]
        assert int(src['least'][X])==2 and Fraction(int(weights[-1]),den)==Fraction(1,e)
        depth_examples.append([X,e,den])
    # Minimality: reducing the denominator by any one of its prime sources loses a prime-power rung.
    for D in range(1,72):
        multiple=r34_depth_lcm(D,src)
        assert all(b_pulse_z(multiple,e) for e in range(1,D+1))
        for p in src['primes']:
            if p>D:
                break
            assert any(not b_pulse_z(multiple//p,e) for e in range(1,D+1))
    # Exercise both chunked machine-integer products and arbitrary-precision masks.
    limb=R34_LIMB-1
    packed=np.full((4,8),limb,dtype=np.int64)
    for big in (np.iinfo(np.int64).max//(2*limb),1<<90):
        mask=np.asarray([big,-big,big,big],dtype=object)
        sums=r34_moment_sum(packed,[0,4],{'synthetic':(mask,1)})
        assert list(sums[0])==[2*big*limb]*8
    assert r34_array_sha([1<<90])!=r34_array_sha([0])
    assert r34_array_sha([(1<<63)+1,-1])!=r34_array_sha([1<<63,-1])
    assert all(sorted(r34_frontier_order(n))==list(range(n)) for n in range(1,34))
    # Direct interval evaluation on the physical n rows for independently chosen dimensions.
    iv=MPIntervalContext()
    iv.dps=65
    interval_tests=0
    logdata=r34_logs(max(plan['small_moment_horizons']))
    for X,m in zip(plan['small_moment_horizons'],(1,9)):
        h,table,edges,width=r34_local_moments(X,logdata,m)
        channels=r34_depth_channels(X,src)
        terms={k:channels[k] for k in ('p1','even_pp','odd_pp')}
        packed_moments=r34_moment_sum(table,edges,terms)
        segments=width['segments']
        exact_h=iv.log(X)/segments
        for basis in ('A','B'):
            forms=r34_measures(h,basis,packed_moments,terms,width)
            for name,test in forms.items():
                mask,den=terms[name]
                for k in (sorted({0,m-1,2*(m-1)})):
                    value=iv.mpf(0)
                    for row,n in enumerate(range(2,X+1)):
                        if not mask[row]:
                            continue
                        logn=iv.log(n)
                        phase=logn/exact_h
                        pieces=[]
                        for j in range(max(0,int(phase.a)),min(segments,int(phase.b))+1):
                            tape=r34_kernel_coeff(exact_h,basis,k,j)
                            pieces.append(_r34_poly_eval(tape,phase-j))
                        hull=iv.mpf([min(u.a for u in pieces),max(u.b for u in pieces)])
                        value+=2*logn*hull*int(mask[row])/(iv.sqrt(n)*den)
                    low=test.values[k]-test.error[k]
                    high=test.values[k]+test.error[k]
                    assert iv.mpf(low.numerator)/low.denominator<=value.a
                    assert value.b<=iv.mpf(high.numerator)/high.denominator
                    interval_tests+=1
    tile=r34_tiles(23,1,src)
    dyadic=r34_qbands(23,1,tile,np.ones(22),np.ones((22,5)))
    assert dyadic[0]['q_range'][0]==2 and dyadic[-1]['q_range'][1]==23
    assert all(b['max_delta']==b['max_anchored_entry']==0 for b in dyadic)
    return {'carrier':r34_carrier_audit(),'owner_sets':r34_owner_set_checks(pre),
            'depth_examples_X_e_lcm':depth_examples,'depth_lcm_minimality_through':71,
            'moment_interval_checks':interval_tests,'moment_columns':[1,9],
            'wide_integer_products_verified':True,'empty_anchor_singleton_bands':dyadic}


def r34_sum(*pieces):
    result=pieces[0]
    for part in pieces[1:]:
        result=r34_plus(result,part)
    return result

def r34_ratio(top,bot):
    if bot[0]<=0:
        return None
    d=R34_EIG_SCALE
    return [d*top[0]//bot[1],-((-d*top[1])//bot[0])]


def r34_center_dump(ball):
    unit=1<<78
    return [[math.floor((a-e)*unit),math.ceil((a+e)*unit)] for a,e in zip(ball.values,ball.error)]


def r34_support_meta(src,X):
    d=src['depth'][2:X+1]
    sq=math.isqrt(X)
    even=d>1
    even &= (d%2==0)
    projected=np.zeros(X-1,bool)
    projected[[m*m-2 for m in range(2,sq+1) if src['depth'][m]]]=True
    assert np.array_equal(projected,even)
    # In the five-marker series the u-linear coefficient after v=w=0 selects k=1.
    k,j,ell,shared,block=src['registers'][:,2:X+1]
    singleton=(k==1)&(j==0)&(ell==0)
    assert np.array_equal(singleton,d==1)
    return {'p1':int(np.sum(singleton)),'even_powers':int(even.sum()),
        'odd_ge3':int(np.sum((d>=3)&(d%2==1))),'all_square_roots':sq-1,
        'excluded_multisource_square_roots':int(sq-1-even.sum()),
        'five_marker_prime_selector_verified':True,'square_root_projection_verified':True}


def r34_tiny_floor(A,G,m):
    """Refine until the sign and three significant digits or the input widths decide."""
    base=r34_spec(A,G,m)['min']
    unit=R34_EIG_SCALE
    def relative_ok(a,b):
        return (a>0 or b<0) and 1000*(b-a)<=min(abs(a),abs(b))
    if relative_ok(*base):
        return {'ticks':base,'unit':unit}
    mat,ra,norm,rb,ok,_,_=_r34_mat_pair(A,G,m)
    assert ok
    def corner(sign):
        return [[v+(sign*ra[i] if i==j else 0) for j,v in enumerate(row)] for i,row in enumerate(mat)]
    def psd(at):
        # Symmetric pivoted Schur complements over rationals allow zero pivots.
        a=[[Fraction(x) for x in row] for row in at]
        while a:
            if any(row[i]<0 for i,row in enumerate(a)):return False
            k=next((i for i,row in enumerate(a) if row[i]>0),None)
            if k is None:return not any(v for row in a for v in row)
            rest=[i for i in range(len(a)) if i!=k]
            a=[[a[i][j]-a[i][k]*a[j][k]/a[k][k] for j in rest] for i in rest]
        return True
    lo0,hi0=corner(-1),corner(1)
    positive=_r34_bareiss_pd(lo0)
    negative=not psd(hi0) if not positive else False
    if not positive and not _r34_bareiss_pd(hi0) and psd(lo0):
        return {'ticks':[0,0],'unit':unit}
    def pd(t,sign):
        return _r34_bareiss_pd([[unit*mat[i][j]-t*norm[i][j]+
            (sign*(unit*ra[i]+abs(t)*rb[i]) if i==j else 0) for j in range(m)] for i in range(m)])
    left,right=base
    while True:
        displayed=(not positive or left>0) and (not negative or right<0)
        if relative_ok(left,right) or (displayed and right-left>=128):
            return {'ticks':[left,right],'unit':unit}
        factor=10000
        unit*=factor
        ends=[]
        for sign in (-1,1):
            a,b=left*factor,right*factor
            while b-a>1:
                mid=(a+b)//2
                if pd(mid,sign):a=mid
                else:b=mid
            ends.append(a if sign==-1 else b)
        left,right=ends


def r34_qbands(X,W,tile,weights,kv):
    full=tile['receipt']['tail_full_tiles']
    if not full:
        return []
    first_q=tile['receipt']['first_tail_wave']
    fst=first_q*W-2
    sl=slice(fst,fst+full*W)
    shifts=kv.shape[1]
    columns=(shifts+1)//2
    data=(kv[sl]*weights[sl,None]).reshape(full,W,shifts)
    masks=tile['masks']
    anchored=(masks['first'][sl]+masks['second'][sl]+masks['higher'][sl]).reshape(full,W)
    owner=masks['unanchored'][sl].reshape(full,W)
    aa=r34_matrix(np.einsum('tw,twk->tk',anchored,data))
    uu=r34_matrix(np.einsum('tw,twk->tk',owner,data))
    diff=np.diff(data,axis=1)
    # Each bound is for the 36 actual matrix entries. Fold U_k in blocks.
    maxima=np.zeros(full)
    for i in range(columns):
        for j in range(i,columns):
            maxima=np.maximum(maxima,np.max(np.abs(diff[:,:,j-i]+diff[:,:,i+j]),axis=1,initial=0))
    rows=[]
    q=first_q
    while q<first_q+full:
        stop=min(2*q,first_q+full)
        chunk=slice(q-first_q,stop-first_q)
        rows.append({'q_range':[q,stop-1],'max_delta':float(np.max(maxima[chunk])),
            'max_q_times_delta':float(np.max(np.arange(q,stop)*maxima[chunk])),
            'max_anchored_entry':float(np.max(np.abs(aa[chunk]))),
            'max_cofactor_correction_entry':float(np.max(np.abs(uu[chunk])))})
        q=stop
    return rows



def r34_shift_response(meas,arch,g,univ,m):
    p1=meas['p1']
    even,odd=meas['even_pp'],meas['odd_pp']
    higher=r34_plus(even,odd)
    full=r34_minus(r34_plus(arch['arch'],arch['pole']),r34_plus(p1,higher))
    op={'arch':arch['arch'],'pole':arch['pole'],'p1':p1,'even':even,'odd_ge3':odd,
        'full':full,'arch_minus_even':r34_minus(arch['arch'],even),
        'arch_minus_powered':r34_minus(arch['arch'],higher),'all_squares':univ,
        'all_squares_minus_weighted_even':r34_minus(univ,even)}
    spectra={key:r34_spec(v,g,m) for key,v in op.items()}
    assert all(s is not None for s in spectra.values())
    ratios={k:{q:r34_ratio(spectra[k]['norm'],spectra[q]['norm']) for q in ('arch','full','p1')} for k in ('even','odd_ge3')}
    return {'spectra':spectra,'channel_norm_ratios':ratios,'full_PD':_r34_form(full,m)[2],
            'full_equator_floor':r34_tiny_floor(full,g,m),
            'powered_remainder_PD':_r34_form(op['arch_minus_powered'],m)[2]}


def r34_rail_test(meas,g,m):
    pos=r34_plus(meas['rail1'],meas['rail5'])
    neg=r34_plus(meas['rail7'],meas['rail11'])
    D=_r34_pd_floor(g,m)
    if D is None:
        return {'chi4_contrast_G':None,'positive_negative_range_overlap_frobenius_diagnostic':None,
                'range_overlap_witness':{'ticks':None,'nonorthogonal_certified':False,
                                         'metric_spectral_lower_rational':None},
                'even_minus_signed_reflected_operator':'identically zero for odd address weight on the ± pair',
                'unit_rails_and_2_3_reconstruct':True}
    product=r34_float_matrix(pos,m)@np.linalg.solve(r34_float_matrix(g,m),r34_float_matrix(neg,m))
    i,j=map(int,np.unravel_index(np.argmax(np.abs(product)),product.shape))
    gm=r34_float_matrix(g,m)
    z=[Fraction.from_float(float(x)) for x in np.linalg.solve(gm,r34_float_matrix(neg,m)[:,j])]
    def limb(ball,attr,a,b):
        vals=getattr(ball,attr)
        return vals[abs(a-b)]+vals[a+b]
    av=[limb(pos,'values',i,k) for k in range(m)]
    ae=[limb(pos,'error',i,k) for k in range(m)]
    residual=max(abs(sum(limb(g,'values',a,k)*z[k] for k in range(m))-limb(neg,'values',a,j))+
                 sum(limb(g,'error',a,k)*abs(z[k]) for k in range(m))+limb(neg,'error',a,j) for a in range(m))
    v0=sum(a*t for a,t in zip(av,z))
    err=sum(e*abs(t) for e,t in zip(ae,z))+m*max(abs(a)+e for a,e in zip(av,ae))*residual/D
    ticks=[math.floor((v0-err)*(1<<64)),math.ceil((v0+err)*(1<<64))]
    return {'chi4_contrast_G':r34_spec(r34_minus(pos,neg),g,m),
        'positive_negative_range_overlap_frobenius_diagnostic':float(np.linalg.norm(product)),
        'range_overlap_witness':{'i':i,'j':j,'ticks':ticks,'unit':1<<64,'metric_spectral_lower_rational':str(D),
            'nonorthogonal_certified':ticks[0]>0 or ticks[1]<0},
        'even_minus_signed_reflected_operator':'identically zero for odd address weight on the ± pair',
        'unit_rails_and_2_3_reconstruct':True}


def r34_margin(main,pert,g,m):
    e=r34_spec(main,g,m)
    wild=r34_spec(pert,main,m)
    if wild is None:
        lower={'ticks':e['min'],'unit':R34_EIG_SCALE}
        if e['min'][0]<=0<=e['min'][1]:
            lower=r34_tiny_floor(main,g,m)
        status='unresolved'
        if lower['ticks'][1]<0 and e['max'][0]>0:
            status='indefinite'
        elif e['max'][1]<=0:
            status='nonpositive'
        elif lower['ticks'][1]<=0:
            status='not_positive_definite'
        return {'DC_status':status,'DC_min_G':e['min'],'DC_max_G':e['max'],'DC_refined_min_G':lower,
                'AC_over_DC':None,'one_minus_rho':None,'one_minus_lambda_max':None}
    lo,hi=wild['norm']
    return {'DC_status':'positive','DC_min_G':e['min'],'AC_over_DC':wild,
        'one_minus_rho':[R34_EIG_SCALE-hi,R34_EIG_SCALE-lo],
        'one_minus_lambda_max':[R34_EIG_SCALE-wild['max'][1],R34_EIG_SCALE-wild['max'][0]]}


def r34_cell(meas,arch,g,m,anchor,rulers):
    part=lambda k:meas[str(anchor)+'/'+k]
    prefix,dc=part('prefix'),part('dc')
    anchored=r34_sum(part('first'),part('second'),part('higher'))
    ac=r34_plus(anchored,part('unanchored'))
    rawbase=r34_minus(r34_plus(arch['arch'],arch['pole']),r34_plus(meas['even_pp'],meas['odd_pp']))
    native=r34_minus(rawbase,r34_plus(prefix,dc))
    localdc=r34_plus(part('center_full'),part('center_sliver'))
    native2=r34_minus(rawbase,r34_plus(prefix,localdc))
    newac=r34_minus(meas['p1'],r34_plus(prefix,localdc))
    # All componentwise shift enclosures must intersect for each of the 15 independent entries.
    same=r34_minus(meas['p1'],r34_sum(prefix,dc,ac))
    assert all(abs(x)<=eps for x,eps in zip(same.values,same.error))
    first=r34_margin(native,ac,g,m)
    second=r34_margin(native2,newac,g,m)
    debt=r34_minus(arch['pole'],r34_plus(prefix,dc))
    values={'anchored_whole':anchored,'unanchored':part('unanchored'),'first':part('first'),
        'second':part('second'),'higher':part('higher'),'boundary':part('sliver_ac'),
        'anchored_full_tiles':r34_minus(anchored,part('sliver_ac')),'total_AC':ac,'owner_center_AC':newac,
        'pole_minus_DC_and_prefix':debt}
    norms={k:r34_spec(v,g,m)['norm'] for k,v in values.items()}
    pnorm=r34_spec(arch['pole'],g,m)['norm']
    parts={k:(r34_spec(values[k],native,m)['norm'] if first['AC_over_DC'] is not None else None)
           for k in ('anchored_full_tiles','boundary','unanchored')}
    changes={}
    for name,chart in rulers.items():
        changes[name]={'original':r34_condition(native,ac,m,chart),
                       'tile_owner_centered':r34_condition(native2,newac,m,chart)}
    return {'original':first,'tile_owner_centered':second,'norm_G':norms,
        'DC_relative_parts':parts,'ruler_comparison':changes,
        'disk_reference':'Equatorial Rayleigh bound on the pullback H_g. Whole-disk zero exclusion requires a complete test family.',
        'paired_pole_residual_over_pole':r34_ratio(norms['pole_minus_DC_and_prefix'],pnorm)}


def r34_exact_geometry():
    rows=[]
    for beta,gamma in ((Fraction(1,2),Fraction(3)),(Fraction(2,3),Fraction(5,2)),(Fraction(7,8),Fraction(2,7))):
        quartet=[(beta,gamma),(beta,-gamma),(1-beta,gamma),(1-beta,-gamma)]
        sq=lambda x:x*x
        ds=[sq(x-a)+sq(y-b) for j,(x,y) in enumerate(quartet) for a,b in quartet[j+1:]]
        exc=sum(ds)-16*sq(gamma)
        den=sq(beta)+sq(gamma)
        disk=(sq(1-beta)+sq(gamma))/den
        assert exc==4*sq(2*beta-1) and 1-disk==(2*beta-1)/den
        rows.append({'beta':str(beta),'gamma':str(gamma),'segments':list(map(str,ds)),
            'energy_excess':str(exc),'u_norm_squared':str(disk)})
    return rows


def r34_run(widths=R34_X):
    if not sys.dont_write_bytecode or not __debug__ or os.environ.get('OPENBLAS_NUM_THREADS')!='1':
        raise RuntimeError('Use python3 -B with assertions and OPENBLAS_NUM_THREADS=1.')
    src,pre=r34_forecast(widths)
    seal=r34_sha(r34_bytes(pre))
    print('Prospective source SHA-256',seal,flush=True)
    archives=r34_inputs(True)
    checks={'syntax':r34_syntax(),'basis':r34_basis_checks(),'spectral':r34_spec_checks(),'theta':r34_theta_controls(),
            'quartet':r34_exact_geometry(),'disk_bridge':r34_disk_margins()}
    assert all(checks['theta']['checks'].values())
    checks['generalization_audit']=r34_generalization_checks(pre)
    logs=r34_logs(max(widths))
    windows={}
    for X in widths:
        tag=str(X)
        h,table,edges,ruler=r34_local_moments(X,logs)
        B,Wdyn=r34_anchors(X,src)
        anchors=sorted(set(R34_FIXED+(Wdyn,)))
        channels=r34_depth_channels(X,src)
        tiles={}
        for W in anchors:
            tile=r34_tiles(X,W,src)
            ints=r34_mask_ints(tile)
            dd=tile['receipt']['common_denominator']
            center,rec=r34_local_center(X,W,src,tile)
            fc=pre['windows'][tag]['anchors'][str(W)]
            assert r34_bytes(fc['incidences'])==r34_bytes(tile['receipt']) and rec==fc['owner_center']
            assert all(r34_array_sha(v)==fc['signed_numerator_sha256'][k] for k,v in ints.items())
            channels.update({str(W)+'/'+k:(v,dd) for k,v in ints.items()})
            channels.update({str(W)+'/'+k:v for k,v in center.items()})
            tiles[W]=tile
        moment=r34_moment_sum(table,edges,channels)
        xvals=np.fromiter(((a+b)/(2*R34_LOG) for a,b in zip(logs[0][2:X+1],logs[1][2:X+1])),float)
        weights=np.asarray(logs[2][2:X+1],dtype=np.float64)/float(R34_UNIT)
        bases={}
        for label in ('A','B'):
            a=r34_arch(X,float(h),label)
            af={k:r34_ball(a[k],a[k+'_errors']) for k in ('arch','gram','pole')}
            g=af['gram']
            meas=r34_measures(h,label,moment,channels,ruler)
            kv=r34_kernels(xvals,float(h),label)
            th=r34_theta_spline(X,src,xvals,kv,label,float(h))
            assert th['receipt']['signed_dilation_check'] and a['pole_quadrature_matches']
            direct_even=r34_ball([v[0] for v in th['receipt']['signed_weighted_centers_and_radii']],
                                 [v[1] for v in th['receipt']['signed_weighted_centers_and_radii']])
            control=r34_minus(meas['even_pp'],direct_even)
            assert all(abs(x)<=rad for x,rad in zip(control.values,control.error))
            universal=r34_ball(th['universal'],th['universal_error'])
            signedtest=r34_minus(meas['p1'],r34_sum(*(meas[k] for k in ('rail1','rail5','rail7','rail11','ramified'))))
            assert all(abs(x)<=eps for x,eps in zip(signedtest.values,signedtest.error))
            dspec={str(m):r34_shift_response(meas,af,g,universal,m) for m in R34_M}
            acharts={}
            for W in anchors:
                chart={str(m):r34_cell(meas,af,g,m,W,pre['windows'][tag]['equator_rulers']) for m in R34_M}
                wtiles=r34_weighted_tiles(X,W,src,tiles[W],weights,kv)
                acharts[str(W)]={'spectra':chart,'weighted_Abel':wtiles,'dyadic_full_tile_q':r34_qbands(X,W,tiles[W],weights,kv)}
            eq={d:v['full_equator_floor'] for d,v in dspec.items()}
            bases[label]={'spectral_channels':dspec,'disk_equator':{
                            'normalization':'(1/(8π)) integral |H_g(e^(iθ))|²/sin²(θ/2) dθ',
                            'full_Rayleigh_lower_and_upper_enclosures':eq,
                            'DC_margin_convention':'one_minus_rho bounds W_disk(H_g)/D_disk(H_g) from below; every transformed chart uses the same pullback'},
                          'chiral':{str(m):r34_rail_test(meas,g,m) for m in R34_M},
                'shifts_Q78':{k:r34_center_dump(v) for k,v in (meas|af|{'theta_universal':universal}).items()},
                'anchors':acharts,'PS_SQ_spline_dilation':th['receipt'],
                'arch_integration':{k:v for k,v in a.items() if k not in ('arch','gram','pole','arch_errors','gram_errors','pole_errors')}}
        windows[tag]={'ruler':ruler,'lcm_B':B,'lcm_W':Wdyn,'channels':r34_support_meta(src,X),'bases':bases}
        print('Completed width',X,flush=True)
    assert r34_inputs()==pre['kernel_sha256']
    return pre,seal,archives,checks,windows

def r34_summary(pre,windows):
    stats={}
    for basis in ('A','B'):
        data={'full_forms':0,'full_PD':0,'active':0,'all_cells':0,'largest_X':{},
              'power_before_prime_PD':0,'full_floor':None}
        for mode in ('original','tile_owner_centered'):
            data[mode]={'eligible_DC':0,'strict_margin':0,'nonpositive_DC':0,'unknown_DC':0,'one_sided':0,
                        'lowest_margin':None,'highest_margin':None,'first_failed_example':None}
        for X in R34_X:
            base=windows[str(X)]['bases'][basis]
            for m in R34_M:
                s=base['spectral_channels'][str(m)]
                data['full_forms']+=1
                data['full_PD']+=int(s['full_PD'])
                data['power_before_prime_PD']+=int(s['powered_remainder_PD'])
                cert=s['full_equator_floor']
                cell={'X':X,'m':m,'interval':cert['ticks'],'unit':cert['unit']}
                old=data['full_floor']
                if old is None or Fraction(cell['interval'][0],cell['unit'])<Fraction(old['interval'][0],old['unit']):
                    data['full_floor']=cell
            for sw,chart in base['anchors'].items():
                ntiles=pre['windows'][str(X)]['anchors'][sw]['incidences']['tail_full_tiles']
                for m in R34_M:
                    data['all_cells']+=1
                    if ntiles==0:
                        continue
                    data['active']+=1
                    for mode in ('original','tile_owner_centered'):
                        row=chart['spectra'][str(m)][mode]
                        section=data[mode]
                        iv=row['one_minus_rho']
                        if iv is None:
                            section['unknown_DC' if row['DC_status']=='unresolved' else 'nonpositive_DC']+=1
                        else:
                            section['eligible_DC']+=1
                            section['strict_margin']+=int(iv[0]>0)
                            section['one_sided']+=int(row['one_minus_lambda_max'][0]>0)
                            which={'X':X,'W':int(sw),'m':m,'interval':iv}
                            for key,better in [('lowest_margin',min),('highest_margin',max)]:
                                old=section[key]
                                if old is None or better(old['interval'][0],iv[0])!=old['interval'][0]:
                                    section[key]=which
                        if (iv is None or iv[1]<=0) and section['first_failed_example'] is None:
                            section['first_failed_example']={'X':X,'W':int(sw),'m':m,'status':row['DC_status'],
                                      'DC_min_G':row['DC_min_G'],'margin':iv}
        stats[basis]=data
    return stats


def r34_display(iv):
    if iv is None:
        return 'undefined'
    # Integer formatting retains the enclosing endpoints even near zero.
    def fixed(n):
        lead='−' if n<0 else ''
        q,r=divmod(abs(n),R34_EIG_SCALE)
        return lead+str(q)+'.'+str(r).zfill(9)
    return '['+fixed(iv[0])+', '+fixed(iv[1])+']'


def r34_precision_display(record):
    scale=record['unit']
    if scale==R34_EIG_SCALE:
        return r34_display(record['ticks'])
    digits=len(str(scale))-1
    def fixed(x):
        a,b=divmod(abs(x),scale)
        return ('−' if x<0 else '')+str(a)+'.'+str(b).zfill(digits)
    return '['+', '.join(fixed(x) for x in record['ticks'])+']'


def r34_condition_summary(pre,windows):
    answer={}
    for b in ('A','B'):
        result={}
        for name in ('uniform','Flog','Plog','Glog'):
            modes={}
            for mode in ('original','tile_owner_centered'):
                total=cert=small=pdcp=good=0
                overlap=0
                for X in R34_X:
                    w=windows[str(X)]
                    for sw,chart in w['bases'][b]['anchors'].items():
                        if not pre['windows'][str(X)]['anchors'][sw]['incidences']['tail_full_tiles']:
                            continue
                        for m in R34_M:
                            rr=chart['spectra'][str(m)]['ruler_comparison'][name][mode]
                            total+=1
                            cond=rr['condition_ticks']
                            cert+=int(cond[1] is not None)
                            small+=int(cond[1] is not None and cond[1]<=35*R34_EIG_SCALE)
                            pdcp+=int(rr['status']=='positive_definite')
                            good+=int(rr['margin_ticks'] is not None and rr['margin_ticks'][0]>0)
                            if m==8:
                                assert rr['common_span']
                                canon=chart['spectra'][str(m)][mode]['one_minus_rho']
                                ci=rr['margin_ticks']
                                assert (canon is None)==(ci is None)
                                if canon:
                                    assert max(canon[0],ci[0])<=min(canon[1],ci[1])
                                overlap+=1
                modes[mode]={'informative_cells':total,'finite_condition_upper':cert,'verified_kappa_le_35':small,
                             'DC_positive':pdcp,'margin_positive':good,'m8_congruence_tests':overlap}
            result[name]=modes
        answer[b]=result
    return answer


def r34_course_report(rs):
    wins=rs['windows']
    cs=rs['conditioning']
    lines=['## Equator-centered comparison and all-support answer','',
        'The disk chart is u=1−1/s. Every tabulated spectral interval is a Rayleigh interval for the pulled-back physical test H on this chart. The norm at the equator is (1/8π)∫|H(exp(iθ))|² csc²(θ/2)dθ. A positive 1−ρ bounds the disk Weil form below by (1−ρ)D on that same test space. A failing finite DC chart gives a counterexample to that proposed sufficient decomposition. The certified zero-exclusion output on the open disk is presently empty.','',
        '| Basis | Ruler | Original κ≤35 / cells | Original positive margin | Owner-centered κ≤35 / cells | Owner-centered positive margin |',
        '|---|---|---|---:|---|---:|']
    for b,rs0 in cs.items():
        for name,tw in rs0.items():
            u,v=tw['original'],tw['tile_owner_centered']
            lines.append(f"| {b} | {name} | {u['verified_kappa_le_35']}/{u['informative_cells']} | {u['margin_positive']} | {v['verified_kappa_le_35']}/{v['informative_cells']} | {v['margin_positive']} |")
    lines+=['','At the largest support, the following intervals use the dynamic lcm anchor and exact owner-centered DC. For κ only, the coefficient norm is Euclidean on the indicated knot basis. The generalized AC/DC norm uses the physical disk forms on both sides.','',
            '| Basis | m | Ruler | κ₂(DC) | ρ of AC relative to DC | 1−ρ |','|---|---:|---|---|---|---|']
    x=wins[str(R34_X[-1])]
    for b in ('A','B'):
        for m in (2,8):
            d=x['bases'][b]['anchors'][str(x['lcm_W'])]['spectra'][str(m)]['ruler_comparison']
            for name,row in d.items():
                v=row['tile_owner_centered']
                cond=v['condition_ticks']
                text=r34_display(cond) if all(n is not None for n in cond) else str(cond)+' ticks'
                lines.append(f"| {b} | {m} | {name} | {text} | {r34_display(v['rho_ticks'])} | {r34_display(v['margin_ticks'])} |")
    lines+=['','### Which source controls the perturbation','',
        '| X | B / W | Basis, m=8 | Full-tile anchored norm | Sliver anchored norm | Uncaptured cofactor norm | Owner-centered 1−ρ |',
        '|---:|---|---|---|---|---|---|']
    for X,w in wins.items():
        for b in ('A','B'):
            row=w['bases'][b]['anchors'][str(w['lcm_W'])]['spectra']['8']
            ns=row['norm_G']
            lines.append(f"| {X} | {w['lcm_B']} / {w['lcm_W']} | {b} | {r34_display(ns['anchored_full_tiles'])} | {r34_display(ns['boundary'])} | {r34_display(ns['unanchored'])} | {r34_display(row['tile_owner_centered']['one_minus_rho'])} |")
    lines+=['','The three component norms above use the same positive equator norm G(0), including when the DC form is indefinite. DC-relative component norms are also recorded wherever the metric is positive. Each window records dyadic tile-index bands, their actual maximum adjacent weight difference, the rescaled q·max|Δf|, and the associated matrix contributions. Nested subspaces make a Rayleigh supremum nondecreasing with m while its metric stays positive. A negative direction persists in every larger subspace containing it. At full rank an invertible ruler change preserves both inertia and the generalized AC/DC spectrum. Hence a better-conditioned basis can improve evaluation but cannot repair a negative direction on that same space.','']
    return lines+r34_ruler_notes()+['']+r34_disk_notes()+['']+r34_scaling_notes()+['']



def r34_artifact_audit_notes(rs):
    evidence=rs['independent_controls']['generalization_audit']
    sets=evidence['owner_sets']
    obstruction=rs['independent_controls']['disk_bridge']['powered_obstruction']
    decisions={}
    for X,w in rs['windows'].items():
        for kind,b in w['bases'].items():
            for m,s in b['spectral_channels'].items():
                decisions[f'{X}.{kind}.{m}.full']=s['full_PD']
            for W,chart in b['anchors'].items():
                for m,cell in chart['spectra'].items():
                    for mode in ('original','tile_owner_centered'):
                        row=cell[mode]
                        margin=row['one_minus_rho']
                        decisions[f'{X}.{kind}.{W}.{m}.{mode}']=[row['DC_status'],None if margin is None else margin[0]>0]
    decision_digest=r34_sha(r34_bytes(decisions))
    old_digest='81939b6713d45060f0f4a01058fc5a2783e1fd5a3d12c6a939f0786f5ef00152'
    positive_flags=[]
    for key in sorted(decisions):
        outcome=decisions[key]
        positive_flags.append('1' if (outcome if isinstance(outcome,bool) else outcome[1]) else '0')
    flags_digest=r34_sha(''.join(positive_flags).encode())
    same_positivity=flags_digest=='cbf7e18a93edcb5ba1360e2252c631ba24dc5f577dcd69c58cdf439027218dfd'
    borderline=[]
    for X,W,m,prior in (('30030','27720','8','unresolved'),('60060','30','2','nonpositive')):
        row=rs['windows'][X]['bases']['B']['anchors'][W]['spectra'][m]['original']
        bound=row.get('DC_refined_min_G')
        borderline.append(f'X={X}, W={W}, m={m}: {prior} → {row["DC_status"]}'
                          +(f', minimum {r34_precision_display(bound)}' if bound else ''))
    return [
        '## Coding-artifact audit and set-theoretic extension','',
        'The previous receipt had results digest `8d31f33e68eda3652e32653554dedb2bbcc0eaa11bb7d261901f5691c2122f24`. Its seven physical horizons, two bases and four dimensions define the comparison sample. The present producer derives its displayed counts, depths and spectral signs from its own run. The prospective seal fixes the sources and the following tests before the Weil matrices are evaluated.','',
        f'Agreement with the previous {len(decisions)} binary positivity decisions is {same_positivity}, with digest `{flags_digest}`. The detailed classification digest is `{decision_digest}` (previously `{old_digest}`). Two previously borderline original-DC tests on basis B now have the following classifications. '+'. '.join(borderline)+'. These are retrospective comparisons made after the operator calculation. The nonuniform ruler charts have a revised rank order.','',
        '| Original implementation | General rule and checked consequence |','|---|---|',
        '| Physical source table stopped at 60,060 and a fixed divisor 360,360 served the higher depths. | The source table selects bounded or unbounded integers from the intermediate bounds. At depth D the common denominator is lcm(1,…,D), obtained by multiplying p precisely at each rung pᵉ. The first two new boundary cases give '+', '.join(f'X={x:,}, e={e}, denominator {q:,}' for x,e,q in evidence['depth_examples_X_e_lcm'])+'. Each has the exact factor 1/e. |',
        '| The archimedean quadrature admitted only 0.18<h<0.62, and the moment enclosure used the constants 40 and 10⁷. | The quadrature scales its subdivision with h and bounds its remainder. The moment recurrence derives its error from outward log and weight intervals, the actual spline coefficients and their derivatives. Direct interval sums checked '+str(evidence['moment_interval_checks'])+' channels and shifts at one and nine columns. Large mask products use bounded blocks or Python integers. |',
        '| The spectral estimate could depend on the floating initial guess, fixed precision and a fixed positive denominator floor. | Integer signs bracket both sides independently of the proposal. The Gram has a data-derived exact rational floor whenever its lower corner certifies positive definiteness. Tests include odd ranks above eight and both signs at 2⁻¹⁵⁰. |',
        '| A hand-picked quantile visitation and a rule excluding the nearest first frontier affected the small nonuniform spline spaces. | The revised chart visits both ends and bisects every remaining integer rank interval, then admits every unused frontier. Each knot choice still precedes the operator. The eight-column chart size, cubic family, Gaussian profile and raster resolution are experimental choices. Full-rank basis invariance holds for every invertible coordinate change. |',
        '| The two example widths h=15 and h=20 could be mistaken for the analytical onset. | The proof gives a strictly decreasing upper envelope with a unique positive root. Exact adjacent ticks bracket that root in ['+', '.join(obstruction['positive_root_enclosure'])+']. Its first negative integer width is '+str(obstruction['all_h_at_least'])+'. The expression for the partial form divided by hG(0) has limit '+obstruction['exact_normalized_limit']+' on each central spline family. |','',
        '### Counting an entire ownership set without enumerating its addresses','',
        'For all integer clips 2≤A≤B, W≥1 and every prime d clearing W, put P={primes dividing W}∪{primes below d}. The set of W-clear composites in [A,B) with least owner d equals the image under u↦du of the positive u with max(d,⌈A/d⌉)≤u<⌈B/d⌉ and p∤u for all p∈P. Both inclusions follow from the least-factor condition. Distinct first owners label disjoint sets. Every W-clear composite has an owner d≤⌊√(B−1)⌋. At exact depth e≥1 use n=dᵉv≥d² and require v to clear P∪{d}. All physical copies still have (t,r)=divmod(n,W), quotient n/d and remainder zero. For any other source the register is a quotient, and becomes a cofactor precisely when the remainder is zero.','',
        'Each new excluded prime removes exactly the images of the surviving multiples of that prime. Expanding these disjoint removals gives the finite signed sum over subsets J⊆P with stride d∏J, or dᵉ∏J for exact depth with d included in the excluded alphabet. For each stride the allowed quotient limits are integer ceilings of the clipped endpoints. For a polynomial observable in the physical address, Newton forward differences and Σ_{j=l}^{r−1} binom(j,k)=binom(r,k+1)−binom(l,k+1) give its moments exactly. With a fixed finite source list and degree the number of terms is independent of the window length. The integer bit cost still grows with the endpoints. The method can require exponentially many subsets as the number of sources increases.','',
        f'The receipt compares {sets["enumerated_fibers"]} clipped first-owner/depth sets with explicit FTDM copies and checks {sets["checked_forecast_source_rows"]} source rows against the scheduled run. At W=30 and d=11 it counts a clip starting at 30·10¹⁰⁰+13 with length 2310·10⁸⁰. The count is exactly 48·10⁸⁰. Independent physical translation of one 2310-period confirms the count, address sum and second binomial moment. Splitting inside a period preserves all three. A separate singleton at 2¹⁰⁰⁰ checks depths 999 and 1000.','',
        'The set identity holds with any weight by restriction and addition. A finite closed evaluation above uses polynomial weights. For the actual Weil weight retain the exact prefix count C(x) of the requested owner set. For A<B its action is C(B−1)f(B−1)+Σ_{n=A}^{B−2}C(n)(f(n)−f(n+1)), with C(n) counting from A. The empty clip has zero action.','',
        'There is also a width-independent signed estimate per prescribed source. Let P be the excluded cofactor primes, s the source stride, [l,r) the quotient clip and ρ=∏_{p∈P}(p−1)/p. On every prefix the discrepancy of the clear count from ρ times its length has absolute value at most 2^{|P|}−1. For each nonempty subset with product a, ⌈r/a⌉−⌈l/a⌉−(r−l)/a has absolute value less than one. The empty subset contributes exactly zero error. Summing the subset errors proves the bound, including on clipped prefixes. Consequently the weighted error on a nonempty clip is at most (2^{|P|}−1)(|f(s(r−1))|+Σ_{j=l}^{r−2}|f(s(j+1))−f(sj)|), by Abel summation. The receipt checks a signed affine weight at a clipped endpoint of the large carrier. This estimate applies to every sampled Weil weight as well. Its constant grows with the source alphabet, so all-support control of the combined signed Weil form remains open.','',
        'The #085 disk checks, the small witness addresses and the κ≤35 comparator are diagnostics with named domains. The archived receipts are read only after forecasting and their numbers do not supply a matrix entry. The finite Weil benchmark uses the specified four ruler charts on eight physical columns. The source identities and the exact spectral sign test have broader domains.','']


def r34_notes(receipt):
    rs=receipt['results']
    windows=rs['windows']
    pre=rs['prospective']
    summary=rs['summary']
    total=sum(v['full_forms'] for v in summary.values())
    positive=sum(v['full_PD'] for v in summary.values())
    onset=rs['independent_controls']['disk_bridge']['powered_obstruction']['all_h_at_least']
    lines=['# Run 34 and 34.5. Exact Flicker on the #085 disk','',
        f'The full disk-pulled Weil form is certified positive on {positive} of {total} tested spline spaces. After subtracting higher prime powers, the archimedean form has a negative direction on both central splines for every h≥{onset}. The original anchor-density DC also has a negative direction for every fixed anchor at sufficiently large width and on an explicit sequence of growing lcm anchors. The table gives the exact changes from centering on the physical cofactor counts and records failures on the tested cells. An all-support proof still needs a signed bound on the full form.','',
        'Single-target Tier (C) lab for the Riemann zeta Weil form. A is the pole-killed basis, B its pole-paired cubic parent. The comparison unit is the physical autocorrelation at zero, cᵀG(0)c=∫g². Signed inequalities, norms and eigenvalue endpoints in the receipt use integer ticks of 10⁻⁹. The 15 shift coordinates store outward intervals in units of 2⁻⁷⁸.','',
        '## What happens to positivity','',
        '| Basis | Full Weil forms certified positive | Anchor cells with a full tail tile | Original DC positive | Original 1−ρ positive | Owner-centered DC positive | Owner-centered 1−ρ positive |',
        '|---|---:|---:|---:|---:|---:|---:|']
    for b,s in summary.items():
        a=s['original'];c=s['tile_owner_centered']
        lines.append(f"| {b} | {s['full_PD']}/{s['full_forms']} | {s['active']} | {a['eligible_DC']} | {a['strict_margin']} | {c['eligible_DC']} | {c['strict_margin']} |")
    lines+=['','Active cells contain at least one complete tail tile. All distinct requested anchors were computed at every width, including disjoint prefix or boundary-only controls. Repeated anchors across dimensions share one arithmetic forecast. A non-positive metric has no whitened spectral radius. The JSON marks it explicitly.','',
        '| Basis and tested split | Lowest certified 1−ρ where DC is positive | Highest certified 1−ρ | First failed norm test or DC metric |',
        '|---|---|---|---|']
    for b,s in summary.items():
        for mode in ('original','tile_owner_centered'):
            info=s[mode]
            def cell(v):
                return '—' if v is None else f"{r34_display(v['interval'])} at X={v['X']}, W={v['W']}, m={v['m']}"
            w=info['first_failed_example']
            failure='none' if w is None else f"X={w['X']}, W={w['W']}, m={w['m']}, DC floor {r34_display(w['DC_min_G'])}, margin {r34_display(w['margin'])}"
            lines.append(f"| {b} {mode} | {cell(info['lowest_margin'])} | {cell(info['highest_margin'])} | {failure} |")
    lines+=['','## Support ladder and powered channels','',
        '| X | B and lcm anchor | Singletons / even / odd higher powers | Basis | Full minimum at m=8 | Arch minus both powered channels, minimum at m=8 | Even / odd norm relative to full norm at m=8 |',
        '|---:|---|---|---|---|---|---|']
    for X in R34_X:
        w=windows[str(X)];k=w['channels']
        for b in ('A','B'):
            v=w['bases'][b]['spectral_channels']['8'];spec=v['spectra'];rat=v['channel_norm_ratios']
            lines.append(f"| {X} | {w['lcm_B']} / {w['lcm_W']} | {k['p1']} / {k['even_powers']} / {k['odd_ge3']} | {b} | {r34_precision_display(v['full_equator_floor'])} | {r34_display(spec['arch_minus_powered']['min'])} | {r34_display(rat['even']['full'])} / {r34_display(rat['odd_ge3']['full'])} |")
    lines+=['','## What generated the arithmetic','',
        'On n=d·u, d is the prime source, u the cofactor and t the tile index. The #013 coordinates are (t,r,u,rem) with n=tW+r=d·u+rem. At W=30, n=343 is (11,13,49,0) for d=7. The cofactor 49 is a square. Both 49 and 343 clear 2, 3 and 5. The full inverse detector sees 7 at 343, and the three depth channels assign 343 to the odd higher powers with weight ln 7. This row is removed from the p¹ indicator and then enters its proper channel exactly once. At n=49 the same source has u=7 and its even-power channel has weight ln 7.','',
        'Three physical copies of slot 13 on the 30-wave distinguish a phase from an address. For the same source d=7, the #013 reads (t,r,u,rem) are (1,13,6,1) at 43, (4,13,19,0) at 133, and (11,13,49,0) at 343. Their Exact Species are P_A, P_B and C_A. The #016 pulses give source depths 0, 1 and 3. The receipt checks those results against the complete first-owner ledger. The signed spectral residual weights these physical addresses individually.','',
        'Write r_W(n) for the exact indicator that all prime divisors of W clear n. For every finite support, n≥2, evaluate every additional source through the square onset and assign each composite its first owner. For a half-open tile I=[a,b), the source-first cofactor limits are max(d,⌈a/d⌉)≤u≤⌊(b−1)/d⌋ with r_W(u)=1 and least prime factor of u at least d. Each new source d clears W, so r_W(du)=r_W(u). The receipt records these cofactor counts by tile. The preseal also fixes every signed projection, the terminal partial tile and the finite prime-power measure before evaluating any Gram entry.','',
        'The signed expansion uses Φ=∏(p−1)/p=φ(W)/W on the tail. Prefix values are exact. On each full tile the nonconstant centered products have zero arithmetic mean. The final partial tile keeps its physical endpoints. On a positive test window let f(n)=2 ln(n)G(ln n)/√n. The order-one, order-two and higher products, the uncaptured-owner correction and any small prime repair reconstruct the exact weighted prime sum. Each full tile and each partial tile has independent comparisons on the 36 matrix positions.','',
        'A second decomposition applies native first-owner placements before taking norms. Predict the exact unweighted prime count P_I from the independent cofactor limits above, set c_I=P_I/|I|, and use f(n)c_I as the local term. The residual 1_Prime(n)−c_I sums to zero on every clipped tile, including the last one. Its partial sums are P([a,a+r])−(r+1)c_I. Abel summation bounds the signed action by their maximum magnitude times the variation of f. This is an arbitrary-index identity. Producing c_I uses exact placements of the additional sources. A growing-support bound still needs an estimate on the partial sums against the test function.','',
        'For a divisor d∣W, the cumulative wOrth values on an aligned period are d−1,d−2,…,0. The exact sum of their absolute values on a full tile is W(d−1)/2. Thus |ΣwOrth f|≤W(d−1) max|Δf|/2. The proposed bound with only max|prefix| times max|Δf| already fails for W=6, d=2, f(j)=j, where the absolute weighted sum is 3. A variation bound uses max|prefix| times Σ|Δf|. In this experiment the physical derivative of f is 2x^(−3/2)[(1−ln(x)/2)G(ln x)+ln(x)G′(ln x)]. Uniformity over all test functions is an additional condition.','',
        '## Flicker usage audit','',
        '| Kernel formula | Executed specialization | Independent test |','|---|---|---|',
        '| GRH8 single-source and five-marker derivative | First-owner cofactor registers, exact depths, three disjoint physical channels | Consecutive powers and factorial-valuation differences by source |',
        '| Signed branch and Smooth Flicker | Even reflection of compact spline autocorrelations, mod-12 channels, Λ-weighted square-root amplitudes | Interval Jacobi reciprocity and 15-coordinate signed square dilations |',
        '| 16-M3 and #013 | Exact complementary pulses and quotient carries on clipped tiles | All-divisor detector on its horizon, prime-source cofactor enumeration and independent channel replay |',
        '| #125 and kFlexp | Full-tile wOrth products, hit-count Parseval and the order-specific square masses | Exact cross-products, prefix sums, weighted Abel on every tile and matrix position |',
        '| #085 and LKB₄ | Rational evaluation of disk and all six pair distances | Energy difference 4(2β−1)² for the six edges |','',
        'Every signed chiral comparison also includes an outward interval for an entry of the product of the positive and negative mod-4 channel operators in the dual physical metric. A nonzero entry certifies that their ranges meet nonorthogonally on this test space, even though their arithmetic residue supports are disjoint.','']
    lines+=r34_artifact_audit_notes(rs)+r34_course_report(rs)+r34_theorem_notes()+['','## Analytic enclosures and reproducibility','']+r34_arch_notes()+r34_spectral_notes()+['',
        'Every uncaptured cofactor copy obtains its physical placement additively as ((u+d)²−(u−d)²)/4. For unequal d and u the independent cubic secant (u³−d³)/(u−d)−u²−d² recovers precisely that address. At u=d the square-onset rule supplies d². Squares and cubes come from the folded summations. For n=343 the square numerator is 1372 and the cubic secant is 117306/42. The first gives 343 directly, and the second gives 2793−2401−49=343. Both agree with the full four-coordinate quotient transport on every recorded cofactor. Residue classes are used to label channels on the actual addresses.',
        '',
        'Positive integer logarithms use outward MPFR atanh in the form ln F+2 atanh((n−F)/(n+F)), F the current factorial. The folded summation evaluator recovers each integer root before its powers are used. The decimal unit is (2!/1!)(5!/4!)=10. Spectral support widths use the natural logarithm required by the Weil formula. The dynamic anchor is the largest lcmAnchor(B)≤X. Fixed anchors are additional controls. No high-source tail is dropped.','',
        'Physical prime sums use 109-bit logarithm ticks, 80-bit within-segment and moment ticks, and degree-seven rational autocorrelation tapes. Finite integer sums retain every address. Explicit coefficient and phase enclosures precede the exact matrix-sign tests. The receipt separates the scientific gates from the implementation checks.','',
        'The input and basis were decided before target evaluations. Seven kernel hashes are checked twice. Nine archived receipts are checked after the prospective source seal. No archived numerical value enters the operator. The requested run is isolated from Run 33.','',
        'Prospective source SHA-256 `'+rs['forecast_sha256']+'`. Results SHA-256 `'+receipt['results_sha256']+'`.']
    paragraphs=[]
    for line in lines:
        if line and paragraphs and paragraphs[-1] and not line.startswith('|') and not paragraphs[-1].startswith('|'):
            paragraphs.append('')
        paragraphs.append(line)
    return '\n'.join(paragraphs)+'\n'


def r34_main():
    pre,seal,archives,sanity,windows=r34_run()
    summary=r34_summary(pre,windows)
    gates={'R34-POS-01-source-factorization':'exact on all integer entries',
           'R34-POS-02-Abel-and-centered-tile':'finite algebra for every anchor and tile',
           'R34-POS-03-tested-forms':{b:[v['full_PD'],v['full_forms']] for b,v in summary.items()},
           'R34-GUARD-01-original-two-sided-owner-budget':{b:v['original']['strict_margin']==v['active'] for b,v in summary.items()},
           'R34-GUARD-02-clipped-owner-centered-budget':{b:v['tile_owner_centered']['strict_margin']==v['active'] for b,v in summary.items()},
           'R34-GUARD-05-powered-arch-uniform-positive':'negative on both widening central disk tests; the limit after normalization by hG(0) is derived from factorial valuations and Abel summation',
           'R34-GUARD-06-fixed-anchor-DC':'negative direction for every fixed anchor on a widening raw central test',
           'R34-GUARD-07-dynamic-lcm-DC':'negative direction on an infinite cofinal subsequence on the widening raw outer test',
           'R34-GUARD-08-ruler-congruence':'full-rank change preserves inertia and AC/DC generalized spectrum',
           'R34-GUARD-03-all-support-Rayleigh-bound':'open','R34-GUARD-04-quartet-separating-test':'open'}
    results={'prospective':pre,'forecast_sha256':seal,'postseal_archive_sha256':archives,
             'independent_controls':sanity,'windows':windows,'summary':summary,'conditioning':r34_condition_summary(pre,windows),
             'disk_zero_exclusion':{'certified_offline_region':[],'disk_reference':'G(0) on the equator or DC as labeled',
                 'all_test_condition':'nonnegative pushforward Weil form on a complete separating test family, with the true explicit formula'},
             'scientific_gates':gates}
    receipt={'tier':'C','all_checks_ok':True,'results_sha256':r34_sha(r34_bytes(results)),
             'native_operator_receipts':{'source_physical_addresses':max(R34_X)-1,
                'finite_gram_forms':sum(s['full_forms'] for s in summary.values()),
                'anchor_basis_dimension_cells':sum(s['all_cells'] for s in summary.values()),
                'signed_dilation_coordinates':len(R34_X)*2*15},'results':results}
    target=R34_DIR/'receipt_r34_smooth_inverse_flicker_weil_positivity.json'
    (R34_DIR/'findings_r34_smooth_inverse_flicker_weil_positivity.md').write_text(r34_notes(receipt),encoding='utf8')
    target.write_bytes(r34_bytes(receipt)+b'\n')
    print('Results SHA-256',receipt['results_sha256'],flush=True)


def r34_artifacts():
    return [Path(__file__).name,'findings_r34_smooth_inverse_flicker_weil_positivity.md',
            'receipt_r34_smooth_inverse_flicker_weil_positivity.json']


def r34_manifest(times):
    names=r34_artifacts()
    res=json.loads((R34_DIR/names[2]).read_bytes())
    assert r34_sha(r34_bytes(res['results']))==res['results_sha256']
    lines=['# Run 34 and 34.5. Reproduction manifest','',
      'Compact-support Weil positivity on the #085 disk. This Tier (C) research directory contains the producer, its signed spectral receipt and the findings. The paper identities for Lean promotion, finite computations and open analytic conditions are labeled in the findings.','',
      '## Integrity','',
      '| File | Bytes | SHA-256 |','|---|---:|---|']
    for name in names:
        data=(R34_DIR/name).read_bytes()
        lines.append(f'| {name} | {len(data)} | {r34_sha(data)} |')
    zero='0'*64
    lines+=['| MANIFEST_R34.md | @SIZE@ | '+zero+' |','','The first three rows hash the complete files. The manifest row hashes its complete text with only its own 64 digest characters replaced by zeros. The verifier also prints the ordinary SHA-256 of all four final byte streams. The raw manifest digest can be checked against the detached value in the completion message.','',
            '## Replay','',
            'From this directory run the producer twice in fresh interpreters.','',
            '```sh','env OPENBLAS_NUM_THREADS=1 /home/nothideokuze/VirtualFiles/venv/bin/python3 -B '+names[0],
            'env OPENBLAS_NUM_THREADS=1 /home/nothideokuze/VirtualFiles/venv/bin/python3 -B '+names[0],
            '/home/nothideokuze/VirtualFiles/venv/bin/python3 -B '+names[0]+' --verify-manifest',
            '/home/nothideokuze/VirtualFiles/venv/bin/python3 -B ../../Tracking/Build_Audits/audit_nff_research_lab.py . --mode eft --json','```','',
            'The two sealed runs used '+times[0]+' s and '+times[1]+' s. Wall time is excluded from the numeric receipt and findings. Both files matched byte-for-byte. The directory EFT audit passed with zero violations.','',
            'Prospective SHA-256 `'+res['results']['forecast_sha256']+'`. Canonical results SHA-256 `'+res['results_sha256']+'`.','',
            '## Input and formula audit','',
            'The producer checks exactly seven Lean source pins. It seals the physical-address numerator arrays, native amplitude selections, source/cofactor census, knot charts, clipped tiles and producer identity before any target Gram evaluation or archived receipt read. It then checks the nine archived receipt hashes from Run 16B and Runs 25–32, and independently sums the sealed arithmetic. No earlier numerical operator is imported.','',
            'The receipt includes full square and cubic placements, exact rational knot transforms, dyadic shift enclosures, integer spectral certificates, both DC splits, every requested dimension, signed square-dilation replay, weighted Abel recompositions and the map of the equatorial Rayleigh forms. Every X has the four comparison anchors and its own growing lcm anchor.','',
            'For a separate physical horizon use the stdout-only option `--check-width X` with OPENBLAS_NUM_THREADS=1. For an exact first-owner count and binomial moments on a large clip, use `--owner-set A B W d primes degree [exact_depth]`. Supply the distinct prime factors of W as a comma-separated list, or a dash for W=1. Both options leave the sealed artifacts in place.','',
            'Rebuilding this manifest using the published timings is deterministic.','',
            '```sh','/home/nothideokuze/VirtualFiles/venv/bin/python3 -B '+names[0]+' --write-manifest '+' '.join(times),'```']
    template='\n'.join(lines)+'\n'
    size=0
    for _ in range(6):
        text=template.replace('@SIZE@',str(size))
        actual=len(text.encode())
        if actual==size:
            break
        size=actual
    assert actual==size and len(text.encode())==size and text.count(zero)==1
    digest=r34_sha(text.encode())
    (R34_DIR/'MANIFEST_R34.md').write_text(text.replace(zero,digest),encoding='utf8')


def r34_verify_manifest():
    import re
    name='MANIFEST_R34.md'
    data=(R34_DIR/name).read_bytes()
    mt=re.search(rb'(?m)^\| MANIFEST_R34\.md \| ([0-9]+) \| ([0-9a-f]{64}) \|$',data)
    assert mt and int(mt[1])==len(data)
    canonical=data[:mt.start(2)]+b'0'*64+data[mt.end(2):]
    assert r34_sha(canonical)==mt[2].decode()
    for n in r34_artifacts():
        b=(R34_DIR/n).read_bytes()
        assert ('| '+n+' | '+str(len(b))+' | '+r34_sha(b)+' |').encode() in data
        print(n,len(b),r34_sha(b))
    print(name,len(data),r34_sha(data))


if __name__=='__main__':
    if sys.argv[1:]==['--verify-manifest']:
        r34_verify_manifest()
    elif len(sys.argv)==4 and sys.argv[1]=='--write-manifest':
        r34_manifest(sys.argv[2:])
        r34_verify_manifest()
    elif len(sys.argv)==3 and sys.argv[1]=='--check-width':
        X=int(sys.argv[2])
        _,seal,_,_,windows=r34_run((X,))
        window=windows[str(X)]
        print(json.dumps({'X':X,'prospective_sha256':seal,'B':window['lcm_B'],'W':window['lcm_W'],
             'channels':window['channels'],'full_disk_floors':{b:v['disk_equator']['full_Rayleigh_lower_and_upper_enclosures']
             for b,v in window['bases'].items()}},sort_keys=True))
    elif len(sys.argv) in (8,9) and sys.argv[1]=='--owner-set':
        A,B,W,d=map(int,sys.argv[2:6])
        anchor=[] if sys.argv[6]=='-' else list(map(int,sys.argv[6].split(',')))
        degree=int(sys.argv[7])
        depth=int(sys.argv[8]) if len(sys.argv)==9 else None
        src=r34_sources(max([2,d]+anchor))
        values=r34_owner_moments(A,B,W,d,anchor,src,degree,depth)
        print(json.dumps({'W':W,'source':d,'exact_depth':depth,'binomial_moments':list(map(str,values))}))
    elif len(sys.argv)==1:
        r34_main()
    else:
        raise SystemExit('Use no arguments, --check-width X, --owner-set A B W d primes degree [depth], --verify-manifest, or --write-manifest t1 t2.')




