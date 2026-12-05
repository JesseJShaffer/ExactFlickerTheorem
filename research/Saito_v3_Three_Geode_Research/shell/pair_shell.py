"""Physical-shell divisor sums and common-phase fourth-root moment diagnostics."""
import argparse
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import gcd, isqrt, lcm
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
POINTS = (10000, 48925, 100000, 250000, 1000000)
TICKS = 10**10
LOG_PREC = 10**16
UNITS = 20
M0, PRIME, SQ = 0, 1, 2
SINGLES, PAIRS, BANDS = 3, 8, 13
NEAR, FAR, SLOTS = 17, 18, 19
CLASSES = {1:0, 5:1, 7:2, 11:3}

def ceil_div(a, b):
    return -(-a//b)

def eighth_root(x):
    return isqrt(isqrt(isqrt(x)))

def primes_to(limit):
    table = bytearray(b'\1') * (limit+1)
    for p in range(2, isqrt(limit)+1):
        if table[p]:
            table[p*p::p] = bytes((limit-p*p)//p+1)
    return [p for p in range(2, limit+1) if table[p]]

@lru_cache(None)
def log_table(i):
    # log(1+i/1024) = 2*atanh(i/(2048+i)), with |i/(2048+i)|<=1/3.
    u,v = i,2048+i
    a,b = LOG_PREC*u//v,ceil_div(LOG_PREC*u,v)
    lo,hi = 2*a,2*b
    for k in range(3,48,2):
        a = a*u*u//(v*v)
        b = ceil_div(b*u*u,v*v)
        lo += 2*a//k
        hi += ceil_div(2*b,k)
    # Remaining tail <= 2*(1/3)^49/[49*(1-1/9)] < 1/LOG_PREC.
    return lo,hi+1

def log_integer(q):
    e = q.bit_length()-1
    unit = 1 << e
    mant, rem = divmod(1024*q,unit)
    den = mant*unit
    lo,hi = log_table(mant-1024)
    base_lo,base_hi = log_table(1024)
    # For z=rem/den, use alternating log1p bounds through degrees 4 and 5.
    power, denom = rem, den
    for k in range(1,6):
        if k%2:
            if k<5:
                lo += LOG_PREC*power//(k*denom)
            hi += ceil_div(LOG_PREC*power,k*denom)
        else:
            lo -= ceil_div(LOG_PREC*power,k*denom)
            hi -= LOG_PREC*power//(k*denom)
        power *= rem
        denom *= den
    return lo+e*base_lo,hi+e*base_hi

def weight_banks():
    canonical = {1:20,6:-20,10:-20,15:-20,30:-20}
    minjump = {1:20,2:-1,3:-1,6:-17,10:-16,15:-16,30:-32}
    products = [1,1]
    phi = [1,1]
    for p in (2,3,5,7):
        i = min(range(2),key=products.__getitem__)
        products[i] *= p
        phi[i] *= p-1
    reset = {1:UNITS, **{g:-v*UNITS//2 for g,v in zip(products,phi)}}
    banks = {}
    for name,w,weights in [('canonical30',30,canonical),('minjump30',30,minjump),('two_group210',210,reset)]:
        vals = [weights.get(gcd(j,w),0) for j in range(w)]
        assert sum(vals)==0
        banks[name] = vals
    return banks

def sparse_factor_fibres(L,U,minimum):
    """Segment the interval and divide precisely the multiples of each endpoint-derived prime."""
    primes = primes_to(isqrt(U))
    block = 65536
    for first in range(L+1,U+1,block):
        last = min(first+block-1,U)
        tails = list(range(first,last+1))
        factors = [[] for _ in tails]
        for p in primes:
            if p*p>last:
                break
            for idx in range((-first)%p,len(tails),p):
                x = tails[idx]
                while x%p==0:
                    if p>minimum:
                        factors[idx].append(p)
                    x //= p
                tails[idx] = x
        for i,(x,fs) in enumerate(zip(tails,factors)):
            if x>minimum:
                fs.append(x)
            yield first+i,fs

def score(cell, atoms, N):
    cell[M0] += 1
    if len(atoms)==1:
        cell[PRIME] += 1
        return
    q = 1
    for p in atoms:
        q *= p
    hits = tuple(p for i,p in enumerate(atoms) if (i==0 or p!=atoms[i-1]) and p*p<=q)
    if len(atoms)==3 and len(hits)==2:
        cell[SQ] += 1
    for p in hits:
        cell[SINGLES+CLASSES.get(p%12,4)] += 1
    for p,r in combinations(hits,2):
        cell[PAIRS+CLASSES.get(p%12,4)] += 1
        v = p*r
        band = 0 if v*v<=N else 1 if v<=N else 2 if v*v<=N**3 else 3
        cell[BANDS+band] += 1
        cell[NEAR] += int(2*v>=N and v<=2*N)
        cell[FAR] += int(v>2*N)

def divisor_rows(N):
    L,U = N*N,N*N+2*N
    T = eighth_root(N**9)
    zmin = isqrt(isqrt(T))
    rows = {}
    for m,factors in sparse_factor_fibres(L,U,zmin):
        for rank in range(1,min(3,len(factors))+1):
            seen = set()
            for atoms in combinations(factors,rank):
                # Equal prime factors yield the same divisor. Combinations of an
                # ordered multiset can repeat nonconsecutively, so dedupe per rank.
                if atoms in seen:
                    continue
                seen.add(atoms)
                q = atoms[0] if rank==1 else atoms[0]*atoms[-1] if rank==2 else atoms[0]*atoms[1]*atoms[2]
                if q<=T:
                    continue
                j=m//q
                if j<2 or (rank>1 and j*atoms[0]**4<=U):
                    continue
                row=rows.get(j)
                if row is None:
                    row=[0]*SLOTS
                    rows[j]=row
                score(row,atoms,N)
    return rows

def quotient_oracle(N):
    """Independent j-first trial division; only used for the small replay cases."""
    L,U,T = N*N,N*N+2*N,eighth_root(N**9)
    rows = {}
    for j in range(2,U//(T+1)+1):
        z=isqrt(isqrt(U//j))
        row=[0]*SLOTS
        for q in range(max(T,L//j)+1,U//j+1):
            x=q
            fs=[]
            p=2
            while p*p<=x:
                while x%p==0:
                    fs.append(p)
                    x//=p
                p+=1
            if x>1:
                fs.append(x)
            if len(fs)==1 or fs[0]>z:
                assert len(fs)<=3
                score(row,fs,N)
        if row[M0]:
            rows[j]=row
    return rows

def dot_by_phase(hist,weights):
    return [sum(v*weights[(s+i)%len(weights)] for i,v in enumerate(hist)) for s in range(len(weights))]

def encode_fraction(x,den):
    g=gcd(x,den)
    return str(x//g)+'/'+str(den//g)

def evaluate(N, rows):
    L,U = N*N,N*N+2*N
    banks=weight_banks()
    period=lcm(*(len(ws) for ws in banks.values()))
    hist=[[0]*period for _ in range(SLOTS)]
    tail_hists={w:[[0]*w for _ in range(4)] for w in {len(ws) for ws in banks.values()}}
    length_hist=[0]*period
    totals=[0]*SLOTS
    Ulog=log_integer(U)
    t_l=eighth_root(N**9*TICKS**8)
    jlimit=U*TICKS//t_l
    max_log_width=0
    hasher=sha256()
    for j in range(2,jlimit+1):
        s=j%period
        # Tick-scaled real length: both endpoints are enclosed within one tick.
        lo=max(0,U*TICKS//j-max(ceil_div(L*TICKS,j),t_l+1))
        hi=max(0,ceil_div(U*TICKS,j)-max(L*TICKS//j,t_l))
        assert 0<=hi-lo<=2
        length_hist[s]+=lo
        row=rows.get(j)
        if row is None:
            continue
        f=log_integer(j)
        lo=(Ulog[0]-f[1])*TICKS//LOG_PREC
        hi=ceil_div((Ulog[1]-f[0])*TICKS,LOG_PREC)
        max_log_width=max(max_log_width,hi-lo)
        n1=sum(row[SINGLES:PAIRS])
        n2=sum(row[PAIRS:BANDS])
        assert n2==sum(row[BANDS:BANDS+4])
        assert 3*row[PRIME]==3*(row[M0]-n1)+2*n2+row[SQ]
        hasher.update((str(j)+':'+','.join(map(str,row))+'\n').encode())
        for w,tail_hist in tail_hists.items():
            if j>w:
                for i,k in enumerate((BANDS+1,BANDS+2,NEAR,FAR)):
                    tail_hist[i][j%w]+=lo*row[k]
        for a,count in enumerate(row):
            totals[a]+=count
            hist[a][s]+=count*lo
    assert len(rows)==sum(1 for j in rows if 2<=j<=jlimit)
    out={}
    for name,ws in banks.items():
        M=len(ws)
        vals=[dot_by_phase(h,ws) for h in hist]
        lengths=dot_by_phase(length_hist,ws)
        length=lengths[0]
        wmax=max(map(abs,ws))
        Wden=TICKS*UNITS
        # s-axis length, signs and second moments are exact for the rational log lower surrogate.
        comp=[[2*vals[PAIRS+i][s]-3*vals[SINGLES+i][s] for s in range(M)] for i in range(5)]
        joint=[sum(c[s] for c in comp) for s in range(M)]
        indep=sum(max(c) for c in comp)
        assert all(sum(v)==0 for v in vals) and indep>=max(joint)
        pair_m=sum(v[0] for v in vals[PAIRS:BANDS])
        single_m=sum(v[0] for v in vals[SINGLES:PAIRS])
        d=3*(vals[M0][0]-single_m-length)+2*pair_m
        rowerr=lambda count: max_log_width*wmax*count
        ev=sum(totals[SINGLES:PAIRS])
        ep=sum(totals[PAIRS:BANDS])
        derr=rowerr(3*totals[M0]+3*ev+2*ep)+6*wmax*(jlimit-1)
        norm=3*Wden*N
        frac_per_million=lambda x,e,den: [(x-e)*10**6//den,ceil_div((x+e)*10**6,den)]
        phase_mass=[]
        for k in list(range(BANDS,BANDS+4))+[NEAR,FAR]:
            vs=vals[k]
            # variance over uniformly translated common phase of the exact signed, quantized statistic
            phase_mass.append({'signed_log_mass_over_N_millionths':frac_per_million(vs[0],rowerr(totals[k]),Wden*N),
                'phase_variance_over_N_squared':encode_fraction(sum(x*x for x in vs),M*(Wden*N)**2),
                'phase_rms_over_N_millionths':isqrt(sum(x*x for x in vs)*10**12//(M*(Wden*N)**2)),
                'mean_zero_check':sum(vs)})
        error_comp=rowerr(3*ev+2*ep)
        common_s=joint.index(max(joint))
        robust_common_max=all(
            not (totals[SINGLES+i] or totals[PAIRS+i]) or all(
                s==common_s or c[common_s]-c[s]>2*rowerr(3*totals[SINGLES+i]+2*totals[PAIRS+i])
                for s in range(M)) for i,c in enumerate(comp))
        gap=indep-max(joint)
        saving=frac_per_million(gap,2*error_comp,norm)
        saving[0]=max(0,saving[0])
        if robust_common_max:
            saving=[0,0]
        D_components=[[3*(x-y) for x,y in zip(vals[M0],lengths)],
                      [-3*sum(vals[SINGLES+i][s] for i in range(5)) for s in range(M)],
                      [2*sum(vals[PAIRS+i][s] for i in range(5)) for s in range(M)]]
        Dphases=[sum(c[s] for c in D_components) for s in range(M)]
        assert Dphases[0]==d and sum(Dphases)==0
        Dind=sum(max(c) for c in D_components)
        # For centered phase arrays, max |D_s| <= sqrt((M-1)*mean(D_s^2)).
        variance_num=sum(x*x for x in Dphases)
        square_bound=ceil_div((M-1)*variance_num,M)
        centered_bound=isqrt(square_bound) + int(isqrt(square_bound)**2<square_bound)
        out[name]={
          'full_joint_Dpair_over_N_millionths':{'separate_upper':frac_per_million(Dind,derr,norm),
            'single_phase_upper':frac_per_million(max(Dphases),derr,norm),
            'single_phase_lower':frac_per_million(min(Dphases),derr,norm),
            'zero_mean_second_moment_upper_millionths':ceil_div((centered_bound+derr)*10**6,norm)},
          'Dpair_over_N_millionths':frac_per_million(d,derr,norm),
          'S012_over_N_millionths':[frac_per_million(x,rowerr(c),Wden*N) for x,c in [(vals[M0][0],totals[M0]),(single_m,ev),(pair_m,ep)]],
          'bands_then_near_far_overlays':phase_mass,
          'j_gt_period_phase_rms_over_N_millionths_middle_bands_then_near_far':
             [isqrt(sum(x*x for x in dot_by_phase(h,ws))*10**12//(M*(Wden*N)**2)) for h in tail_hists[M]],
          'gluing_over_N_millionths':{'independent_upper':frac_per_million(indep,error_comp,norm),
                'single_phase_upper':frac_per_million(max(joint),error_comp,norm),
                'physical_phase_zero':frac_per_million(joint[0],error_comp,norm),
                'envelope_improvement':saving,
                'quantized_maximizing_shared_phases':[s for s,x in enumerate(joint) if x==max(joint)]},
          'per_band_max_abs_real_minus_quantized_log_mass_over_N':
             [encode_fraction(rowerr(totals[k]),Wden*N) for k in list(range(BANDS,BANDS+4))+[NEAR,FAR]]}
    return {'N':N,'beta':'9/8','smallest_excluded_schedule_prime':2 if 2**500>N else None,
        'nonempty_j':len(rows),'moments':[totals[M0],sum(totals[SINGLES:PAIRS]),sum(totals[PAIRS:BANDS])],
        'Qsq':totals[SQ],'prime_marks':totals[PRIME],'pair_band_counts':totals[BANDS:BANDS+4],
        'near_pair_count_N_over_2_to_2N_inclusive':totals[NEAR],'pair_count_above_2N':totals[FAR], 'per_j_data_sha256':hasher.hexdigest(),
        'max_log_interval_width_in_ticks':max_log_width,'banks':out}

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--N',type=int,action='append')
    p.add_argument('--write',action='store_true',help='Write the default five-case receipt')
    args=p.parse_args()
    if args.write and args.N:
        p.error('Custom N cannot replace the benchmark receipt')
    for n in [18,47,125,293]:
        assert divisor_rows(n)==quotient_oracle(n)
    rows=[]
    for n in args.N or POINTS:
        if n<2:
            p.error('N must be at least two')
        rows.append(evaluate(n,divisor_rows(n)))
        print(f'physical pair shell N={n} M2={rows[-1]["moments"][2]}',flush=True)
    doc={'log_tick_denominator':TICKS,'weights_denominator':UNITS,'beta':'9/8',
        'band_boundaries':['v^2 <= N','v^2 > N and v <= N','v>N and v^2 <= N^3','v^2 > N^3'],
        'band_overlays':['N <= 2*v and v <= 2*N', 'v > 2*N'], 'component_owner_classes_mod_12':[1,5,7,11,'other'],
        'small_independent_j_first_oracles':[18,47,125,293],'rows':rows}
    receipt=HERE/'pair_receipt.json'
    if args.write:
        receipt.write_text(json.dumps(doc,indent=2)+'\n')
    elif args.N:
        print(json.dumps(doc,indent=2))
    else:
        if json.loads(receipt.read_text())!=doc:
            raise ValueError('Pair receipt disagrees with full recomputation')
        print('Pairwise shell receipt matched',flush=True)

if __name__=='__main__':
    main()
