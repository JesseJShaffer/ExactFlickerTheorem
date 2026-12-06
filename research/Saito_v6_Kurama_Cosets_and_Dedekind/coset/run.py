"""Replay the full odd-carrier and complete-tile coset variance census."""
import argparse
from fractions import Fraction as F
import json
from math import gcd, isqrt
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BASE = 42 * 9_699_690
BANDS = 10


def parse(lines):
    objects = []
    for line in lines.splitlines():
        tag, *tokens = line.split()
        nums = list(map(int, tokens))
        if tag == 'E':
            e, z, y, bank = nums
            assert isqrt(e) == z and isqrt(e) <= bank
            current = dict(E=e, z=z, y=y, bank=bank, rungs=[])
            objects.append(current)
        elif tag == 'R':
            e, width, ps, start, k, slots = nums
            assert e == current['E'] and k >= 20
            rung = dict(A=width, head=ps, start=start, k=k, slots=slots, V={}, G={})
            current['rungs'].append(rung)
        elif tag in ('V','G'):
            assert nums[0] not in rung[tag]
            rung[tag][nums[0]] = nums[1:]
        elif tag in ('S','T','P'):
            rung[tag] = nums
        else:
            assert tag in ('O','N','L','B')
            current[tag] = nums
    return objects


def strf(x):
    return f'{x.numerator}/{x.denominator}'


def fraction(a,b):
    return strf(F(a,b)) if b else None


def calculate(r):
    A, k, q, R = r['A'],r['k'],r['slots'],r['A']//2
    l,u,w,n,*classes = r['S']
    tail, nat, owner = classes[:4], classes[4:7], classes[7:]
    m, S, C = n-w, R*k, q*k
    w2,u2,wu,n2,wn,l2,wl = r['T']
    residue_w2, wt, wh, wt2, cross, ny_check, train_ny = r['P']
    assert w==wt+wh and n==ny_check and m==sum(nat) and nat[0]==sum(owner)
    train, test = k//2, k-k//2
    # Out-of-sample mean-square error versus the training global mean.
    baseline = wh - 2*F(wt,R*train)*wh + R*test*F(wt,R*train)**2
    fitted = wh - 2*F(cross,train) + F(test*wt2,train*train)
    assert baseline > 0 and fitted >= 0
    Wss = k*w2-w*w
    assert Wss>0 and w>0 and w<S
    def r2(obs, obs2, obs_w):
        return fraction((k*obs_w-obs*w)**2,Wss*(k*obs2-obs*obs))
    # Each V row contains sum_t m_t^2 and sum_t m_t * species(t)
    # restricted to tiles with n_t equal to the indicated denominator.
    moment = [sum((F(row[i],den) for den,row in r['V'].items()),F(0))
              for i in range(4+BANDS)]
    ss = moment[0]-F(m*m,n)
    assert ss>0
    covs = [(moment[i+1]-F(m*v,n))/ss for i,v in enumerate(nat+owner)]
    assert sum(covs[:3])==1 and sum(covs[3:])==covs[0]
    phase_ss = sum((F(row[0],den) for den,row in r['G'].items()),F(0))-F(w*w,n)
    return dict(
        width=A, last_small_prime=r['head'], first_tile=r['start'], full_tiles=k,
        full_carrier=False, prefix_cap_used=False, complete_aligned_tiles_all=True,
        odd_slots=S, bilateral_admissible_slots=C,
        lower_primes=l, admitted_lower_primes=u, witnesses=w, N_y=n, A_miss_y=m,
        frozen_owners_share_of_lower_arm_misses=fraction(l-u,l-w),
        surviving_lower_prime_miss_fraction=fraction(u-w,u),
        A_miss_y_over_N_y=fraction(m,n),
        broad_tail_counts=dict(zip(('one_unpowered','one_powered','multi_unpowered','multi_powered'),tail)),
        native_counts=dict(zip(('S_unbal','one_powered','multihit'),nat)),
        native_S_by_LPF_dyadic_band=owner,
        variance=dict(
            PA_address_R2_bilateral_mask=fraction(w*(S-C),C*(S-w)),
            PA_address_R2_fitted_full_residue=fraction(R*residue_w2-w*w,w*(S-w)),
            PA_address_heldout_R2_first_half_residue_fit=strf(1-fitted/baseline),
            PA_tile_count_population_variance=fraction(Wss,k*k),
            PA_tile_count_R2_deterministic_small_mask='0/1',
            PA_tile_count_R2_measured_lower_prime_head=r2(u,u2,wu),
            PA_tile_count_R2_measured_lower_prime=r2(l,l2,wl),
            PA_tile_count_R2_measured_quartic_Ny=r2(n,n2,wn),
            miss_y_rate_R2_binary_mask_on_Ny='0/1',
            miss_y_address_R2_fitted_full_residue=strf(phase_ss/F(m*w,n)),
            weighted_tile_miss_rate_variance=strf(ss/n),
            miss_y_rate_covariance_share=[strf(t) for t in covs[:3]],
            miss_y_rate_covariance_share_by_S_LPF=[strf(t) for t in covs[3:]],
            exact_tile_sums=[w2,u2,wu], training_tiles=train, test_tiles=test))


def full(target):
    e,z,y = (target[k] for k in ('E','z','y'))
    omc = target['O']
    n,m,h,s,p,multi,balanced,repeated,triples = target['N']
    assert n==m+omc[-1] and m==s+p+multi and sum(target['L'])==sum(target['B'])==s
    return dict(E=e, E_mod_12=e%12, prime_bank_max=target['bank'],
                full_carrier=True, prefix_cap_used=False, lower_domain='odd floor(sqrt(E)) < a <= floor(E/2)',
                z=z,y=y, OMC=omc, N_y=n, A_miss_y=m, H_raw=h, S_unbal=s, single_powered=p,
                multihit=multi, S_bal=balanced, R_rep=repeated, T_tri=triples, S_unbal_LPF_dyadic=target['L'], S_unbal_GPF_dyadic=target['B'],
                rungs=[calculate(r) for r in target['rungs']])


def check_small(target):
    # Independent trial factorization and direct sum on six small target frames.
    E,y,z=target['E'],target['y'],target['z']
    assert y**4>=E
    def factors(n):
        a=[]
        for p in ([2]+list(range(3,isqrt(n)+1,2))):
            if p*p>n:break
            while n%p==0:a.append(p);n//=p
        if n>1:a.append(n)
        return a
    ny=miss=unbal=raw=powered=multi=0
    omc=[0]*6
    r=target['rungs'][0]
    lo=r['start']*r['A']; hi=lo+r['k']*r['A']
    phase_w=[0]*(r['A']//2); phase_n=[0]*len(phase_w)
    tw=[0]*r['k'];tn=tw.copy()
    for a in range((z+1)|1,E//2+1,2):
        u=E-a
        a_low=len(factors(a))==1
        f=factors(u); up=len(f)==1
        for i,inc in enumerate((1,a_low,up,a_low and not up,not a_low and not up,a_low and up)):
            omc[i]+=inc
        if not a_low or f[0]<=y:continue
        ny+=1
        if lo<=a<hi:
            row,addr=divmod(a-lo,r['A'])
            phase_n[addr//2]+=1;tn[row]+=1
            if up:phase_w[addr//2]+=1;tw[row]+=1
        hit={p for p in f if p<=z}
        raw+=len(hit)
        if not up:
            miss+=1
            if len(hit)>1:multi+=1
            elif len(f)==2 and f[0]<f[1] and f[1]>z:unbal+=1
            else:powered+=1
    assert target['O']==omc and target['N'][:6]==[ny,miss,raw,unbal,powered,multi]
    assert r['P'][0]==sum(v*v for v in phase_w)
    v=calculate(r)['variance']; w=sum(tw); n=sum(tn)
    direct=sum((F((w_i*n-w*n_i)**2,n_i*n**3) for w_i,n_i in zip(tw,tn) if n_i),F(0))
    assert F(v['weighted_tile_miss_rate_variance'])==direct


def pool_frames(targets):
    """Test deterministic slot-supply contrasts between frames versus within frames."""
    def totals(frames):
        return [sum(o['k'] for o in frames),
                sum(o['slots']*o['k'] for o in frames),sum(o['S'][2] for o in frames),
                sum(o['slots']**2*o['k'] for o in frames),sum(o['slots']*o['S'][2] for o in frames),
                sum(o['T'][0] for o in frames)]
    def stats(frames):
        n,x,y,xx,xy,yy=totals(frames)
        ss=yy-F(y*y,n)
        beta=F(n*xy-x*y,n*xx-x*x)
        explained=beta*(xy-F(x*y,n))
        err=F(0); null=F(0)
        for i,test in enumerate(frames):
            nt,xt,yt,xxt,xyt,_=totals(frames[:i]+frames[i+1:])
            slope=F(nt*xyt-xt*yt,nt*xxt-xt*xt)
            anchor_mean=F(yt,nt)
            pred=anchor_mean+slope*(test['slots']-F(xt,nt))
            err+=test['T'][0]-2*pred*test['S'][2]+test['k']*pred**2
            null+=test['T'][0]-2*anchor_mean*test['S'][2]+test['k']*anchor_mean**2
        maxexpl=sum(F(o['S'][2]**2,o['k']) for o in frames)-F(y*y,n)
        return dict(count=sum(o['k'] for o in frames), pooled_R2_head_supply=strf(explained/ss),
                    pooled_R2_using_empirical_E_mean=strf(maxexpl/ss),
                    leave_one_E_out_R2_vs_training_mean=strf(1-err/null))
    ans=[]
    for j in range(len(targets[0]['rungs'])):
        r=[o['rungs'][j] for o in targets]
        ans.append(dict(A=r[0]['A'],all_six=stats(r),drop_primorial_frame=stats(r[1:])))
    return ans


def run():
    cc=shutil.which('g++') or shutil.which('clang++')
    if cc is None: raise RuntimeError('A C++17 compiler with unsigned 128-bit support is required')
    with TemporaryDirectory() as d:
        exe=Path(d)/'tiles'
        subprocess.run([cc,'-std=c++17','-O3',str(HERE/'tiles.cpp'),'-o',exe],check=True)
        def calc(e):return parse(subprocess.check_output([exe,str(e)],text=True))
        for target in calc(34002):check_small(target)
        history = {
            400000: ([99684,17869,15823,15399,68462,2470],5005,2976,2244,113,26,151),
            1000000: ([249500,41370,36895,35988,176617,5382],10879,6490,4861,217,62,357),
            2000000: ([499293,78275,70342,68579,360372,9696],20145,12535,9157,363,103,810)}
        for e,expected in history.items():
            ref=calc(e)[0]; n=ref['N']
            assert (ref['O'],n[0],n[2],n[3],n[6],n[7],n[8])==expected
        main=calc(BASE)
    assert len(main)==6 and [t['E']%12 for t in main]==[0,2,4,6,8,10]
    return dict(base=BASE, frame_step=2, independent_trial_division_reference=list(range(34002,34013,2)),
                R36_published_rows_crosschecked=sorted(history),
                statements='All fractions exact; fitted predictions use measured outcomes and conditional regressions use observed lower primes.',
                pooled_tile_diagnostics=pool_frames(main), targets=[full(t) for t in main])


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    result=run()
    path=HERE/'receipt.json'
    if args.write:path.write_text(json.dumps(result,indent=1)+'\n')
    else:assert result==json.loads(path.read_text())
    print('Reproduced six mod-12 frames, four exact coset heads, LPF/GPF tail bands, and all variance receipts.')


if __name__=='__main__':main()
