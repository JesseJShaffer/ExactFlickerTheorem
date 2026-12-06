"""Exact physical divisor-product sets beyond the prime-only quotient shortcut."""
from collections import Counter
from copy import deepcopy
from hashlib import sha256
from math import isqrt,prod
from pathlib import Path
import argparse
import json

HERE=Path(__file__).resolve().parent
PROOF='asymptotic_zero_pnt_proof'
CENSUS='complete_census'
NATIVE=(-2,-1,1,2,1,-1)

def address(x,p,metrics,A=6,K=None):
    if K is None:K=p
    q,r=divmod(x,p);wave,slot=divmod(x,A);T,s=divmod(wave,K)
    assert p*q+r==x and wave*A+slot==x and T*A*K+s*A+slot==x
    metrics['wave_shear_addresses']+=1

def source_bank(maximum,metrics):
    root=isqrt(maximum);limit=max(32,root+64)
    while True:
        mark=bytearray(limit+1)
        for p in range(2,isqrt(limit)+1):
            if not mark[p]:
                for x in range(p*p,limit+1,p):address(x,p,metrics);mark[x]=1
        primes=[p for p in range(2,limit+1) if not mark[p]]
        if primes[-1]>=root:break
        limit*=2
    end=next(i for i,p in enumerate(primes) if p>=root)
    primes=primes[:end+1]
    assert primes[-1]>=isqrt(maximum)
    return primes

def prime_check(x,primes):
    assert isqrt(x)<=primes[-1]
    return x>=2 and all(x%p for p in primes if p*p<=x)

def divisor_products(powers,limit):
    """Yield the bounded product of prime-power choice sets without an ambient grid."""
    def visit(i,t,depth):
        if i==len(powers):
            yield t,depth
            return
        p,e=powers[i];power=1
        for k in range(e+1):
            if t*power>limit:break
            yield from visit(i+1,t*power,depth+k)
            power*=p
    if limit>=1:yield from visit(0,1,0)

def digest(triples):
    h=sha256()
    for m,j,v in sorted(triples):h.update(f'{m},{j},{v}\n'.encode())
    return h.hexdigest()

def direct_intervals(n,W,z,head,metrics):
    L=n*n;U=L+2*n;jmax=U//(z+1);triples=set();candidates=0
    for j in range(W+1,jmax+1):
        lo=max(z,L//j)+1;hi=U//j
        for v in range(lo,hi+1):
            candidates+=1
            if any(v%p==0 for p in head):continue
            m=j*v;address(m,j,metrics);address(m,v,metrics)
            assert L<m<=U and j>W and v>z
            triples.add((m,j,v))
    return triples,candidates

def factorized_set(n,W,z,head,primes,metrics):
    L=n*n;U=L+2*n;length=2*n;remaining=list(range(L+1,U+1))
    smooth=[1]*length;powers=[[] for _ in range(length)];head=set(head)
    for p in primes:
        if p*p>U:break
        first=max(p*p,(L//p+1)*p)
        for m in range(first,U+1,p):
            address(m,p,metrics);index=m-L-1;e=0;power=1
            while remaining[index]%p==0:
                remaining[index]//=p;e+=1;power*=p
            assert e>0
            if p in head:smooth[index]*=power
            else:powers[index].append((p,e))
    for i,r in enumerate(remaining):
        if r>1:
            if r in head:smooth[i]*=r
            else:powers[i].append((r,1))
    full=set();truncated=set();classes=[0,0,0]
    cells=[[[0]*3 for _ in range(3)] for _ in range(3)]
    native=[0,0,0];omega=Counter();visited=0;max_divisors=0
    smooth_mass=0;rough_mass=0
    for i,pp in enumerate(powers):
        m=L+i+1;s=smooth[i];r=prod(p**e for p,e in pp)
        assert s*r==m
        assert all(p not in head for p,e in pp)
        address(m,W,metrics,K=W//6)
        smooth_mass+=s;rough_mass+=r
        max_divisors=max(max_divisors,prod(e+1 for p,e in pp))
        for t,depth in divisor_products(pp,r//(z+1)):
            visited+=1;j=s*t;v=r//t
            assert r%t==0 and j*v==m
            if j<=W or v<=z:continue
            address(m,j,metrics);address(m,v,metrics)
            triple=(m,j,v);assert triple not in full;full.add(triple)
            kind=0 if t==1 else 1 if depth==1 else 2
            if kind<2:truncated.add(triple)
            classes[kind]+=1;omega[depth]+=1;native[kind]+=NATIVE[j%6]
            half=0 if m<L+n else 1 if m==L+n else 2
            chiral=0 if v%2==0 else 1 if v%4==1 else 2
            cells[half][chiral][kind]+=1
    return full,truncated,dict(quotient_class_counts=classes,
        quotient_classes=['t=1','t prime','t composite'],pronic_chiral_quotient_counts=cells,
        chiral_coordinate='rough divisor v: even, 1 mod 4, 3 mod 4',
        native_signed_by_quotient_class=native,
        quotient_factor_depth_counts={str(k):v for k,v in sorted(omega.items())},
        bounded_divisor_choices_visited=visited,maximum_unfiltered_divisor_set_cardinality=max_divisors,
        smooth_factor_sum=smooth_mass,rough_factor_sum=rough_mass)

def case(name,n,witness=None):
    W=30;L=n*n;U=L+2*n;z=isqrt(isqrt(isqrt(n**9)))
    assert z**8<=n**9<(z+1)**8 and z>W
    assert n*n>W**3
    metrics=Counter();primes=source_bank(U,metrics);head=[p for p in primes if p<=W]
    assert head==[2,3,5,7,11,13,17,19,23,29]
    direct,candidates=direct_intervals(n,W,z,head,metrics)
    full,truncated,detail=factorized_set(n,W,z,head,primes,metrics)
    assert direct==full and truncated<=full
    direct_partition=[[0]*3 for _ in range(3)];direct_signed=0
    for m,j,v in direct:
        half=0 if m<L+n else 1 if m==L+n else 2
        chiral=0 if v%2==0 else 1 if v%4==1 else 2
        direct_partition[half][chiral]+=1;direct_signed+=NATIVE[j%6]
    assert direct_partition==[[sum(kinds) for kinds in half] for half in detail['pronic_chiral_quotient_counts']]
    assert direct_signed==sum(detail['native_signed_by_quotient_class'])
    missing=full-truncated;jmax=U//(z+1)
    assert len(missing)==detail['quotient_class_counts'][2]
    if jmax<31*31:assert not missing
    else:assert missing
    witness_row=None
    if witness:
        t,v,depth=witness;m=t*v
        assert L<m<=U and v>z and prime_check(v,primes)
        assert all(m%p for p in head)
        assert (m,t,v) in missing and t>W
        witness_row=dict(m=m,j=t,v=v,s_H=1,t=t,quotient_factor_depth=depth,
            v_prime_verified=True,position_above_square=m-L,
            pronic_half=0 if m<L+n else 1 if m==L+n else 2,
            chiral_v=1 if v%4==1 else 2)
    return dict(evidence_class=CENSUS,name=name,n=n,W=W,z=z,
        head_primes=head,physical_lower_exclusive=L,physical_upper_inclusive=U,
        physical_address_count=2*n,pronic_seam=L+n,measurement_axis='physical_m',
        max_target=U,prime_bank_max=primes[-1],prime_bank_size=len(primes),
        horizon_squared=n*n,moving_threshold_cube=W**3,
        global_quotient_bound=jmax,prime_only_sufficient_horizon=jmax<31*31,
        direct_candidate_pairs=candidates,eligible_triples=len(full),
        direct_sha256=digest(direct),factorized_sha256=digest(full),
        truncated_1_or_prime_triples=len(truncated),truncated_sha256=digest(truncated),
        missing_composite_t_triples=len(missing),missing_sha256=digest(missing),
        missing_first_examples=[list(row) for row in sorted(missing)[:12]],
        witness=witness_row,coordinate_checks=metrics['wave_shear_addresses'],
        direct_pronic_chiral_counts=direct_partition,direct_native_signed_total=direct_signed,**detail)

def large_product_set():
    metrics=Counter();bank=source_bank(512,metrics)
    primes=[]
    for p in range(31,513):
        if prime_check(p,bank):primes.append(p)
        if len(primes)==64:break
    assert len(primes)==64 and len(set(primes))==64
    R=prod(primes);full=(1<<64)-1
    def represent(mask):
        assert 0<mask<full
        t=prod(p for i,p in enumerate(primes) if (mask>>i)&1)
        v=prod(p for i,p in enumerate(primes) if not ((mask>>i)&1))
        assert t*v==R and t>30 and v>1
        address(R,t,metrics);address(R,v,metrics)
        return t,v
    def member(t,v):
        if t<=30 or v<=1 or t*v!=R:return False
        rem=t;mask=0
        for i,p in enumerate(primes):
            if rem%p==0:rem//=p;mask|=1<<i
        return rem==1 and 0<mask<full
    samples=set()
    for i in range(64):
        mask=1<<i;complement=full^mask
        a,b=represent(mask);c,d=represent(complement)
        assert (a,b)==(d,c) and member(a,b) and member(c,d)
        assert mask&complement==0 and mask|complement==full
        samples.add((a,b));samples.add((c,d))
    assert len(samples)==128 and not member(1,R) and not member(R,1)
    assert not member(primes[0]*primes[0],R)
    return dict(evidence_class=PROOF,proof_kind='exact finite product-set cardinality',
        W=30,z=1,physical_carrier='singleton {R}, with complete supplied factorization',
        factors=primes,R=R,prime_queries_max=max(primes),declared_prime_query_envelope=512,
        prime_bank_max=bank[-1],factor_count=64,
        unfiltered_mask_cardinality=1<<64,eligible_cardinality=(1<<64)-2,
        excluded_masks=[0,full],represented_sample_pairs=128,
        sample_sha256=sha256(''.join(f'{t},{v}\n' for t,v in sorted(samples)).encode()).hexdigest(),
        coordinate_checks=metrics['wave_shear_addresses'],
        full_divisor_set_enumerated=False,integer_prime_factors_verified=True,
        membership_method='divide by each supplied distinct prime at most once, then require remainder one',
        scope='representation and exact cardinality only; z=1 singleton example, not a Tail-9 or asymptotic density result')

def build():
    pairs=((31*37,30011,2),(31**3,600011,3))
    rows=[case('inside_prime_only_horizon',997)]
    for name,(t,v,depth) in zip(('semiprime_quotient_beyond_horizon','prime_cube_quotient_beyond_horizon'),pairs):
        rows.append(case(name,isqrt(t*v),(t,v,depth)))
    return dict(evidence_class=PROOF,identity='x=s_H(x)*r_H(x); (j,v)=(s_H*t,r_H/t) for eligible divisors t of r_H',
        head_scope='any finite set H of prime sources; complete prime-power part in H is removed',
        exact_per_address_bounds='floor(W/s_H)+1 <= t <= floor(r_H/(z+1))',
        source_horizon_role='physical test factoring covers isqrt(U); large product queries primality only for its supplied small factors',
        old_prime_only_condition='H contains all primes <=W and global quotient bound <(W+1)^2',
        old_condition_is_necessary_for_general_bijection=False,
        symbolic_factors_are_actual_verified_primes=True,cases=rows,large_product_set=large_product_set())

def check_receipt(data):
    def types(x):
        if isinstance(x,dict):
            if 'evidence_class' in x:assert x['evidence_class'] in (CENSUS,PROOF)
            for y in x.values():types(y)
        elif isinstance(x,list):
            for y in x:types(y)
        else:assert type(x) in (str,int,bool,type(None))
    types(data);assert data['evidence_class']==PROOF and len(data['cases'])==3
    assert not data['old_condition_is_necessary_for_general_bijection']
    for row,n,depth in zip(data['cases'],(997,5867,133697),(1,2,3)):
        assert row['n']==n and row['W']==30
        L=n*n;U=L+2*n;z=row['z']
        assert row['physical_lower_exclusive']==L and row['physical_upper_inclusive']==U
        assert z**8<=n**9<(z+1)**8 and row['global_quotient_bound']==U//(z+1)
        assert row['max_target']==U and isqrt(U)<=row['prime_bank_max']
        assert row['horizon_squared']==L>row['moving_threshold_cube']==30**3
        assert row['measurement_axis']=='physical_m' and row['physical_address_count']==2*n
        assert row['pronic_seam']==L+n
        assert row['direct_sha256']==row['factorized_sha256'] and len(row['direct_sha256'])==64
        cls=row['quotient_class_counts'];assert len(cls)==3 and min(cls)>=0
        assert sum(cls)==row['eligible_triples']>0
        assert row['truncated_1_or_prime_triples']==cls[0]+cls[1]
        assert row['missing_composite_t_triples']==cls[2]
        cells=row['pronic_chiral_quotient_counts']
        assert len(cells)==3 and all(len(ch)==3 for ch in cells)
        assert [sum(cells[h][ch][k] for h in range(3) for ch in range(3)) for k in range(3)]==cls
        assert row['direct_pronic_chiral_counts']==[[sum(kinds) for kinds in half] for half in cells]
        assert row['direct_native_signed_total']==sum(row['native_signed_by_quotient_class'])
        assert cls[0]==row['quotient_factor_depth_counts'].get('0',0)
        assert cls[1]==row['quotient_factor_depth_counts'].get('1',0)
        assert sum(row['quotient_factor_depth_counts'].values())==sum(cls)
        assert row['coordinate_checks']>row['eligible_triples']
        if depth==1:assert row['prime_only_sufficient_horizon'] and cls[2]==0 and row['witness'] is None
        else:
            assert not row['prime_only_sufficient_horizon'] and cls[2]>0
            w=row['witness'];assert w['m']==w['j']*w['v'] and L<w['m']<=U
            assert w['v']>z and w['s_H']==1 and w['quotient_factor_depth']==depth
            assert row['quotient_factor_depth_counts'][str(depth)]>0
            assert w['j']==(31*37 if depth==2 else 31**3)
            assert w['v']==(30011 if depth==2 else 600011)
    assert data['large_product_set']==large_product_set()
    return True

validate=check_receipt

def negative_controls(data):
    edits=(lambda d:d['cases'][1].__setitem__('prime_bank_max',13),
           lambda d:d['cases'][1].__setitem__('factorized_sha256','0'*64),
           lambda d:d['cases'][1].__setitem__('missing_composite_t_triples',0),
           lambda d:d['cases'][2]['witness'].__setitem__('j',31),
           lambda d:d['large_product_set'].__setitem__('eligible_cardinality',1<<64))
    for edit in edits:
        altered=deepcopy(data);edit(altered)
        try:check_receipt(altered)
        except (AssertionError,ValueError,KeyError):pass
        else:raise AssertionError('An invalid construction was accepted')
    return len(edits)

def main():
    parser=argparse.ArgumentParser();mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--write',action='store_true');mode.add_argument('--check',action='store_true');args=parser.parse_args()
    path=HERE/'addendum_receipt.json'
    data=build() if args.write else json.loads(path.read_text())
    check_receipt(data);count=negative_controls(data)
    if args.write:path.write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
    print('PASS exact set construction, three new physical carriers, compressed 64-prime cardinality,',count,'negative controls.')

if __name__=='__main__':main()
