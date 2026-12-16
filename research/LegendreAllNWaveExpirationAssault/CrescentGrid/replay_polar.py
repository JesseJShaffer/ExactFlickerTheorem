"""Short power marks on physical shells. Compare two quadratic projections and odd tiers."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from hashlib import sha256
from math import prod
import json
import os
from pathlib import Path
import subprocess
import tempfile
from replay_powers import frozen, pulse, towers, subsets, LARGE

HERE=Path(__file__).resolve().parent
FIELDS=("N primes single tips extra_erased mirror_wrong mirror_presence_wrong "
        "rank3 rank7plus cube_pair_wrong seventh_rows lower upper loss_rows "
        "five_credit mirror_square mirror_sum mirror_negative rank6 flat_wrong deleted doubled doubled_floor").split()


def rank(rows,cols):
    """Exact column rank over Q, including the constant and all degree-two terms."""
    keys=list(combinations_with_replacement(cols,2))
    mat=[[Q(r[a]*r[b]) for a,b in keys]+[Q(r['H']==1)] for r in rows]
    k=0
    for j in range(len(keys)):
        h=next((i for i in range(k,len(mat)) if mat[i][j]),None)
        if h is None:
            continue
        mat[k],mat[h]=mat[h],mat[k]
        mat[k]=[t/mat[k][j] for t in mat[k]]
        for i in range(k+1,len(mat)):
            f=mat[i][j]
            if f: mat[i]=[t-f*u for t,u in zip(mat[i],mat[k])]
        k+=1
    return [k,k+int(any(r[-1] for r in mat[k:]))]


def roots(U):
    r=1
    R=[]
    for j in range(1,U.bit_length()):
        lo,hi=1,U+1
        for _ in range(U.bit_length()+1):
            if hi==lo+1: break
            m=(hi+lo)//2
            if m**(2*j+1)<=U: lo=m
            else: hi=m
        r=lo
        assert r**(2*j+1)<=U<(r+1)**(2*j+1)
        if r==1: break
        R.append(r)
    return R


def address(n,ops,examples):
    """Independent traversal by x, then full prime powers, then subsets."""
    L=n*n
    R=roots(L+2*n)
    tips={r**(2*j+1) for j,r in enumerate(R,1)}
    z=R[0]; f=R[1]; b=R[2] if len(R)>2 else 1
    bank=frozen(n)
    t=Counter(N=n)
    for x in range(L+1,L+2*n+1):
        blocks=towers(x,bank)
        v=[a for p,a in blocks]
        w=len(v);h=sum(a<=z for a in v);g=sum(z<a<=n for a in v)
        single=int(w==1);prime=int(blocks==[(x,x)])
        E=S=H=0
        reads=[1]*(len(R)+1)
        def tile(a):
            return sum(a<=r for r in R)
        for part in subsets(v):
            d=prod(part)
            if d>n: continue
            assert pulse(d,x)
            H+=1;E+=(-1)**len(part);S+=(-1)**sum(a<=z for a in part)
            colors={tile(a) for a in part}
            if len(colors)==1: reads[colors.pop()]+=(-1)**len(part)
        assert prod(reads)==single and (x not in tips)*prod(reads)==prime
        if w>=3:
            assert min(v)**w<=x and max(v)**w>L+2*n
            ops["block_extrema"]+=1
        if w>1 and w%2: assert tile(min(v))!=tile(max(v))
        ops["tier_shell_local"]+=1
        if x%2:
            lane=1 if x%4==1 else -1
            weight=Q(lane,x*x)
            assert weight*prime==weight*prod(reads)*(x not in tips)
            ops["catalanWeightQ_"+str(x%4)]+=1
        if (n,x) in {(568,323323),(1326,1758599),(207,43015),(11,125),(18,343)}:
            a=max(d for d in (prod(s) for s in subsets(v)) if d<=n)
            examples.append(dict(n=n,x=x,wave_slot_30=divmod(x,30),offset=x-L,d=a,u=x//a,
                exponent_blocks=blocks,odd_roots=R,tiers=reads,H=H,S=S,E=E,h=h,g=g,tip=x in tips))
        assert (1-g)*(S+E)%2==0
        upper=(1-g)*(S+E)//2
        t.update(primes=prime,single=single,tips=int(x in tips),extra_erased=int(x in tips and w>1),
            mirror_wrong=int(E!=single),mirror_presence_wrong=int(bool(E)!=bool(single)),
            rank3=int(E!=0 and w==3),rank7plus=int(E!=0 and w>=7),cube_pair_wrong=int(upper!=single))
        if not prime:t['deleted']+=int(x not in tips)*prod(reads)
        if w%2==0:t['doubled']+=2*int(x not in tips)*prod(reads)
        if blocks[0][0]<=b or x==f**5 or x==z**3: continue
        floor=(2+2*h-H)*S
        if w%2==0:t['doubled_floor']+=2*floor
        assert (14+H-6*(h+g))*E==15*prime
        t.update(seventh_rows=1,lower=floor,upper=upper,loss_rows=int(floor<0),five_credit=S*(h==5),
            mirror_square=E*E,mirror_sum=E,mirror_negative=int(E<0),rank6=int(w==6),
            flat_wrong=int((14+H-6*(h+g))*S!=15*prime))
    return {k:t[k] for k in FIELDS}


def run():
    with tempfile.TemporaryDirectory(dir=HERE/'.work') as scratch:
        exe=Path(scratch)/"mirror"
        flag="-O2" if os.environ.get("PYTHONHASHSEED")=="17" else "-O3"
        subprocess.run(["g++","-std=c++17",flag,"-Wall","-Wextra","-Werror",
                        "polar_sweep.cpp","-o",exe],cwd=HERE,check=True,timeout=60)
        return subprocess.check_output([exe],timeout=180)


def main(data):
    rows=[];profiles=[];ops=Counter();examples=[]
    for line in data.splitlines():
        c,*vals=line.split()
        if c==b'R':
            profiles.append(dict(zip('HhgSEm',map(int,vals)),**{'1':1}))
            continue
        assert len(vals)==len(FIELDS) and c==b'S'
        t=dict(zip(FIELDS,map(int,vals)))
        rows.append(t)
        n=t['N'];p=t['primes']
        assert t['lower']+4*t['upper']==5*p
        assert t['upper']==p+t['five_credit'] and t['lower']<=p
        assert t['primes']+t['tips']==t['single']+t['extra_erased']
        assert t['deleted']==t['doubled']==t['doubled_floor']==0
        assert t['mirror_wrong']==t['mirror_presence_wrong']
        if n<=215 or n in (568,1326,2310):
            r=address(n,ops,examples)
            assert r==t,(r,t)
    assert [r["N"] for r in rows]==list(range(30,3501))+LARGE
    for n in (11,18): address(n,ops,examples)
    for v in profiles:
        target=int(v['H']==1)
        assert v['E']*(14+v['H']-6*(v['h']+v['g']))==15*target
        assert (2+2*v['h']-v['H'])*v['S']+2*(1-v['g'])*(v['E']+v['S'])==5*target
    ranks={s:rank(profiles,s) for s in ('1HS','1HShg','1HEhg','1HShgE')}
    assert ranks['1HShg'][0]<ranks['1HShg'][1]
    assert ranks['1HEhg'][0]==ranks['1HEhg'][1]
    worst=min(rows,key=lambda t: Q(t['lower'],t['primes']))
    ops.update(tier_digit_read=sum(2*t['N'] for t in rows),
       mirror_quadratic_exact=sum(v['m'] for v in profiles),polar_mirror_count=len(rows))
    return dict(all_checks_ok=True,native_operator_receipts=ops,sweep_sha256=sha256(data).hexdigest(),
       sources={s:sha256((HERE/s).read_bytes()).hexdigest() for s in ("polar_sweep.cpp","pulse_bank.hpp")},
       sums={k:sum(t[k] for t in rows) for k in FIELDS[1:]},
       rank_columns_then_augmented=ranks,distinct_patterns=profiles,
       counts=dict(shells=len(rows),polar_positive=sum(t['lower']>0 for t in rows),
          mirror_signed_positive=sum(t['mirror_sum']>0 for t in rows),
          prime_deleted_polar_positive=sum(t['lower']>t['primes'] for t in rows),
          prime_deleted_tier_positive=sum(t['deleted']>0 for t in rows),
          even_doubled_tier_positive=sum(t['doubled']>0 for t in rows),
          even_doubled_floor_positive=sum(t['doubled_floor']>0 for t in rows),
          controls="Every composite has zero trimmed product, verified per address. Exact controls delete primes or double even supports only."),
       note="B-18 and B-19 ranks refer to observed profiles only. The separate row equalities are universal under their Lean hypotheses.",
       worst=worst,samples=[t for t in rows if t['N'] in LARGE+[30,36,207,210,568,1326,2310]], examples=examples)


if __name__=="__main__":
    assert __debug__
    print(json.dumps(main(run()),sort_keys=True,separators=(',',':')))
