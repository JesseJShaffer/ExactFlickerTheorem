"""Compose oriented factors, then independently invert at physical cells."""
from collections import Counter
from fractions import Fraction as Q
from math import isqrt
from functools import lru_cache
from pathlib import Path
from hashlib import sha256
import json
import sys

HERE=Path(__file__).resolve().parent
sys.dont_write_bytecode=True
sys.path.insert(0,str(HERE.parent/"GammaCrossing"))
import replay_gamma as cells
from replay_powers import pulse,towers,frozen
cells.replay_fold.HERE=HERE


def norm(k,a,b):
    return a*a+k*b*b


@lru_cache(maxsize=150000)
def vectors(k,v):
    """Represent both factors in the parent chart, with the correct sign."""
    res=[]
    value=-v if k==-3 and v%12==11 else v
    for b in range(1,isqrt(v)+1):
        w=value-k*b*b
        if w<=0:continue
        a=isqrt(w)
        if a*a!=w:continue
        if k==1 and a>=b:continue
        if k==-3 and not (a<b if value<0 else 3*b<a):continue
        if Q(2*a*b,v).denominator==v:res.append((a,b))
    return tuple(res)


def product(k,a,b,c,d):
    return a*c-k*b*d,b*c+a*d


def reduce(k,A,B,ops):
    A,B=abs(A),abs(B)
    if k==1 and A>B:A,B=B,A
    if k==-3 and A>=B:
        A,B=abs(2*A-3*B),abs(2*B-A)
        ops['unit_transport']+=1
        assert A<B
    return A,B


def test(n,ops,examples):
    bank=frozen(n)
    s=isqrt(n)
    L=n*n
    grid=cells.direct(n)
    marks=Counter()
    for x in range(L+1,L+2*n+1):
        if pulse(2,x) or pulse(3,x):continue
        sources=towers(x,bank)
        if sources[0][0]<=s:continue
        k={1:1,5:1,7:3,11:-3}[x%12]
        terms=[(A,B) for A,B in grid[x] if Q(2*A*B,x).denominator==x]
        for p,V in sources:
            if p>n:continue
            u=x//p
            assert pulse(p,x) and L//p<u<=(L+2*n)//p and p>s
            assert not any(pulse(t,u) for t in bank if t<=s)
            left,right=vectors(k,p),vectors(k,u)
            assert len(left)<=1
            outputs=[]
            for a,b in left:
                for c,d in right:
                    for h in (-1,1):
                        A,B=product(k,a,b,c,h*d)
                        assert (A,B)==product(k,c,h*d,a,b)
                        assert norm(k,A,B)==(-x if k==-3 else x)
                        C,D=reduce(k,A,B,ops)
                        assert (C,D) in grid[x]
                        ops['exchange_both_orders']+=1
                        if Q(2*C*D,x).denominator!=x:
                            assert pulse(p,u)
                            ops['shared_prime_rejected']+=1
                            continue
                        outputs.append((C,D))
            assert sorted(terms)==sorted(outputs)
            assert len(terms)==len(right)*(2-int(pulse(p,u)))
            for C,D in terms:
                choices=[]
                for a,b in left:
                    for h in (-1,1):
                        v,w=product(k,C,D,a,-h*b)
                        if v%p or w%p:continue
                        m=norm(k,a,b)
                        c,d=v//m,w//m
                        assert product(k,a,h*b,c,d)==(C,D)
                        assert abs(norm(k,c,d))==u and Q(2*c*d,u).denominator==u
                        choices.append((a,h*b,c,d))
                assert len(choices)==1
                a,b,c,d=choices[0]
                ops['physical_inverse']+=1
                marks[k]+=1
                key=(str(k)+'_'+str(p%12)+('_repeat' if V!=p else ''))
                if key not in examples and n>=50:
                    examples[key]=dict(N=n,s=s,x=x,p=p,u=u,k=k,offset=x-L,
                       wave=x//30,slot=x%30,parent=[C,D],alpha=[a,b],beta=[c,d],
                       signed_norms=[norm(k,a,b),norm(k,c,d)])
            ops['screened_marks']+=1
            if vectors({1:1,5:1,7:3,11:-3}[p%12],p) and vectors({1:1,5:1,7:3,11:-3}[u%12],u) and not terms:
                ops['wrong_parent_extra']+=1
    return [marks[1],marks[3],marks[-3]]


def run():
    examples={}
    ops=Counter()
    samples={n:test(n,ops,examples) for n in [*range(30,201),210,511,1024,2310]}
    assert ops["wrong_parent_extra"] and ops["shared_prime_rejected"] and ops["unit_transport"]
    return dict(all_checks_ok=True,native_operator_receipts=ops,examples=examples,contacts=samples,
        ablation="ON use the physical parent chart. OFF change forms with the two factors.",
        horizon="The recursive frozen bank through N resolves the shell. The smaller screen through isqrt(N) is used on both factors.",
        sources={s:sha256((HERE/s).read_bytes()).hexdigest() for s in
            ["../CrescentGrid/replay_powers.py","../GammaCrossing/replay_gamma.py",
             "../KorialShearInventory/ShortPairRotor/check_square_grid.py"]})


if __name__=="__main__":
    assert __debug__
    print(json.dumps(run(),sort_keys=True,separators=(",",":")))
