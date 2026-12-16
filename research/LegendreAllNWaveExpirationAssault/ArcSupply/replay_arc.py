"""Two-step arc placement and signed collision readings, all in physical coordinates."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
import sys
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"GammaCrossing"))
import replay_gamma as sector
from replay_powers import pulse,frozen,towers,LARGE
sector.replay_fold.HERE = HERE

CUTS = ("bare", "two_fifths", "sqrt", "cube")
KEYS = ("P C1 twiceC2 leak raw_corrected full ordered_full odd_tips full_corrected "
        "cubic delete_primary even_primary delete_raw even_raw r2 r4 r8plus raw3 "
        "mixed delete_mixed even_mixed mixed_bill extra").split()


def plog(x):
    w=1
    for i,p in enumerate(frozen(100)):
        if p*w>x: return i
        w*=p
    raise ValueError(x)


def corner(n,k,ops):
    H=n//(8*k*k)
    if not H:return None
    cap=plog(n)
    bank=frozen(isqrt(n))
    visible=Counter()
    rem=columns=0
    for b in range(n,n-H,-1):
        owners=[p for p,_ in towers(b,bank) if p!=2]
        root=isqrt(n*n-b*b)
        columns+=len(owners)
        rem+=sum(k//p for p in owners)
        for i in range(k):
            a=root+(root+b)%2+1+2*i
            x=a*a+b*b
            assert 0<a<b and (a+b)%2==1 and n*n<x<=n*n+2*n
            hit=any(pulse(p,a) for p in owners)
            assert hit==(Q(2*a*b,x).denominator!=x)
            if not hit:
                assert x%12 in (1,5)
                visible[x]+=1
    f=sum(visible.values())
    assert H*k<=f+columns+rem and columns<=H*cap
    if H>=k:
        assert 2*rem<=H*k and H*k<=2*(f+H*cap)
        if k>=4*cap: assert H*k<=4*f
    assert 2*f<=len(visible)*2**plog(n*n+2*n)
    ops["corner_compare"]+=k*H
    return dict(H=H,K=k,positions=H*k,live=f,addresses=len(visible),
                max_local=max(visible.values(),default=0),first=columns,rest=rem)


def invert(n,cuts,rows,ops,examples):
    """Independent x-first enumeration. No factor labels used in the coordinate sweep."""
    L=n*n
    bank=frozen(n)
    answer=[[0]*len(KEYS) for _ in cuts]
    signed=defaultdict(Q)
    for x,cells in sector.direct(n).items():
        labels=towers(x,bank)
        p=int(labels==[(x,x)])
        h=0
        for d,power in labels:
            for _ in range(power.bit_length()):
                if power==1:break
                h+=1
                power//=d
            assert power==1
        k={11:-3,7:3}.get(x%12,1)
        live=[(a,b) for a,b in cells if Q(2*a*b,x).denominator==x]
        r,m=len(live),len(cells)
        for a,b in cells:
            g=Q(2*a*b,x)
            f=Q(k*b*b-a*a,x)
            assert f*f+k*g*g==1
            if k==1:
                t=Q(b-a,b+a)
                assert (1-t*t)/(1+t*t)==g
            ops['conic']+=1
        if r:
            a,b=live[0]
            tags=set()
            for c,d in live:
                for sign in (-1,1):
                    # Multiplication by the invertible b avoids taking a modular inverse.
                    tag=tuple(q for q,_ in labels if b*c%q == (sign*a*d)%q)
                    assert tag not in tags
                    tags.add(tag)
            assert len(tags)==2**len(labels)
            ops["signed_injection"]+=len(tags)
        for a,b in live:
            seen=set()
            for c,d in cells:
                if (a,b)==(c,d):continue
                D,S=Q(a*d-b*c,x),Q(a*d+b*c,x)
                assert D and 0<S<1
                assert Q(a*c+k*b*d,x)**2+k*D**2==1
                assert Q(a*c-k*b*d,x)**2+k*S**2==1
                assert S*S-D*D==Q(2*a*b,x)*Q(2*c*d,x)
                u,v=sorted([S.denominator,D.denominator])
                assert 1<u<=n<v and u*v==x and u not in seen
                seen.add(u)
                ops["split"]+=1
                key=str(x%12)+("_contracted" if (c,d) not in live else "_full")
                examples.setdefault(key,dict(N=n,x=x,offset=x-L,wave30=x//30,slot=x%30,
                    first=[a,b],mate=[c,d],D=str(D),S=str(S),lower=u,cofactor=v))
            assert seen=={j for j in range(2,n+1) if pulse(j,x)}
        A=m*(2-m)
        B=r*(2-r)
        E=int(m==1 and not p)
        R=int(r==1 and not p)
        T=B+r*(r-1)*(r-2)//3
        wt=2*int(h%2==0)
        lane=1 if x%4==1 else -1
        for j,bound in enumerate(cuts):
            if labels[0][0]<=bound:continue
            if bound==isqrt(n):
                assert all(cells.count(cell)==1 for cell in cells)
                assert T-R==p
                signed[lane,"reference"]+=Q(lane*p,x*x)
                signed[lane,"projection"]+=Q(lane*(T-R),x*x)
            M=r*(2-m)
            vals=[p,m,m*(m-1),E,A-E,r,r*(r-1),R,B-R,T-R,(1-p)*(B-R),wt*(B-R),
                (1-p)*(A-E),wt*(A-E),r==2,r==4,r>=8,m==3,M,(1-p)*M,wt*M,r*(m-1),m>r and r>0]
            for i,v in enumerate(vals):answer[j][i]+=v
    assert answer==rows
    for lane in (1,-1):assert signed[lane,"reference"]==signed[lane,"projection"]
    ops["address_oracle"]+=1


def run(raw):
    samples={}
    angles={}
    ops=Counter()
    examples={}
    totals={cut:Counter() for cut in CUTS}
    passed={cut:Counter() for cut in CUTS}
    minimum={}
    runs=[]
    for line in raw.splitlines():
        n,b,s,z,*values=map(int,line.split())
        assert b**5<=n*n<(b+1)**5 and s==isqrt(n)
        assert z**3<=n*n+2*n<(z+1)**3
        runs.append(n)
        rows=[values[i:i+len(KEYS)] for i in range(0,len(values),len(KEYS))]
        cuts=[3,b,s,z]
        if n<=143 or n in (210,291,540):invert(n,cuts,rows,ops,examples)
        if n in (30,49,95,122,210,2310,3500,*LARGE):
            samples[n]=dict(zip(CUTS,rows))
            angles[n]=[corner(n,k,ops) for k in sorted(set([1,4,4*plog(n)]))]
        for cut,row in zip(CUTS,rows,strict=True):
            m=dict(zip(KEYS,row,strict=True))
            assert m['full']-m['mixed_bill']==m['mixed']<=m['P']
            assert m['C1']-m['twiceC2']-m['leak']==m['raw_corrected']<=m['P']
            assert m['full']-m['ordered_full']-m['odd_tips']==m['full_corrected']<=m['P']
            assert max(m[x] for x in KEYS if x.startswith(('even_','delete_')))<=0
            if cut=='sqrt':
                assert m['mixed']==m['P']-8*m['r4']-2*m['raw3']
                assert m['cubic']==m['P'] and not m['r8plus']
            if cut=='cube': assert m['mixed']==m['P']
            totals[cut].update(m)
            for f in ('raw_corrected','full_corrected','mixed'):
                passed[cut][f]+=m[f]>0
                score=(Q(m[f],m['P']),n)
                minimum[cut+'_'+f]=min(minimum.get(cut+'_'+f,score),score)
    assert runs==list(range(30,3501))+LARGE
    return dict(all_checks_ok=True,carrier="N=30..3500 plus nine larger shells",large=LARGE,
        shells=len(runs),keys=KEYS,examples=examples,minima={k:[str(q),n] for k,(q,n) in minimum.items()},
        samples=samples,totals=totals,counts_positive=passed,corner=angles,native_operator_receipts=ops,
        ablation="OFF bare unit rails. ON #171 screened physical addresses. Full coordinates as origins, all competitors charged in mixed. Prime deletion and twice even depth keep the same physical weights.",
        scope="Cubic projection diagnostic only at sqrt. Other cubic columns carry no bound. Only finite tests establish the displayed margins.",
        source_hashes={k:sha256((HERE/k).read_bytes()).hexdigest() for k in
            ['arc_scan.cpp','../CrescentGrid/pulse_bank.hpp','../GammaCrossing/replay_gamma.py',
             '../CrescentGrid/replay_powers.py','../replay.py','../FoldedWindows/replay_fold.py']},
        sweep_sha256=sha256(raw).hexdigest())


if __name__=="__main__":
    assert __debug__
    print(json.dumps(run(sector.replay_fold.sweep('arc_scan.cpp')),sort_keys=True,separators=(',',':')))
