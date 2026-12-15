"""Read the signed factorial changes by physical addresses and quotient cells."""
from collections import Counter, defaultdict
from math import isqrt, prod


def crest(q):
    return q-q//2-q//3-q//5+q//30


def product_tree(seq):
    seq = list(seq)
    while len(seq)>1:
        seq = [seq[i]*seq[i+1] for i in range(0,len(seq)-1,2)]+seq[len(seq)//2*2:]
    return seq[0] if seq else 1


def height_floor(a,b):
    """Lower endpoint of the unique enclosing binary octave, by integer comparison."""
    k=a.bit_length()-b.bit_length()
    if a << max(0,-k) < b << max(0,k):
        k-=1
    assert b << max(0,k) <= a << max(0,-k)
    assert a << max(0,-k-1) < b << max(0,k+1)
    return k


def read(pulse, frozen, cube_root, registers, W, X, Y):
    H=Y-X
    assert X<=Y<=X+X
    b=cube_root(Y)
    def rise(k):
        return product_tree(range(X//k+1,Y//k+1))
    top,bot=rise(1)*rise(30),rise(2)*rise(3)*rise(5)
    # Every factor is attached to its actual quotient, including nonunit lanes.
    rem=list(range(X+1,Y+1))
    exps=[{} for _ in rem]
    for p in frozen(isqrt(Y)):
        for q in range(X//p+1, Y//p+1):
            addr=p*q
            i=addr-X-1
            e=0
            while pulse(p,rem[i]):
                e+=1
                rem[i]//=p
            assert e>0
            exps[i][p]=e
    changes=Counter()
    new=[]
    freq=Counter()
    for i,m in enumerate(rem):
        x=X+1+i
        if m>1:
            assert m*m>Y
            exps[i][m]=1
        fs=exps[i]
        assert prod(p for p,e in fs.items() for _ in range(e))==x
        r=registers(fs)
        freq[r]+=1
        if r[0]==1 and not r[1] and not r[3]:
            new.append(x)
        for p,e in fs.items():
            k=1
            for _ in range(e):
                k*=p
                j=x//k
                changes[p,k]+=1-pulse(2,j)-pulse(3,j)-pulse(5,j)+pulse(30,j)
    # Binary endpoint differences are evaluated separately for each prime power.
    signed=defaultdict(lambda: [[],[]])
    square={}
    for (p,k),v in changes.items():
        assert v==crest(Y//k)-crest(X//k) and -1<=v<=1
        if not v:
            continue
        if k>p:
            band="higher"
            if p>b:
                assert k==p*p
                j=Y//k
                assert 1<=j<=b and X<k*j<=Y
                if X==isqrt(X)*isqrt(X) and H==2*isqrt(X):
                    assert j not in square
                square[j]=p
        elif p>X:
            assert v==1 and p==k
            band="new"
        elif p>Y//6:
            raise AssertionError((p,k,v))
        else:
            if v>0:
                assert p<=Y//7
            band="small" if p<=b else ("middle" if p<=isqrt(Y) else "exterior")
        signed[band][int(v<0)].append(p)
    assert sorted(new)==sorted(signed["new"][0])
    products={k:[product_tree(z) for z in signed[k]]
              for k in ("small","middle","exterior","higher","new")}
    early=[prod(products[k][i] for k in ("small","middle","exterior")) for i in range(2)]
    up,down=products["higher"]
    # source_exchange, both orientations of power_change_bound, newSources_gt_one_iff
    rhs=bot*early[0]*up
    lhs=top*early[1]*down
    assert lhs==rhs*products["new"][0] and (lhs>rhs)==bool(new)
    coarse=product_tree([Y*isqrt(Y)]*b)
    is_shell=X==isqrt(X)*isqrt(X) and H==2*isqrt(X)
    if is_shell:
        assert up<=down*coarse and down<=up*coarse
    # OFF uses only upward earlier first-rung changes, holding the vertical price fixed.
    off=top*down>bot*early[0]*up
    x=new[0] if new else X+1
    w,r=divmod(x,W)
    return dict(W=W,X=X,Y=Y,length=H,b=b,prices={k:height_floor(*v) for k,v in products.items()},
            counts={k:list(map(len,v)) for k,v in signed.items()},new=len(new),unique_species=len(freq),
            early=height_floor(*early),up_only=height_floor(early[0],1),
            crest=height_floor(top,bot),height_cost=height_floor(coarse,1),
            eft_on=lhs>rhs,eft_off=off,coarse=(top*early[1]>bot*early[0]*coarse) if is_shell else None,
            wave=w,slot=r,address=x)


def replay(pulse,frozen,cube_root,registers):
    rows=[]
    for W,q in ((6,5),(30,7),(210,11),(2310,13)):
        for N in (W,q*W-1):
            rows.append(read(pulse,frozen,cube_root,registers,W,N*N,N*N+2*N))
        t=q*q*W-2*q+1
        rows.append(read(pulse,frozen,cube_root,registers,W,t*W,(t+1)*W))
    # A separate null control and the first blocked width-six wave.
    for X,Y in ((89,96),(90,96),(113,126),(294,306),(10800,10830)):
        rows.append(read(pulse,frozen,cube_root,registers,6 if X<1000 else 30,X,Y))
    assert all(not row["eft_on"] for row in rows[-5:])
    return rows
