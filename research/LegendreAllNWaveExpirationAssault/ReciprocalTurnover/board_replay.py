"""Matched physical clips, selected columns and signed first-owner comparisons."""
from collections import Counter
from hashlib import sha256
from math import isqrt
from fractions import Fraction
from placed_replay import frozen, pulse, cube_root, placed


def lower_read(x, early, middle, n):
    height = 1
    for p in early+middle:
        rest = x
        while pulse(p,rest):
            rest //= p
            height *= p
    value = 1-len(middle) if height<=n or height==x else 0
    return height,value


def column_choice(n, grid, b):
    z=cube_root(n*n+2*n)
    live=set()
    checked=0
    cells={}
    for x,(a,s,t) in grid.items():
        live.update(a)
        if len(a)+len(s)<2:
            continue
        _,f=lower_read(x,a,s,n)
        assert f==(1-len(s))*(1-len(t))
        checked+=1
        r=max(0,len(a)-1)*max(0,f)
        if r:
            cells[x]=(a,r)
    trace=[]
    total=sum(r for _,r in cells.values())
    while cells:
        count=sum(r for _,r in cells.values())
        g=Counter()
        for a,r in cells.values():
            assert set(a)<=live
            for p in a:
                g[p]+=r
        q=max(live,key=lambda p:(p*g[p],-p))
        assert min(live)>b and sum(z//p for p in live)<=z
        assert sum(g.values())>=2*count
        assert q*g[q]>2*count
        trace.append([q,g[q],count,q*g[q]-count])
        cells={x:(a,r) for x,(a,r) in cells.items() if q not in a}
        live.remove(q)
    assert sum(t[1] for t in trace)==total
    return dict(debt=total,chosen=trace,lower_sign_checks=checked)


def wave_run(n, grid, b):
    # Same endpoints on both rulers, including the left and right overhang.
    lo,hi=n*n,n*n+2*n
    W,prior,rows = 2,[],[]
    for q in frozen(max(3,isqrt(n)+1)):
        if q==2:
            continue
        B=q*W
        t=(lo//B)+1
        h=(hi+1)//B-t
        if h<1:
            break
        a,c=t*B,(t+h)*B
        assert lo<a<c<=hi+1 and (t*q)*W==a and (t*q+h*q)*W==c
        gain=left=right=old=new=slots=paid=0
        example=None
        for x,(early,middle,late) in grid.items():
            if not all(not pulse(p,x) for p in prior):
                continue
            v=(1-len(middle))*(1-len(late))
            m=len(early)
            value=(1-m)*v
            if m>1:
                value=min(value,0)
            if x<a:
                left+=value
                continue
            if x>=c:
                right+=value
                continue
            old+=value
            slots+=1
            if pulse(q,x):
                D,vlow=lower_read(x,early,middle,n)
                rebate=max(0,m-1)*max(0,vlow)
                assert rebate==-value and q>b
                gain+=rebate
                if rebate and example is None:
                    example=dict(x=x,old=divmod(x,W),new=divmod(x,B),D=D,rebate=rebate)
            else:
                new+=value
                paid+=int(not early+middle+late)
        assert 0<=gain and new==old+gain and new<=paid
        assert b<q or old==new
        rows.append(dict(W=W,q=q,t=t,h=h,slots=slots,old=old,new=new,left=left,right=right,
                         gain=gain,terminal=paid,example=example))
        W=B
        prior.append(q)
    return rows


def fraction_pair(x):
    return [x.numerator, x.denominator]


def slide_check(n,p):
    b=p['b']
    m=b*(b+1)//2
    def digits(x,q):
        a,r=divmod(x,q)
        return q*a*(a-1)//2+a*r
    total=price=0
    h=Fraction(0)
    for q in [b]+[q for q in frozen(isqrt(n)) if b<q]:
        t=digits(2*m,q)-2*digits(m,q)
        assert t==sum(min(i,2*m-i) for i in range(q,2*m,q))
        assert q*(4*t+q)>=4*m*m
        total+=t
        if q>b:
            h+=Fraction(1,q)
            price+=4*t+q
    assert total<=m*m and price<4*m*m and h<1
    delta=h*p['raw']-p['linear']+sum(row[4] for row in p['head_steps'])-p['loss']
    assert (1-h)*p['raw'] + delta==p['terminal']
    return dict(m=m,slides=total,price=price,harmonic=fraction_pair(h),
                correction=fraction_pair(delta))


def sweep(end=2048):
    checks=active=choices=0
    negative=0
    on=off=projected_linear=projected_square=0
    worst_on=worst_off=None
    last_negative=None
    minimum=None
    digest=sha256()
    for n in range(2,end+1):
        p=placed(n)
        a,b=p['initial'],p['terminal']
        g=p['gram']
        projected_linear+=int(p['projection']['floor']>0)
        projected_square+=p['projection']['projected_test']
        on+=g['signed_pass']
        off+=g['unsigned_pass']
        if g['supply']>0:
            sq=g['supply']*g['supply']
            worst_on=max(worst_on or (0,0),(Fraction(g['EFT_ON'],sq),n))
            worst_off=max(worst_off or (0,0),(Fraction(g['EFT_OFF'],sq),n))
        slide=slide_check(n,p)
        if slide['correction'][0]<0:
            negative+=1
            last_negative=[n,p['raw'],p['linear'],b,slide['correction']]
        active+=p['addresses']
        checks+=int(a>0)
        choices+=len(p['head_steps'])
        # No minimum is assigned for a zero denominator.
        if b>0:
            v=(Fraction(a,b),n)
            minimum=min(minimum,v) if minimum else v
        digest.update(f"{n} {a} {b} {p['digits_sha256']}\n".encode())
    return dict(first=2,last=end,positive=checks,active=active,head_steps=choices,
                energy_signed_pass=on,energy_unsigned_pass=off,
                projected_linear_pass=projected_linear,projected_square_pass=projected_square,
                worst_signed=fraction_pair(worst_on[0])+[worst_on[1]],
                worst_unsigned=fraction_pair(worst_off[0])+[worst_off[1]],
                negative_corrections=negative,last_negative=last_negative,
                minimum_ratio=[minimum[0].numerator,minimum[0].denominator,minimum[1]],
                sha256=digest.hexdigest())


def band(n,shift,ref=None):
    # Keep w,z fixed on the translated control. Its addresses need not lie in the square shell.
    L=n*n+shift
    H=2*n
    w,z=isqrt(n),cube_root(n*n+2*n)
    ps=frozen(n)
    mid=[1]*H
    up=[1]*H
    first=[0]*H
    for p in ps:
        r=(L//p+1)*p-(L+1)
        assert 0<=r<p and pulse(p,L+1+r)
        if p<=w:
            for i in range(r,H,p):
                if not first[i]:
                    first[i]=p
        else:
            col=mid if p<=z else up
            for i in range(r,H,p):
                col[i]-=1
    D=Counter()
    for q,a,c in zip(first,mid,up):
        D[q]+=a*c
    j=sum(D.values())
    gain=Fraction(1)
    ans=[]
    for p in ps:
        if p>w:
            break
        if 107<=p<=239:
            if not ans:
                before=gain*j/H
            ans.append([p,j,D[p],j-p*D[p]])
        j-=D[p]
        gain*=Fraction(p,p-1)
        if p==239:
            after=gain*j/H
    if ref is not None:
        assert not shift
        assert j==ref['terminal']
        assert [row[-1] for row in ans]==[r[2] for r in ref['head_steps'] if 107<=r[0]<=239]
    return dict(n=n,shift=shift,lo=L,hi=L+H,positive=sum(v[-1]>0 for v in ans),
                minimum=min(ans,key=lambda row:row[-1]),rows=ans,
                scaled_start=[before.numerator,before.denominator],
                scaled_end=[after.numerator,after.denominator])


def tile_screen(n,top):
    """All odd d from 3 through n. Distinguish reciprocal u from the physical x."""
    bank=frozen(top)
    W=1
    for p in bank:
        W*=p
    assert W%2==0 and n%2==0 and n>=6
    prefix=[0]
    for i in range(1,W+1):
        prefix.append(prefix[-1]+int(all(not pulse(p,i) for p in bank)))

    def units(u):
        t,r=divmod(u,W)
        return t*prefix[-1]+prefix[r]

    l=n*n
    u=l+2*n
    slots=odd=short=short_odd=both=direct=0
    edge=None
    prev=l+1
    for d in range(3,n+1,2):
        lo,hi=l//d,u//d
        assert n<=lo<hi<prev
        prev=lo+1
        if d+3<=n:
            gap=l*(d+2)-(u+1)*d
            assert gap>=5*n+3
            edge=gap if edge is None else min(edge,gap)
        slots+=hi-lo
        odd_count=(hi+1)//2-(lo+1)//2
        odd+=odd_count
        if units(d)==units(d-1):
            continue
        short+=hi-lo
        short_odd+=odd_count
        both+=units(hi)-units(lo)
        for v in range(lo+1+lo%2,hi+1,2):
            assert l<d*v<=u
            direct+=int(all(not pulse(p,d*v) for p in bank))
    assert both==direct and edge==5*n+3
    return dict(n=n,W=W,domain=l-n,slots=slots,odd=odd,
                d_clear=short,d_clear_odd=short_odd,both_clear=both,edge_gap=edge)
