"""Source phase arithmetic adapted from sealed Saito v32; no destination oracle."""
import collections
def root(n):
    if n<2:return n
    x=1<<((n.bit_length()+1)//2)
    while True:
        y=(x+n//x)//2
        if y>=x:return x
        x=y

def prod(a):
    r=1
    for x in a:r*=x
    return r

def bank(n):
    flags=bytearray(n//2+1); ps=[2] if n>=2 else []
    for q in range(3,n+1,2):
        if flags[q//2]:continue
        ps.append(q)
        if q*q<=n:
            start=q*q//2
            flags[start::q]=b"\x01"*((len(flags)-1-start)//q+1)
    return ps

def fact(n,ps):
    fs={}
    for p in ps:
        if p*p>n:break
        while n%p==0:fs[p]=fs.get(p,0)+1;n//=p
    if n>1:fs[n]=fs.get(n,0)+1
    return fs

def vp(x,p):
    assert x!=0
    r=0
    while x%p==0:x//=p;r+=1
    return r

def invtable(p):
    a=[0,1]
    for i in range(2,p):a.append((- (p//i)*a[p%i])%p)
    return a

def invmod(a,p):
    a%=p;assert a
    # Fermat inverse with counted arithmetic in the caller where applicable.
    e=p-2;r=1
    while e:
        if e%2:r=r*a%p
        a=a*a%p;e//=2
    return r

def count_ap(a,b,d,r):
    if a>b:return 0
    return (b-r)//d-(a-1-r)//d

def ceildiv(a,b):return -((-a)//b)

def crt(a,d,b,p):
    assert d%p
    return (a+d*((b-a)*invmod(d,p)%p))%(d*p),d*p

def head_terms(head,E):
    terms=[(0,1,1)]
    for p in head:
        new=[]
        for r,d,sgn in terms:
            new.append((r,d,sgn))
            for b in sorted({0,E%p}):
                a,m=crt(r,d,b,p);new.append((a,m,-sgn))
        terms=new
    return terms

def head_count(a,b,head,E):return sum(sign*count_ap(a,b,d,r) for r,d,sign in head_terms(head,E))

def mask(a,b,p,r,clip_a=None,clip_b=None):
    lo=max(a,clip_a) if clip_a is not None else a
    hi=min(b,clip_b) if clip_b is not None else b
    first=lo+(r-lo)%p
    if first>hi:return 0
    cnt=(hi-first)//p+1
    if cnt==1:return 1<<(first-a)
    return (((1<<(p*cnt))-1)//((1<<p)-1))<<(first-a)

