"""FAPA reference engine: exact integer source geometry; no target oracle in advance."""
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent

def save(name, data):
    ROOT.joinpath('results',name+'.json').write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')

def isqrt(n):
    assert n>=0
    if n<2:return n
    x=1<<((n.bit_length()+1)//2)
    while True:
        y=(x+n//x)//2
        if y>=x:
            assert x*x<=n<(x+1)*(x+1)
            return x
        x=y

def ceildiv(a,b):
    assert b>0
    return -((-a)//b)

def ipow(x,e):
    t=1
    while e:
        if e&1:t*=x
        x*=x;e//=2
    return t

class PrimePrefix:
    """Complete square-onset source prefix, with a certified generation horizon."""
    def __init__(self, values, covered):
        self.values=values;self.covered=covered
    def __len__(self):return len(self.values)
    def __getitem__(self,k):return self.values[k]
    def __iter__(self):return iter(self.values)

def require_prefix(bank,U):
    assert isinstance(bank,PrimePrefix) and bank.covered>=U

def prime_bank(U):
    # Native forward square-onset source clock. Horizon independent of last prime.
    flags=bytearray(U+1)
    for p in range(2,isqrt(U)+1):
        if not flags[p]:
            for x in range(p*p,U+1,p):flags[x]=1
    return PrimePrefix([p for p in range(2,U+1) if not flags[p]],U)

def nextprime_after(n,bank):
    k=bisect_right(bank,n)
    assert k<len(bank)
    return bank[k]

def geom(N):
    a=max(N*N+1,N*(N+1)-2*isqrt(N));U=min((N+1)*(N+1)-1,N*(N+1)+2*isqrt(N))
    return a,U,U-a+1

def key(A,n):
    assert A>0
    t,r=divmod(n,A);assert A*t+r==n
    return (t,r)

def witness(A,n,d):
    t,r=key(A,n);u,v=divmod(n,d);assert A*t+r==d*u+v
    return (t,r,u,v)

def shear(n,p,d):
    Q,R=divmod(n,d);T,V=divmod(Q,p);r=R+d*V
    assert (p*d)*T+r==n and r<p*d
    assert divmod(n,p*d)==(T,r)
    return T,r

class Mask:
    """Unit coefficients only; address keys are outer and inner WaveSet exponents."""
    def __init__(self,A,positions):
        self.A=A;self.pos=frozenset(positions)
        assert A>0 and all(t>=0 and 0<=r<A for t,r in self.pos)
    @classmethod
    def from_addresses(cls,A,addresses):return cls(A,(key(A,x) for x in addresses))
    def addresses(self):return {self.A*t+r for t,r in self.pos}
    def had(self,other):
        assert self.A==other.A
        return Mask(self.A,self.pos&other.pos)
    def union(self,other):
        assert self.A==other.A
        return Mask(self.A,self.pos|other.pos)
    def diff(self,other):
        assert self.A==other.A
        return Mask(self.A,self.pos-other.pos)
    def disjoint(self,other):
        assert not self.had(other).pos
        return self.union(other)
    def eval11(self):return len(self.pos)

def signed_coeff(A,x,eta=-1):
    # Unreduced Euclidean fraction. Chi4 and Boolean unit support kept separate.
    assert x%2==1 and eta in (-1,1)
    return (key(A,x),1 if x%4==1 else eta,x*x)

def bandpass(z,on,off):return min(1,max(0,z+1-on))*min(1,max(0,off+1-z))

def zone(q,q0,U):
    h=isqrt(U//q0);k=U//(q0*q0);top=isqrt(U)
    if not q0<=q<=top:return 0
    z=[bandpass(q,q0,min(h,top)),bandpass(q,max(q0,h+1),min(k,top)),bandpass(q,max(q0,k+1),top)]
    assert sum(z)==1
    return z[0]+2*z[1]+3*z[2]

def proper(p,x):return p*p<=x and x%p==0 # p comes only from certified bank

def head(a,U,q0,bank,A):
    # Head clearing means removing proper prime sources below q0.
    # All experiments have a>q0; arbitrary intervals must keep small prime exceptions.
    assert a>=q0
    require_prefix(bank,max(isqrt(U),q0-1))
    gone=set()
    for p in bank:
        if p>=q0:break
        for x in range(max(p*p,p*ceildiv(a,p)),U+1,p):
            assert proper(p,x)
            gone.add(x)
    return Mask.from_addresses(A,range(a,U+1)).diff(Mask.from_addresses(A,gone))

def factors_from_hits(x,ps):
    f=[];u=x
    for p in ps:
        e=0
        while u%p==0:u//=p;e+=1
        assert e>0;f.append((p,e))
    if u>1:f.append((u,1)) # residual > sqrt(x) or prime, by complete proper-source bank
    return f

def rsc(f):
    R=S=C=1;k=j=ell=shared=B=omega=0
    for p,e in f:
        c=int(e>=3 and e%2==1);l=int(e==1);s=e//2-c
        assert l+2*s+3*c==e
        R*=ipow(p,l);S*=ipow(p,s);C*=ipow(p,c)
        k+=l;j+=int(s>0);ell+=c;shared+=int(s>0)*c;B+=s;omega+=e
    A=R*C;T=S*C
    return (R,S,C,A,T,k,j,j-shared,ell,ell-shared,shared,B,omega,k+B+2*ell,k+ell+min(1,B+ell))

def species(f):
    if not f:return 'UNIT'
    _,_,_,_,_,k,j,j0,l,_,s,B,om,_,_=rsc(f)
    if j==0 and l==0:return 'P_A' if k==1 else 'P_'+str(k)
    if k==0 and l==0:return ('SQ_A' if B==1 else 'SQ_B') if j==1 else 'SQ_SQ'
    if k==0 and j0==0:return ('C_A' if s==0 else ('SQ_A_C_A' if B==1 else 'SQ_B_C_A')) if l==1 else 'C_C'
    if l==0:return 'P_SQ'
    if j0==0:return 'P_C'
    if k==0:return 'SQ_C'
    return 'P_SQ_C'

def three_band(x,u,v):
    # Native sHat = (hi-lo+1)*(hi+lo), halfSumZ=x*(x-1)/2.
    b=u+v;c=u*v;h=x*(x-1)//2+(c-b+1)//2
    hi=h+x+b-1
    n=(hi-h+1)*(hi+h)+(c-b+1)%2*(x+b)-b*c
    assert n==x*(x+u)*(x+v)
    return n

def band_product(fs):
    ans=1;i=0
    while i+3<=len(fs):
        a,b,c=fs[i:i+3];ans*=three_band(a,b-a,c-a);i+=3
    for x in fs[i:]:ans*=x
    return ans

def record(A,n,f):
    x=rsc(f);R,S,C,A_sq,T=x[:5]
    assert R*S*S*C*C*C==A_sq*T*T==n
    fs=[p for p,e in f for _ in range(e)]
    assert band_product(fs)==n
    lpf=f[0][0];gpf=f[-1][0]
    # Native quotient-zone GPF precursor, exact exponent retained.
    m=n//ipow(gpf,f[-1][1]);assert m*ipow(gpf,f[-1][1])==n
    assert all(p<gpf for p,e in f[:-1])
    for p,e in f:
        w=witness(A,n,p);assert w[3]==0
        assert proper(p,n)==(w[2]>=p)
        shear(n,p,A)
    chiral=1 if n%4==1 else (-1 if n%4==3 else 0)
    return {'addr':key(A,n),'n':n,'lpf':lpf,'gpf':gpf,'factors':f,'rsc':x,'sp':species(f),'chi4':chiral,'gpf_shell':m,'gpf_e':f[-1][1]}

def rank_receiver(r,marked):
    assert 0<=r<=3 and marked in (0,1)
    return 3-4*r+r*r+marked

def exact_window(a,U,q0,bank,A=840):
    assert A%4==0 and a>=q0 and a>=2
    live=head(a,U,q0,bank,A);R=live.addresses();hits=defaultdict(list);byzone=[set(),set(),set()];sz=[0,0,0]
    for p in bank:
        if p<q0:continue
        if p*p>U:break
        z=zone(p,q0,U);sz[z-1]+=1
        for n in range(max(p*p,p*ceildiv(a,p)),U+1,p):
            if key(A,n) in live.pos:
                assert proper(p,n) and witness(A,n,p)[3]==0
                hits[n].append(p);byzone[z-1].add(n)
    masks=[Mask.from_addresses(A,s) for s in byzone]
    assert not masks[2].had(masks[0].union(masks[1])).pos
    comp=masks[0].union(masks[1]).disjoint(masks[2]);P=live.diff(comp);prime_addresses=P.addresses()
    rr={};gpf_poly=defaultdict(set);pulse_poly=defaultdict(set);classes=defaultdict(set);marks=Counter();rhist=Counter();z2_repeat=0
    for n in sorted(R):
        ps=hits[n];f=factors_from_hits(n,ps);rec=record(A,n,f);rr[n]=rec
        sp=rec['sp'];pulse_poly[sp].add(key(A,n));gpf_poly[sp].add(key(A,rec['gpf_shell']*ipow(rec['gpf'],rec['gpf_e'])))
        om=rec['rsc'][12];r=len(ps);rhist[r]+=1
        assert (sp=='P_A')==(n in prime_addresses)
        assert (r==0)==(om==1)
        if q0*q0*q0*q0>U:
            assert om<=3
            Q=int(om==3 and len(f)==2);assert Q==int(r==2)
            assert rank_receiver(r,Q)==3*int(om==1)
        if n in byzone[2]:assert om==2 and r==1
        if n in byzone[1] and om==3 and len(f)==2:
            z2_repeat+=1
            for p,e in f:
                if e==2:assert zone(p,q0,U)==1
        c='prime' if om==1 else ('higher' if om>=4 else ('repeated' if om==3 and len(f)==2 else ('triple' if om==3 and len(f)==3 else 'single_rank')))
        if c=='single_rank':assert r==1
        classes[c].add(n);marks[(sp,rec['chi4'])]+=1
    assert dict(pulse_poly)==dict(gpf_poly)
    total=Mask(A,())
    for s in classes.values():total=total.disjoint(Mask.from_addresses(A,s))
    assert total.pos==live.pos
    return {'a':a,'U':U,'q0':q0,'A':A,'live':live.eval11(),'P':P.eval11(),'source_zones':sz,'source_total':sum(sz),'zone_debits':[m.eval11() for m in masks],'masked_union':comp.eval11(),'zone12_overlap':len(masks[0].had(masks[1]).pos),'zone2_repeat_controls':z2_repeat,'rank_hist':dict(rhist),'classes':{k:len(v) for k,v in sorted(classes.items())},'species_chiral':{str(k):v for k,v in sorted(marks.items())},'pulse_quotient_reconstruction_equal':True},live,rr,hits

def exact_shell(N,bank,A=840):
    a,U,L=geom(N);q0=nextprime_after(min(L,N),bank)
    # if next source beyond square bank, live head covers every proper source.
    row,live,rr,hits=exact_window(a,U,q0,bank,A)
    row.update(N=N,L=L)
    return row,live,rr,hits

def interval_count(bank,l,h):return max(0,bisect_right(bank,h)-bisect_left(bank,l))

def controls(bank):
    ct=Counter();witnesses=[]
    for z in range(30):
        for a in range(12):
            for b in range(12):
                e=bandpass(z,a,b);assert e==int(a<=z<=b)
                for X in (-4,0,1,5):assert ipow(X,e)==1+e*(X-1);ct['band_switch']+=1
    for x in range(-8,17):
        for u in range(12):
            for v in range(12):three_band(x,u,v);ct['native_cubic']+=1
    for A in (4,24,120,840):
        for off in range(30):
            a=Mask.from_addresses(A,range(off,off+24,2));b=Mask.from_addresses(A,range(off+3,off+31,3))
            sa=a.addresses();sb=b.addresses();inter=a.had(b);uni=a.union(b);dif=a.diff(b)
            assert inter.addresses()==sa&sb and uni.addresses()==sa|sb and dif.addresses()==sa-sb
            for k in a.pos|b.pos:
                p=int(k in a.pos);q=int(k in b.pos);assert p*q==int(k in inter.pos) and p+q-p*q==int(k in uni.pos) and p-p*q==int(k in dif.pos)
                ct['hadamard_coefficients']+=1
    # Exhaustive small rough windows, including non-shell windows and square boundary.
    for q0 in (3,5,7,11,13):
        for a in (q0,30+q0,90+q0,300+q0):
            for L in (7,50,250,500):
                row,_,rr,_=exact_window(a,a+L-1,q0,bank,24);ct['windows']+=1;ct['typed_rows']+=row['live']
                if row['zone2_repeat_controls'] and len(witnesses)<6:witnesses.append(row)
    # Deliberate counterexample: 5^2*7 in zone 2 of U=180, q0=5.
    assert zone(5,5,180)==1 and zone(7,5,180)==2 and proper(7,175)
    assert rank_receiver(2,1)==0 and rank_receiver(2,0)==-1
    return {'checks':dict(ct),'zone2_repeat_witness':{'x':175,'factors':[[5,2],[7,1]],'q0':5,'U':180,'zone5':1,'zone7':2},'additional_witnesses':witnesses}

if __name__=='__main__':
    bank=prime_bank(1000005)
    save('controls',controls(bank))
    rows=[]
    for N in range(2,4097):
        row,*_=exact_shell(N,bank);rows.append(row)
    save('shells_contiguous',rows)
    print('continuous',len(rows),'min P',min(r['P'] for r in rows),'rows',sum(r['live'] for r in rows),flush=True)
    deep=[]
    for N in (10000,100000,1000000):
        row,*_=exact_shell(N,bank);deep.append(row);print('deep',row,flush=True)
    save('shells_deep_small',deep)
