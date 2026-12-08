from native import *
from math import prod, factorial
PLAN=json.loads((ROOT/'PLAN.json').read_text())
def korial(a,L):return prod(range(a,a+L))
def kflex(x,k):return korial(max(0,x-k),k+1)
def tick(x,k):return (x**(1<<k)).bit_length()-1
@lru_cache(maxsize=None)
def log_box(x):
    # Pade/atanh bridge on a reduced mantissa, with rational remainder.
    x=Fraction(x);assert x>0;e=0
    while x>=2:x/=2;e+=1
    while x<1:x*=2;e-=1
    def at(y):
        # Same atanh pincer as the three-term native bridge, with a
        # longer finite sum and explicit geometric remainder.
        u=(y-1)/(y+1);P=10**24;v=u;lo=hi=0
        for j in range(16):
            t=2*v/(2*j+1);lo+=t.numerator*P//t.denominator;hi+=ceildiv(t.numerator*P,t.denominator);v*=u*u
        t=2*v/(33*(1-u*u));hi+=ceildiv(t.numerator*P,t.denominator)
        return Fraction(lo,P),Fraction(hi,P)
    a,b=at(x);c,d=at(Fraction(2));return (a+e*(c if e>=0 else d),b+e*(d if e>=0 else c))
def intersects(a,b):return max(a[0],b[0])<=min(a[1],b[1])
def lock_anchor(H,B):
    p=prime_bank(H);W=prod(p);L=1
    for q in p:
        k=q
        while k<=B:L*=q;k*=q
    return W*L

def prefix_stage(W,q,bank):
    # prefix full alphabet, no new prime discoveries needed for next frame.
    assert q<=W;A=q*W;head=tuple(p for p in bank if p<W);old=tuple(p for p in head if W%p==0)
    # raw unit wheel transported to qW and next q strike; keep seed q.
    raw={r for r in range(1,W) if all(r%p for p in old)}
    copies={j*W+r for j in range(q) for r in raw};struck={x for x in copies if x%q==0};assert struck=={q*r for r in raw}
    new=copies-struck;proper_new=new|{q};assert len(new)==(q-1)*len(raw)
    target=Mask.full(W,2,A-1);by=defaultdict(list);src=0
    for p in head:
        if p*p>A-1:break
        H=target.hit(p);src+=H.count()
        for x in H.values():by[x].append(p)
    # complete source bank from wave zero; extract powers, then quotient residue.
    counts=Counter();locked=0;carry=0;depths=0;new_gpf=0
    for x in range(2,A):
        u=x;fs=[]
        for p in by[x]:
            e=depth(p,u);u//=p**e;fs.append((p,e))
        if u>1:
            fs.append((u,1));new_gpf+=int(u>=W and x>=W)
        z=record(W,x,tuple(fs));counts[z[4]]+=1
        if x>=W:
            t,r=grid(W,x)
            for p in old:
                if r>0 and depth(p,r)<depth(p,W):assert depth(p,x)==depth(p,r);locked+=1
                else:carry+=1
            depths+=sum(e for _,e in fs)
    oracle=prime_bank(A-1);assert counts['P_A']==len(oracle)
    # fixed-width storage proxy, not entropy or runtime claim.
    return {'W':W,'q':q,'next_W':A,'prefix_share':rat(1,q),'prefix_prime_count':len(head),'source_table_bits':len(head)*W.bit_length(),'raw_prefix_slot_bits':W,'frame_indicator_bits':A,'all_proper_source_incidences':src,'inherited_source_incidences':src,'inherited_fraction':rat(1),'new_GPF_quotients':new_gpf,'old_prime_depth_locks':locked,'old_prime_depth_carries':carry,'total_depth_in_generated_waves':depths,'inherited_valuation_depth_fraction':rat(depths-new_gpf,depths),'species':dict(counts),'proper_wheel_seed_q_kept':q in proper_new}

def main():
    ps=prime_bank(200);chain=[];W=1
    for i,p in enumerate(ps[:15],1):
        W*=p
        if i<2:continue
        v=1;m=0
        for q in ps[i:]:
            if v*q>W:break
            v*=q;m+=1
        chain.append({'stage':i,'W':W,'next_p':ps[i],'m':m,'prod':v,'next_excluded':ps[i+m],'prefix_share':rat(1,ps[i]),'square_horizon':W*W});assert v<=W<v*ps[i+m]
    stages=[];W=30
    for q in (7,11,13):stages.append(prefix_stage(W,q,prime_bank(W-1)));W*=q
    controls=Counter();locks=[];maxwidth=Fraction(0)
    for H,B in ((64,32),(256,128),(512,256),(1000,256),(1000,1000)):
        A=lock_anchor(H,B);psh=prime_bank(H);min_checks=0
        for p in psh:
            e=depth(p,A);assert p**(e-1)<=B<p**e
            r=p**(e-1);A0=A//p;t=(-r//(p**(e-1))*pow(A0//(p**(e-1)),-1,p))%p;t=t or p
            assert depth(p,t*A0+r)>e-1;min_checks+=1
            for r in range(1,B+1,1 if B<=256 else 7):
                for s in (-1,1):
                    x=3*A+s*r;assert depth(p,x)==depth(p,r) and decode(A,grid(A,x))==x;controls['lock']+=1
        for a in (1,17,101,1000000000000):
            K=korial(a,2*B);assert K%factorial(2*B)==0
            for p in psh:
                if p>2*B:continue
                for r in (1,B,max(1,B//2),p**depth(p,A//p)):
                    if r>B:continue
                    assert depth(p,K+r)==depth(p,r);controls['korial_lock']+=1
        locks.append({'H':H,'B':B,'bits':A.bit_length(),'factorial_bits':factorial(H).bit_length(),'minimality_checks':min_checks})
    for X in range(1,90):
        for k in range(0,8):
            if k>X:continue
            assert kflex(X+1,k)-kflex(X,k)==(k+1)*korial(X+1-k,k)
            assert kflex(X,k)==factorial(k+1)*__import__('math').comb(X,k+1);controls['kflex']+=1
        assert Fraction(kflex(X,1),X*X)==1-Fraction(1,X)
        assert Fraction(kflex(X+1,2),X**3)==1-Fraction(1,X*X)
    for A in (30,210,2310,30030,lock_anchor(1000,256)):
        for t in (1,3,17,10**24):
            for r in (1,A//2,A-1):
                x=A*t+r;u=log_box(A);v=log_box(Fraction(x,A));b=log_box(x);w=(u[0]+v[0],u[1]+v[1]);assert intersects(b,w)
                # Intersection with kFlog floor cell converted by ln 2.
                d=log_box(2);T=tick(x,5);f=(Fraction(T,32)*d[0],Fraction(T+1,32)*d[1]);assert intersects(b,f);controls['flog']+=1;maxwidth=max(maxwidth,w[1]-w[0])
    # exact absorber and reciprocity controls, plus mirrored valuation identity.
    bank=prime_bank(100);controls['absorber']=0
    for x in range(2,3001):
        fs=factor(x,bank);r=record(840,x,fs)
        for k in range(2,7):
            u=prod(p**(e%k) for p,e in fs);v=prod(p**(e//k) for p,e in fs);assert u*v**k==x;controls['absorber']+=1
    for E in (720,518400,250000000,10**24):
        S=[x for x in range(2,502) if x%6 in (1,5) and E-x>=2]
        for p in (3,5,7,11):
            for i in range(5):
                for j in range(5):
                    def J(i,j):return 0 if E%(p**min(i,j)) else sum(pulse(p,i,x) if i>=j else pulse(p,j,E-x) for x in S)
                    assert J(i,j)==sum(pulse(p,i,x)*pulse(p,j,E-x) for x in S)
                    assert sum(band(p,i,x)*band(p,j,E-x) for x in S)==p*p*J(i+1,j+1)-p*J(i+1,j)-p*J(i,j+1)+J(i,j);controls['mirrored_gram']+=1
    save('prefix',{'chain':chain,'stages':stages,'anchors':locks,'controls':dict(controls),'flog_max_width_upper':rat(ceildiv(maxwidth.numerator*10**12,maxwidth.denominator),10**12)})
    print('PREFIX',[(r['stage'],r['m']) for r in chain],locks,dict(controls),flush=True)
if __name__=='__main__':main()
