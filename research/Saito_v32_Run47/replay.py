"""Saito 32 exact discrete research. Forecast is sealed before post-open labels.
Source-bank trial generation, source-local cofactor masks, no destination bitmap.
Rational tests are cross multiplied. No runtime gcd or floating computations.
"""
import json, pathlib, hashlib, sys, itertools, collections
ROOT=pathlib.Path(__file__).resolve().parent

def dump(name,data):
    (ROOT/name).write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')

def power(a,b):
    r=1
    while b:
        if b%2: r*=a
        a*=a;b//=2
    return r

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
    ps=[]
    for x in range(2,n+1):
        ok=True
        for p in ps:
            if p*p>x:break
            if x%p==0:ok=False;break
        if ok:ps.append(x)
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

def algebra(ps):
    count=0; valcount=0; directions=0; strip=0; qr=0; qr_out=0; cos=0; scale=0; overlap=0; aff=0
    for s in range(1,101):
        for p in range(s,101):
            E=s+p;W=s*p;d=p-s;Q=s*s+p*p
            assert 4*W==E*E-d*d and E*E==Q+2*W
            # t=d/E, x=s/p, lambda=2W/Q. Cross multiplication of all four rational charts.
            vals=[(W,E*E),(E*E-d*d,4*E*E),(s*p,(s+p)**2),(2*W,2*(Q+2*W))]
            assert all(a*E*E==b*W for a,b in vals)
            for znum,zden in [(E,p),(E,s)]:assert E*E*zden*zden-E*E*znum*zden+W*znum*znum==0
            assert (s==p)==(E*E==4*W)
            fs,fp,fe=fact(s,ps),fact(p,ps),fact(E,ps)
            g=1
            for q in sorted(set(fs)|set(fp)|set(fe)):
                a,b=fs.get(q,0),fp.get(q,0);v=fe.get(q,0);w=a+b
                m=min(a,b);g*=power(q,m)
                assert m==min(v,w//2) and (w>=2*v or w%2==0)
                assert min(2*v,w)==2*m and min(v-m,w-2*m)==0
                valcount+=1
            assert E%g==0 and W%(g*g)==0
            for a,b in [(s,p),(p,s)]:
                z=[a*b,a*b*b]
                for k in range(2,6):
                    z.append(E*z[-1]-W*z[-2]);assert z[-1]==a*power(b,k+1);directions+=1
            assert s*p*p+p*s*s==E*W and s*p*p-p*s*s==d*W
            count+=1
    for k in range(2,6):
        # derivative numerator of x/(1+x)^k is 1-(k-1)x.
        for num in range(1,12):
            den=2*(k-1)
            assert (den-(k-1)*num==0)==(num==2)
    assert (10*10-20*10+75)%25==0 and 10%25 not in (5,15)
    # d^2<=n is sufficient, not necessary for the direct QR exchange.
    for n in range(2,1500):
        for d in range(2,min(n,40)+1):
            q,r=divmod(n,d)
            if q==0:continue
            assert divmod(n,q)==(d+r//q,r%q)
            if n>=d*d:assert r<q
            elif r>=q:qr_out+=1
            qr+=1
    assert divmod(63,8)==(7,7) and divmod(63,7)==(9,0)
    for b,c in itertools.product(range(1,8),repeat=2):
        for q,u in itertools.product(range(2,18),repeat=2):
            T=c*q+b*u;n=q*u
            assert T*T-4*b*c*n==(c*q-b*u)*(c*q-b*u)
            for Z in [c*q,b*u]:assert Z*Z-T*Z+b*c*n==0
            strip+=1
    assert 2%2==0 and (3*5)%2!=0
    # Mod24 quotient carry, including large addresses and p^2 self-inverse rails.
    cosmic=0
    for magnitude in range(6,25,3):
        for q in [5,7,11,13,17,19,23,29]:
            for r in range(24):
                x=24*power(10,magnitude)+r; t=x//24; y=x*q*q
                assert y%24==r and y//24==q*q*t+((q*q-1)*r)//24
                cosmic+=1
    # Affine intersection with parity/chirality (mod 4), clipped via lcm-free scan of a period.
    wrong_untyped=wrong_half=0
    for m in range(2,33):
        for a in range(m):
            for lo in [-11,0,13]:
                for width in [1,2,9,27,64]:
                    hi=lo+width-1
                    for rail in [1,3]:
                        period=4*m
                        residues=[r for r in range(period) if r%m==a and r%4==rail]
                        got=sum(count_ap(lo,hi,period,r) for r in residues)
                        ref=sum(x%m==a and x%4==rail for x in range(lo,hi+1))
                        assert got==ref
                        wrong_untyped+=count_ap(lo,hi,m,a)!=ref
                        wrong_half+=count_ap(lo,hi,m,a)//2!=ref
                        cos+=1
    assert 11%30==41%30 and 11%4!=41%4
    anchor_rows=[]
    A=1;last=None
    for N in range(2,12):
        A=prod(range(1,N+1));head=[p for p in ps if p<=N];W=prod(head);gamma=A//W
        U=[a for a in range(W) if all(a%p for p in head)]
        assert A==gamma*W
        # Each j yields the same congruence; test representative j and universally clear algebra below.
        for a in U:
            for j in [0,1,2,gamma-1,gamma,power(10,24)+1]:
                assert ((a+j*W)*(a+j*W)-a*a)%(4*W)==0;scale+=1
        assert ((1+2*W)*(1+2*W)-1)%(8*W)!=0
        assert 4*((1+W)**2-1)-((1+2*W)**2-1)==4*W
        for p in head:
            if p>2 and gamma%p==0:assert ((1+W)*(1+W)-1)%(p*W)!=0
        # Full lift on bounded blocks; no enormous factorial traversal.
        if A<=100000:
            UA={j*W+a for j in range(gamma) for a in U};assert len(UA)==len(U)*gamma
            assert UA=={x for x in range(A) if all(x%p for p in head)}
        Hs=[(0,-E) for E in [2,6,30,120,518400]]+[(0,2,4),(0,6,12,18),(0,30,60,90,120),(1,3,7,13,31)]
        for H in Hs:
            K=prod(p-len({h%p for h in H}) for p in head)
            assert K==sum(all((a+h)%p for h in H for p in head) for a in range(W))
            if A<=100000:assert gamma*K==sum(all((a+h)%p for h in H for p in head) for a in range(A))
            overlap+=1
        q=next(p for p in ps if p>N)
        for a in U[:20]:
            for c in sorted({0,gamma-1,gamma//2}):
                t=invmod(gamma,q)*(-a*invmod(W,q)-c)%q
                assert (t*A+c*W+a)%q==0 and (gamma*t+c)%q==(-a*invmod(W,q))%q
                aff+=1
        if N in ps:
            if last:
                pp,gg=last;assert gamma==gg*prod(range(pp+1,N))
            last=N,gamma
        anchor_rows.append({'N':N,'W':W,'A':A,'gamma':gamma,'unit_count':len(U)})
    locks=0
    for B in range(4,41):
        for N in [2*B,2*B+1,3*B]:
            head=[p for p in ps if p<=N];W=prod(head);A=prod(range(1,N+1));Ap=prod(power(p,1+max(vp(x,p) for x in range(1,B+1))) for p in head)
            assert (4*W)%W==0 and Ap%(4*W)==0 and A%Ap==0;locks+=1
            for p in head:
                for h in range(1,B+1):assert vp(A+h,p)==vp(h,p)
    assert 24%72 and 30+1==31 and 120+1==11*11
    assert vp(34,2)==1 and vp(124,2)==2
    # Corrected sharpness: maximal *universal integer multiplier*, not necessarily a factorial divisor.
    return {'cayley_pairs':count,'valuation_source_checks':valcount,'directional_recurrences':directions,'legendre_strips':strip,'qr_checks':qr,'unguarded_qr_failures':qr_out,'typed_affine_cases':cos,'untyped_wrong':wrong_untyped,'naive_half_wrong':wrong_half,'cosmic_checks':cosmic,'square_checks':scale,'overlap_cases':overlap,'affine_clock_cases':aff,'anchor_chain_cases':locks,'anchors':anchor_rows,'negative_controls':{'mod25_spurious_root':10,'power_qr':[63,8,7,7,9,0],'prime_void':[31,121],'mod30_chiral':[11,41],'Astar_4_4':72,'factorial_4':24,'marked_175_245':[fact(175,ps),fact(245,ps)]}}

def gram(ps):
    results=[]
    for p in [2,3,5,7]:
        for v in [0,1,3,7,12]:
            E=power(p,v)*(p+1); S=sorted({1,2,3,4,7,11,13,p,p*p, power(p,3),E-1,E-2,E-p,E-power(p,2),-p,-1}-{0,E})
            # Deliberately asymmetric, signed positive and negative coordinates.
            for D in [8,32,128,512]:
                C=[sum(x%power(p,k)==0 for x in S) for k in range(D+1)]
                CR=[sum((E-x)%power(p,k)==0 for x in S) for k in range(D+1)]
                L=[p*C[k+1]-C[k] for k in range(D)];R=[p*CR[k+1]-CR[k] for k in range(D)]
                x=[(k*13+v)%19-9 for k in range(D)]
                # Exact native band outer-product oracle (direct physical sum), separate from 6-branch oracle.
                def coeff(k):return p-1 if k<v else -1 if k==v else 0
                def entry(k,l):
                    if k>v:return L[k]*coeff(l)
                    if l>v:return coeff(k)*R[l]
                    if k==l:return -C[k]-L[k]-R[k] if k==v else (p-1)*C[k]+(p-2)*L[k]
                    return (p-1)*(R[l] if k<l else L[k])
                prefix=[0]
                for z in x:prefix.append(prefix[-1]+z)
                lim=min(v,D-1); suff=[0]*(D+1)
                for k in range(D-1,-1,-1):suff[k]=suff[k+1]+R[k]*x[k]
                tail=suff[min(v+1,D)];weighted=(p-1)*prefix[min(v,D)]-(x[v] if v<D else 0)
                y=[]
                for k in range(D):
                    if k>v:y.append(L[k]*weighted)
                    else:y.append((p-1)*L[k]*prefix[k]+entry(k,k)*x[k]+(p-1)*(suff[k+1]-tail)+coeff(k)*tail)
                naive=[sum(entry(k,l)*x[l] for l in range(D)) for k in range(D)]
                direct=[]
                for n in S:
                    a,b=vp(n,p),vp(E-n,p)
                    # The vector has constant -1-free sparsity: band = p-1 below valuation, -1 at valuation.
                    dot=(p-1)*prefix[min(b,D)]-(x[b] if b<D else 0)
                    direct.append((a,dot))
                assert y==naive==[sum(((p-1) if k<a else -1 if k==a else 0)*z for a,z in direct) for k in range(D)]
                # Count arithmetic operations of matvec only, inputs C,L,R precomputed. Conservative upper count.
                results.append({'p':p,'v':v,'D':D,'carrier':len(S),'linear_ops_upper':18*D+16,'dense_ops_lower':D*(2*D-1),'checksum':sum(y)})
    return results

def char(D,p):
    if p==2:return 1 if (-D)%8 in [1,7] else -1 if (-D)%8 in [3,5] else 0
    a=(-D)%p
    if a==0:return 0
    return 1 if euler(a,p)==1 else -1

def euler(a,p):
    r=1;k=(p-1)//2
    while k:
        if k%2:r=r*a%p
        a=a*a%p;k//=2
    return r

def cmul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def csum(a):
    x=y=0
    for u,v in a:x+=u;y+=v
    return x,y

def dilation(ps):
    rows=[]
    f=[{}]+[fact(n,ps) for n in range(1,2401)]
    for D in [4,3,7,11,23]:
        weights=[(0,0)]
        for n in range(1,len(f)):
            chi=prod(power(char(D,p),e) for p,e in f[n].items());om=sum(f[n].values())%4
            weights.append([(chi,0),(0,chi),(-chi,0),(0,-chi)][om])
        for k in range(2,6):
            for X in [64,210,1200,2400]:
                F=csum(weights[1:X+1]);G=csum(weights[n] for n in range(1,X+1) if all(e<k for e in f[n].values()))
                ds=[(d,power(d,k)) for d in range(1,root(X)+1) if power(d,k)<=X]
                forward=csum(cmul(weights[dk],csum(weights[n] for n in range(1,X//dk+1) if all(e<k for e in f[n].values()))) for d,dk in ds)
                inverse=csum(cmul((0 if any(e>1 for e in f[d].values()) else (-1 if len(f[d])%2 else 1),0),cmul(weights[dk],csum(weights[1:X//dk+1]))) for d,dk in ds)
                assert F==forward and G==inverse
                rows.append({'D':D,'k':k,'X':X,'F':F,'G':G})
    return rows

def owner_rows(E,a,b,head,ps,cuts):
    """Raw proper-owner row q on arm n=q*u; arithmetic progression masks only.
    Physical clip and square onset; q prior cofactor horizon; opposite prefix clip.
    No q*u address materialization, no global destination mask, no primality oracle.
    """
    tables={p:invtable(p) for p in ps if p<=max(cuts)}
    result={}; ops=collections.Counter()
    for arm,lo,hi in [('L',a,b),('U',E-b,E-a)]:
        rows=[]
        for q in ps:
            if q<=head[-1]:continue
            if q*q>hi:break
            l=max(q,ceildiv(lo,q));h=hi//q
            if l>h:continue
            base=(1<<(h-l+1))-1;ops['source_rows']+=1;ops['raw_cofactor_slots']+=h-l+1
            lim=min(q-1,root(hi//q));
            # Head exact source absorption on both arms.
            for p in head:
                base &= ~mask(l,h,p,0)
                base &= ~mask(l,h,p,E*tables[p][q%p]%p)
                ops['head_masks']+=2
                if not base:break
            if not base:continue
            for p in ps:
                if p<=head[-1]:continue
                if p>lim:break
                base &= ~mask(l,h,p,0);ops['prior_owner_masks']+=1
                if not base:break
            if not base:continue
            n=base.bit_count();cur=base;counts=[];idx=0
            for p in ps:
                if p<=head[-1]:continue
                while idx<len(cuts) and p>cuts[idx]:counts.append(cur.bit_count());idx+=1
                if idx==len(cuts):break
                if cur:
                    # E-q*u>=p^2; opposite source p=q may be coincident on all u.
                    top=min(h,(E-p*p)//q)
                    if top>=l:
                        if p==q:
                            if E%p==0:cur &= ~((1<<(top-l+1))-1)
                        else:cur &= ~mask(l,h,p,E*tables[p][q%p]%p,clip_b=top)
                        ops['opposite_prefix_masks']+=1
            while len(counts)<len(cuts):counts.append(cur.bit_count())
            rows.append((q,n,counts))
        result[arm]=rows
    return result,dict(ops)

def advance_bilat(E,a,b,head,ps,cuts):
    R=head_count(a,b,head,E); rows,ops=owner_rows(E,a,b,head,ps,cuts)
    grid=[]
    for i,cL in enumerate(cuts):
        for j,cU in enumerate(cuts):
            F=R-sum(n for q,n,c in rows['L'] if q<=cL)-sum(c[i] for q,n,c in rows['U'] if q<=cU)
            L=sum(c[j] for q,n,c in rows['L'] if q>cL)
            U=sum(c[i] for q,n,c in rows['U'] if q>cU)
            F2=R-sum(n for q,n,c in rows['U'] if q<=cU)-sum(c[j] for q,n,c in rows['L'] if q<=cL)
            assert F==F2 and F>=max(L,U)
            grid.append({'cL':cL,'cU':cU,'F':F,'L_tail':L,'U_tail':U,'floor':F-L-U,'strictly_sub_sqrtU':cL*cL<b})
    # Exact row local asymmetric promotions: replace each opposite prefix count by later cutoff.
    # Must debit added prefix loss from F, so report the source-local alternative separately, not free credit.
    return {'E':E,'clip':[a,b],'R':R,'cuts':cuts,'rows':rows,'grid':grid,'ops':ops,'head_period':prod(head),'K_W':prod(p-len({0,E%p}) for p in head),'target_label_queries':0}

def post_bilat(data,head,ps):
    E=data['E'];a,b=data['clip']; cuts=data['cuts']; labels=[]
    for n in range(a,b+1):
        if any(n%p==0 or (E-n)%p==0 for p in head):continue
        left=fact(n,ps);right=fact(E-n,ps)
        l=min(left);u=min(right); labels.append((n,0 if l==n else l,0 if u==E-n else u))
    assert len(labels)==data['R']
    pa=sum(l==u==0 for _,l,u in labels); owner_matches=0
    for g in data['grid']:
        cL,cU=g['cL'],g['cU'];F=[(l,u) for _,l,u in labels if not(0<l<=cL or 0<u<=cU)]
        L=sum(l>cL for l,u in F);U=sum(u>cU for l,u in F)
        assert (len(F),L,U)==(g['F'],g['L_tail'],g['U_tail']) and g['floor']<=pa
        owner_matches+=1
    return {'PA_PA':pa,'R':len(labels),'grid_exact_matches':owner_matches,'post_open_label_queries':2*len(labels)}

def main():
    inputs=[(power(10,10),510511,600599,[59,97,137,173,251,499]),(power(10,9),1021021,1201199,[59,97,137,173,251,499,769,997])]
    ps=bank(root(max(E-a for E,a,b,cuts in inputs)))
    alg=algebra(ps);dump('W1_ALGEBRA.json',alg)
    gr=gram(ps);dump('W2_GRAM.json',gr)
    di=dilation(ps);dump('W2_DILATION.json',di)
    head=[p for p in ps if p<=17]
    data=[advance_bilat(E,a,b,head,ps,cuts) for E,a,b,cuts in inputs]
    from extensions import live_credit, historical_anchor, raw_graph_symbolic, post_faces
    live=[live_credit(d,head,ps) for d in data]
    graph=[raw_graph_symbolic(d,head,ps) for d in data]
    hist_anchor=historical_anchor(ps)
    dump('W3_LIVE_CREDIT.json',live);dump('W3_SYMBOLIC_CORE.json',graph);dump('W3_HISTORICAL_ANCHOR.json',hist_anchor)
    dump('W3_PROSPECTIVE.json',data)
    receipt_hash=hashlib.sha256((ROOT/'W3_PROSPECTIVE.json').read_bytes()).hexdigest()
    post=[post_bilat(d,head,ps) for d in data]
    assert receipt_hash==hashlib.sha256((ROOT/'W3_PROSPECTIVE.json').read_bytes()).hexdigest()
    for l,p in zip(live,post): assert l['extensions'][-1]['floor']==p['PA_PA']
    hist=[post_faces(*t,ps) for t in [(518400,30031,50031,13),(250000000,510511,520511,17),(1000000000,510511,520511,17)]]
    opened=[post_faces(d['E'],*d['clip'],17,ps,g) for d,g in zip(data,graph)]
    dump('W3_POST_OPEN.json',{'forecast_sha256':receipt_hash,'post':post,'historical_graphs':hist,'core_mask_assisted':opened})
    from g8 import run as g8_run
    from erh import run as erh_run
    from macro import WINDOWS, prospective as macro_run, post as macro_post
    from independent_sets import run as set_run
    from spectral_receivers import run as spectral_run
    dump('SKILL_G8_FULL_GATE.json',g8_run())
    dump('W3_ERH_PRINCIPAL.json',erh_run(ps))
    mps=bank(root(max(t[2] for t in WINDOWS)))
    mm=macro_run(mps);dump('W1_MACRO_PROSPECTIVE.json',mm)
    mh=hashlib.sha256((ROOT/'W1_MACRO_PROSPECTIVE.json').read_bytes()).hexdigest()
    dump('W1_MACRO_POST_OPEN.json',macro_post(mm,mps));assert mh==hashlib.sha256((ROOT/'W1_MACRO_PROSPECTIVE.json').read_bytes()).hexdigest()
    dump('INDEPENDENT_SET_RECONSTRUCTION.json',set_run())
    dump('W2_SPECTRAL_RECEIVERS.json',spectral_run())
    from mission_receipt import run as receipt_run
    receipt_run()
    print('algebra',alg['cayley_pairs'],'gram',len(gr),'dilation',len(di));print('bilateral',[(d['E'],d['R'],p['PA_PA'],max(g['floor'] for g in d['grid'] if g['strictly_sub_sqrtU'] and g['L_tail']>0)) for d,p in zip(data,post)])

if __name__=='__main__':main()
