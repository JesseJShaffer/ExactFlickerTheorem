"""Integer/rational receiver, with retained factor-coordinate supports."""
from native import *
from count_only_probe import count_only
from math import factorial,prod
from hashlib import sha256
PLAN=json.loads((ROOT/'FORECAST_PLAN.json').read_text())
assert sha256((ROOT/'FORECAST_PLAN.json').read_bytes()).hexdigest()==(ROOT/'FORECAST_COMMITMENTS.txt').read_text().split()[0]
def clip_factor(a,U,d):return ceildiv(a,d),U//d
def first_root(n,k):
    t=root(n,k);return t+int(t**k<n)
def head_clear(x,head):return all(x%p for p in head)
class Wheel:
    def __init__(self,head):
        self.head=tuple(head);W=1;R=[0]
        for p in self.head:
            R=[j*W+r for j in range(p) for r in R if (j*W+r)%p];W*=p
        self.W=W;self.R=tuple(sorted(R))
    def prefix(self,x):
        if x<1:return 0
        q,r=divmod(x,self.W);return q*len(self.R)+bisect_right(self.R,r)-int(0 in self.R)
    def count(self,l,h):return self.prefix(h)-self.prefix(l-1) if h>=l else 0
    def max_interval(self,n):
        if n<=0:return 0
        q,r=divmod(n,self.W);return q*len(self.R)+min(r,len(self.R))
def mask_raw(lo,hi,head):
    if hi<lo:return bytearray()
    m=bytearray(b'\x01')*(hi-lo+1)
    for p in head:
        first=(-lo)%p
        if first<len(m):m[first::p]=bytes(1+(len(m)-1-first)//p)
    return m
def pair_support(A,p,k,u,a,U):
    d=p**k;n=decode(A,qrmul(A,grid(A,d),grid(A,u)))
    assert a<=n<=U and witness(A,n,d)[2:]==(u,0)
    return n

def factorial_controls():
    rows=[];pbank=prime_bank(max(PLAN['factorial_N']))
    for N in PLAN['factorial_N']:
        A=factorial(N);head=tuple(p for p in pbank if p<=N);K=prod(range(N//2+1,N+1));W=prod(head)
        for kind,B in {'factorial':A,'korial':K,'primorial':W,'squareorial':W*W,'cuborial':W**3}.items():
            if B<=PLAN['offsets']:continue
            locks=carry=uninc=checks=gridchecks=0
            for p in head:
                h=depth(p,B)
                if h==0:uninc+=1;continue
                for r in range(1,PLAN['offsets']+1):
                    e=depth(p,r)
                    for t in (1,3):
                        for sign in (-1,1):
                            x=t*B+sign*r
                            if e<h:pred=e;locks+=1
                            else:pred=h+depth(p,t*(B//p**h)+sign*(r//p**h));carry+=1
                            assert pred==depth(p,x);checks+=1
                            if r%31==0:
                                assert decode(B,grid(B,x))==x and witness(B,x,p**pred)[3]==0;gridchecks+=1
            rows.append({'N':N,'anchor_kind':kind,'anchor_digits':len(str(B)),'head_sources':len(head),'unincorporated':uninc,'locks':locks,'boundary_carries':carry,'depth_checks':checks,'grid_sample_checks':gridchecks,'lock_fraction':rat(locks,checks)})
        print('factorial',N,[(x['anchor_kind'],x['locks'],x['boundary_carries']) for x in rows if x['N']==N],flush=True)
    periodic=[]
    for p in prime_bank(13):
        M=prod(q for q in prime_bank(p) if q<p);W0=Wheel(q for q in prime_bank(p) if q<p);W1=Wheel(prime_bank(p))
        for k in range(1,7):
            for t in (0,1,10**12,10**24):
                W=p**(k+1)*M;a=t*W+1;U=(t+1)*W
                c1=W0.count(*clip_factor(a,U,p));ck=W0.count(*clip_factor(a,U,p**k));ce=W1.count(*clip_factor(a,U,p**k))
                assert c1==p**(k-1)*ck and ce==len(W1.R) and ck==p*len(W0.R)
                periodic.append((p,k,t,c1,ck,ce))
    return {'anchor_rows':rows,'complete_period_checks':len(periodic),'periodic':periodic}

def repeated_counts(A,a,U,q0,head):
    assert U<q0**4 and a>=2
    pmax=root(U//q0);umax=U//q0**2
    assert pmax<q0**2 and umax<q0**2
    ps=mask_raw(q0,pmax,head);us=mask_raw(q0,umax,head)
    Q=C=pc=repL=repG=0;rows=[]
    for i,f in enumerate(ps):
        if not f:continue
        p=q0+i;pc+=1;lo,hi=clip_factor(a,U,p*p);lo=max(lo,q0)
        if lo>hi:continue
        c=sum(us[lo-q0:hi-q0+1]);cube=int(lo<=p<=hi);assert cube<=c
        if c:
            low=sum(us[lo-q0:min(hi,p-1)-q0+1]) if lo<=min(hi,p-1) else 0;high=c-low-cube;assert high>=0
            rows.append({'p_grid':grid(A,p),'cofactor_interval':[lo,hi],'cofactor_lo_grid':grid(A,lo),'cofactor_hi_grid':grid(A,hi),'Q':c-cube,'C':cube,'repeat_LPF':high,'repeat_GPF':low})
            Q+=c-cube;C+=cube;repL+=high;repG+=low
    lo=max(q0,first_root(a,2));hi=root(U);assert hi<q0*q0
    sq=sum(mask_raw(lo,hi,head))
    return {'Q':Q,'C':C,'SQ':sq,'repeated_LPF':repL,'repeated_GPF':repG,'base_candidates_screened':len(ps),'cofactor_prefix_width':len(us),'live_base_count':pc,'clipped_nonempty_fibers':rows,'target_label_queries':0,'destination_products_generated':0,'tail_prime_bank_queries':0}

def open_repeated(A,a,U,q0,head,bank):
    R=head_mask(A,a,U,head);Q=set();C=set();SQ=set();owners=Counter();RSC=0
    # In open square shells pure squares absent; stop at mixed birth cutoff.
    assert first_root(a,2)>root(U)
    for p in bank:
        if p<q0:continue
        if p*p*q0>U:break
        for n in R.phase(p*p,0).values():
            assert n not in Q|C|SQ
            u=n//(p*p);assert pair_support(A,p,2,u,a,U)==n and u>=q0
            fs=tuple(sorted(((p,3),) if u==p else ((p,2),(u,1))));r=record(A,n,fs)
            assert r[3][-1]==p and r[3][-2]*p*p==n
            if u==p:C.add(n)
            else:Q.add(n);owners['LPF' if p<u else 'GPF']+=1
            RSC+=1
    return R,{'Q':len(Q),'C':len(C),'SQ':len(SQ),'repeated_LPF':owners['LPF'],'repeated_GPF':owners['GPF'],'RSC_roundtrips':RSC}

def pronic_tests():
    rows=[]
    for N in PLAN['pronic_N']:
        a,U,L=geom(N);q0=L+1;A=840;head=prime_bank(L)
        rep=repeated_counts(A,a,U,q0,head)
        R=head_mask(A,a,U,head);r={'N':N,'a':a,'U':U,'L':L,'R':R.count(),'q0':q0,'repeated':rep}
        if N in PLAN['full_arc_N']:
            raw=count_only(N,R,q0,head,L);M1=raw['uncapped'];assert N<q0*q0 and M1>=rep['Q']
            cap=min(R.count(),M1-rep['Q']);floor=R.count()-cap
            old=count_only(N,R,q0,head,max(7,root(N)//2));r['advance']={'previous_head_only_cap':old['cap'],'full_head_incidence_cap':M1,'Q_credit':rep['Q'],'cap':cap,'floor':floor,'positive_strips':raw['stats'].get('positive_cells',0),'singleton_strips':raw['stats'].get('singleton_cells',0),'destination_label_queries':0,'tail_source_queries':0,'support':raw['support']}
        # Open source bank only after forecast.
        bank=prime_bank(N if N in PLAN['full_arc_N'] else root(U//q0))
        _,chk=open_repeated(A,a,U,q0,head,bank)
        for k in ('Q','C','SQ','repeated_LPF','repeated_GPF'):assert rep[k]==chk[k]
        r['post_open_repeat']=chk
        if N in PLAN['full_arc_N']:
            truth,src=exact_on_mask(R,bank);Q=sum(row[3][8]==3 and len(row[2])==2 for row in truth.values());T=sum(row[3][8]==3 and len(row[2])==3 for row in truth.values());P=sum(row[4]=='P_A' for row in truth.values());m1=sum(map(len,src.values()))
            assert m1==M1 and Q==rep['Q'] and R.count()-m1+Q+2*T==P and P>=floor
            r['post_open_total']={'M1':m1,'Q':Q,'T':T,'PA':P,'A_miss':R.count()-P,'RSC_rows':len(truth)}
        rows.append(r);print('pronic',N,R.count(),rep['Q'],rep['C'],r.get('advance',{}).get('floor'),r.get('post_open_total',{}).get('PA'),flush=True)
    return rows

# Each rectangle retains source and cofactor grid intervals. No destination
# enumeration; min of the two directional incidence caps is sound.
def relaxed_power_cap(A,a,U,q0,z,k,wheel,lpfo=False):
    z=max(z,q0-1);lo=z+1;hi=root(U//q0,k)
    if lpfo:hi=min(hi,root(U,k+1))
    boxes=[];total=0;l=lo
    while l<=hi:
        h=min(hi,2*l-1);ul=max(q0,ceildiv(a,h**k));uh=U//l**k
        if lpfo:ul=max(ul,l)
        if ul<=uh:
            pc=wheel.count(l,h);uc=wheel.count(ul,uh)
            b1=pc*wheel.max_interval((U-a)//l**k+1)
            gap=ul*((l+1)**k-l**k);b2=uc*wheel.max_interval((U-a)//gap+1)
            b=min(b1,b2,pc*uc);total+=b
            boxes.append({'p_lo_grid':grid(A,l),'p_hi_grid':grid(A,h),'u_lo_grid':grid(A,ul),'u_hi_grid':grid(A,uh),'base_count':pc,'cofactor_count':uc,'base_side_cap':b1,'quotient_side_cap':b2,'cap':b})
        l=h+1
    pl=max(lo,first_root(a,k));ph=root(U,k);pure=wheel.count(pl,ph)
    if k%2==0 and first_root(a,2)>root(U):pure=0
    return {'mixed_cap':total,'pure_cap':pure,'cap':total+pure,'boxes':boxes,'pure_base_interval':[pl,ph]}

def scale_tests():
    rows=[];w=Wheel(prime_bank(11));A=4*w.W
    for N in PLAN['symbolic_N']:
        for frame in ('square','pronic'):
            if frame=='square':a=N*N+1;U=N*N+2*N
            else:a,U,_=geom(N)
            q0=4*root(N)+2;assert U<q0**4;L=U-a+1
            for cut in (q0-1,root(U,3),root(U**2,5),root(U//q0)):
                for k in PLAN['depths']:
                    b=relaxed_power_cap(A,a,U,q0,cut,k,w);bo=relaxed_power_cap(A,a,U,q0,cut,k,w,True)
                    z=max(cut,q0-1);ratcap=Fraction(U,(k-1)*z**(k-1))
                    rows.append({'N':N,'frame':frame,'a':a,'U':U,'L':L,'q0':q0,'source_cut':z,'depth':k,'full_prefix_rational_cap':rat(ratcap),'clipped_cap':min(L,int(ratcap),b['cap']),'all_source':b,'lpf_only':bo,'scope':'conditional on complete head clearance; subwheel only used in relaxation'})
    checks=0
    for a,U,q0 in [(101,120,5),(500,624,5),(1001,2400,7),(10000,10200,13),(1,2000,5),(5,100,3)]:
        w0=Wheel(prime_bank(q0-1))
        for k in (2,3,4,5):
            for z in (q0-1,q0,2*q0):
                for lpfo in (False,True):
                    b=relaxed_power_cap(24,a,U,q0,z,k,w0,lpfo);actual=0
                    for p in range(max(q0,z+1),root(U,k)+1):
                        if not head_clear(p,w0.head):continue
                        for u in range(max(1,ceildiv(a,p**k)),U//p**k+1):
                            if u!=1 and (u<q0 or lpfo and u<p):continue
                            if head_clear(u,w0.head):pair_support(24,p,k,u,a,U);actual+=1
                    assert actual<=b['cap'];checks+=1
    return {'rows':rows,'independent_rectangle_checks':checks,'subwheel':w.W}

def logsmall(x):
    x=Fraction(x);assert 1<=x<=2;u=(x-1)/(x+1);lo=2*(u+u**3/3+u**5/5);hi=lo+2*u**7/(7*(1-u*u));return lo,hi

def logbounds(n):
    t=n.bit_length()-1;r=Fraction(n,2**t);a,b=logsmall(2);c,d=logsmall(r);return t*a+c,t*b+d

def log_and_power_tests():
    checks=0;maxrel=Fraction(0);examples=[]
    for n in [1,2,3,7,10,97,10**9,10**24, factorial(100),factorial(1000)]:
        lo,hi=logbounds(n)
        for k in (1,2,3,4,7):
            a,b=logbounds(n**k);assert max(a,k*lo)<=min(b,k*hi);checks+=1
        if lo:maxrel=max(maxrel,(hi-lo)/lo)
        den=1<<60;examples.append({'n_bits':n.bit_length(),'log_ticks':[int(lo*den),ceildiv((hi*den).numerator,(hi*den).denominator)],'scale':den})
    absorbers=0
    for p in prime_bank(97):
        for e in range(1,13):
            for k in range(2,9):
                t,r=divmod(e,k);x=p**e;A=p**r;B=p**t
                assert pair_support(840,B,k,A,x,x)==x and r<k;absorbers+=1
    return {'log_scaling_checks':checks,'maximum_relative_interval_width_ticks':ceildiv((maxrel*10**9).numerator,(maxrel*10**9).denominator),'relative_scale':10**9,'examples':examples,'generalized_power_absorber_checks':absorbers}

def character(D,p):
    if p==2:return 0 if D%2==0 else (1 if D%8 in (1,7) else -1)
    a=(-D)%p
    if not a:return 0
    t=pow(a,(p-1)//2,p);assert t in (1,p-1);return 1 if t==1 else -1

def weighted_tests():
    U=PLAN['weighted_U'];bank=prime_bank(U);records=[() for _ in range(U+1)];gpf=[0]*(U+1);gpf[1]=1
    for p in bank:
        pe=p;e=1
        while pe<=U:
            for m in range(1,U//pe+1):
                if 0<gpf[m]<p:
                    n=pair_support(840,p,e,m,1,U);assert not gpf[n];gpf[n]=p;records[n]=records[m]+((p,e),)
            pe*=p;e+=1
    assert all(gpf[1:]);rows=[];S=1<<60
    for D in PLAN['conductors']:
        ch={p:character(D,p) for p in bank};P=[0]*(U+1);O=[0]*(U+1)
        for n in range(1,U+1):
            fs=records[n];P[n]=prod((1+ch[p] if e==1 else 2 if ch[p]==1 else 0) for p,e in fs);O[n]=prod(sum(ch[p]**j for j in range(e+1)) for p,e in fs)
        recon=[0]*(U+1)
        for d in range(1,root(U)+1):
            for m in range(1,U//(d*d)+1):recon[m*d*d]+=P[m]
        assert recon==O
        for z in PLAN['weighted_z']:
            h=[0]*(U+1)
            for d in range(1,root(U)+1):
                if gpf[d]>z:continue
                for m in range(1,U//(d*d)+1):h[m*d*d]+=P[m]
            debit=[O[n]-h[n] for n in range(U+1)];assert all(t>=0 for t in debit)
            upper=[0]*(U+1)
            for p in bank:
                if p<=z:continue
                if p*p>U:break
                for m in range(1,U//(p*p)+1):upper[m*p*p]+=O[m]
            assert all(a<=b for a,b in zip(debit,upper))
            for s in PLAN['weighted_s']:
                for a in (1,U//2+1):
                    low=sum(S*debit[n]//n**s for n in range(a,U+1));high=sum(ceildiv(S*debit[n],n**s) for n in range(a,U+1));cap=sum(ceildiv(S*upper[n],n**s) for n in range(a,U+1))
                    allmass_hi=sum(ceildiv(S*O[n],n**s) for n in range(1,U+1));global_hi=ceildiv(allmass_hi,(2*s-1)*z**(2*s-1))
                    assert low<=high<=cap and low<=global_hi
                    rows.append({'D':D,'z':z,'s':s,'a':a,'U':U,'scale':S,'debit_ticks':[low,high],'quotient_union_cap_ticks':cap,'global_telescoping_cap_ticks':global_hi,'min_cap_ticks':min(cap,global_hi),'positive_tail_rows':sum(d>0 for d in debit[a:]),'scope':'finite weighted square-attachment contribution; not ERH margin'})
        print('weighted',D,flush=True)
    return {'rows':rows,'coefficients_reconstructed':U*len(PLAN['conductors']),'native_GPF_records':U,'directed_scale':S}

if __name__=='__main__':
    save('factorial',factorial_controls());save('pronic',pronic_tests());save('scale',scale_tests());save('log_power',log_and_power_tests());save('weighted',weighted_tests())
