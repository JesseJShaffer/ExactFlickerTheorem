"""Coordinate and valuation controls, with independent integer membership checks."""
from native import *

def direct_factor(n):
    fs=[];d=2
    while d*d<=n:
        e=0
        while n%d==0:n//=d;e+=1
        if e:fs.append((d,e))
        d+=1
    if n>1:fs.append((n,1))
    return tuple(fs)

def gram(p,S,K=5,E=None):
    # Unit positional masks at every depth, both arms on same lower coordinate.
    L=[S.phase(p**k,0) for k in range(K+2)]
    U=L if E is None else [S.phase(p**k,E) for k in range(K+2)]
    C=[x.count() for x in L];D=[p*C[k+1]-C[k] for k in range(K+1)]
    CU=[x.count() for x in U];DU=[p*CU[k+1]-CU[k] for k in range(K+1)]
    def j(i,k):
        if E is None:return C[max(i,k)]
        z=0 if E%(p**min(i,k)) else (C[i] if i>=k else CU[k])
        assert z==L[i].had(U[k]).count();return z
    G=[];GB=[]
    for k in range(K+1):
        row=[];br=[]
        for l in range(K+1):
            z=(p-1)*D[max(k,l)] if k!=l else (p-1)*C[k]+(p-2)*D[k]
            # Independent check via exact-depth masks, no target factor queries.
            g=p*p*L[k+1].had(L[l+1]).count()-p*L[k+1].had(L[l]).count()-p*L[k].had(L[l+1]).count()+L[k].had(L[l]).count()
            assert g==z;row.append(z)
            v=p*p*j(k+1,l+1)-p*j(k+1,l)-p*j(k,l+1)+j(k,l)
            br.append(v)
        G.append(row);GB.append(br)
    for m in range(1,(K+2)//2+1):
        if 2*m-1>=len(C):continue
        even=sum(C[2*i]-C[2*i+1] for i in range(1,m));assert (p+1)*even==C[1]-C[2*m-1]+sum(D[2*i+1]-D[2*i+2] for i in range(m-1))
    return C,D,G,GB,CU,DU

def rough(x,head):return all(x%p for p in head)

def run_controls(bank):
    checks=Counter();examples=[];W=1;F=1
    for p in bank[:5]:W*=p
    for i in range(1,12):F*=i
    anchors=(6,24,W,4*W,F,W**2,W**3)
    for A in anchors:
        for x in range(1,513):
            fs=direct_factor(x);row=record(A,x,fs);assert fs==factor(x,bank)
            assert decode(A,reflect(A,2*x+1,x))==x+1
            assert grid(4*A,x)==shear(x,4,A)
            checks['grid_rsc_reflection']+=1
            for d in (2,3,5,7,11):
                t,r,u,v=witness(A,x,d);assert v==x%d
                checks['witness']+=1
        for x in (175,245):
            a=record(A,x,direct_factor(x));
            if A==24:examples.append(a)
    assert examples[0][1]==(7,7) and examples[0][-1]==-1 and examples[1][1]==(10,5) and examples[1][-1]==1
    complete=[];masked=[];B=1
    for j,p in enumerate(bank[:5]):
        head=bank[:j];phi=1
        for q in head:phi*=q-1
        for m in (1,2,3):
            W=B*p**(2*m)
            # For larger prime-power periods use exact whole-cycle count,
            # not a full materialized grid. For small periods compare directly.
            C=[p**(2*m-k)*phi for k in range(1,2*m+1)]
            E=sum(C[2*i-1]-C[2*i] for i in range(1,m));I=E+C[-1]
            assert (p+1)*E+p*phi==C[0] and (p+1)*I==C[0]+phi
            for k in range(1,2*m+1):assert p**(k-1)*C[k-1]==C[0]
            if W<=100000:
                S=Mask.full(24,1,W)
                for q in head:S=S.diff(S.phase(q,0))
                # Complete p-rough cofactor parent, NOT LPF mask for k=0.
                c,d,g,_,_,_=gram(p,S,2*m-1)
                assert c[1:2*m+1]==C and all(d[k]==0 for k in range(2*m))
                checks['complete_wave_direct']+=1
            complete.append({'p':p,'m':m,'period':W,'C1':C[0],'strict':E,'inclusive':I,'phi_pre':phi})
            checks['complete_wave_parity']+=1
        for k in range(1,5):
            W=B*p**(k+1);assert (p-1)*phi==phi*(p-1)
            if W<=100000:
                S=Mask.full(24,W+1,2*W)
                for q in head:S=S.diff(S.phase(q,0))
                assert S.phase(p**k,0).diff(S.phase(p**(k+1),0)).count()==(p-1)*phi
                checks['exact_shell_period']+=1
            h=4*W
            for x in range(1,201):
                raw=lambda n:int(rough(n,head) and n%(p**k)==0 and n%(p**(k+1))!=0)
                owner=lambda n:raw(n)*int(n>=p*p)
                assert owner(x+h)-owner(x)==raw(x)*int(x<p*p<=x+h)
                raw1=lambda n:int(rough(n,head) and n%p==0)
                own1=lambda n:raw1(n)*int(n>=p*p)
                assert own1(x+4*p*B)-own1(x)==raw1(x)*int(x<p*p<=x+4*p*B)
                checks['newton_shell']+=1
        B*=p
    # Signed, clipped, LPF, and chiral masks. Preserve all physical addresses.
    for a,U,E in [(-17,179,240),(1,624,730),(100,301,410),(997,1401,3000)]+[(geom(N)[0],geom(N)[1],2*geom(N)[1]+2) for N in (10000,100000,1000000)]:
        full=Mask.full(24,a,U);Slist=[full,full.phase(4,1),full.phase(4,3)]
        for p in (2,3,5,7,11,19,4003):
            owner=full.phase(p,0)
            for q in bank:
                if q>=p:break
                owner=owner.diff(full.phase(q,0))
            for S in Slist+[owner]:
                C,D,G,GB,CU,DU=gram(p,S,5,E)
                vals=list(S.values())
                ref=[decode(S.A,reflect(S.A,E,x)) for x in vals]
                left=[[band(p,k,x) for x in vals] for k in range(6)]
                right=[[band(p,k,x) for x in ref] for k in range(6)]
                for k in range(6):
                    assert C[k]==sum(pulse(p,k,x) for x in vals)
                    for l in range(6):
                        assert G[k][l]==sum(a*b for a,b in zip(left[k],left[l]))
                        assert GB[k][l]==sum(a*b for a,b in zip(left[k],right[l]))
                        checks['gram_entries']+=2
                masked.append({'a':a,'U':U,'E':E,'p':p,'R':S.count(),'C':C,'Delta':D,'G':G,'bilateral':GB});checks['masked_gram']+=1
    # Exact coefficient recovery with an independent direct factorization.
    S=head_mask(24,5,624,(2,3));rows,ss=exact_on_mask(S,bank);Q=sum(r[3][8]==3 and len(r[2])==2 for r in rows.values());T=sum(r[3][8]==3 and len(r[2])==3 for r in rows.values());M1=sum(map(len,ss.values()));PA=sum(r[4]=='P_A' for r in rows.values());sample={'R':S.count(),'M1':M1,'Q':Q,'T':T,'A_miss':S.count()-PA,'PA':PA};assert sample=={'R':207,'M1':110,'Q':9,'T':3,'A_miss':95,'PA':112}
    for x,r in rows.items():assert r[2]==direct_factor(x);checks['independent_reconstruction']+=1
    for N in range(2,129):
        a=N*N+1;U=N*N+2*N;z=root(U,3);head=tuple(p for p in bank if p<=z);R=head_mask(24,a,U,head);r,ss=exact_on_mask(R,bank)
        for x,row in r.items():
            f=direct_factor(x);h=len(ss[x]);assert f==row[2] and h in (0,1);assert h==int(len(f)==2);assert (row[4]=='P_A')==(h==0);assert sum(p**e for p,e in f)>0
            if h:
                p,q=f[0][0],f[1][0];assert p<=N<q and chi(x)==chi(p)*chi(q)
            checks['legendre_coefficients']+=1;checks['independent_reconstruction']+=1
        checks['legendre_shells']+=1
    # Cofactor count recurrence and exact-depth seed correction.
    for j,p in enumerate(bank[:7]):
        head=bank[:j];pn=bank[j+1];pnn=bank[j+2]
        for U in (p-1,p,p*p-1,p*p,624,2500):
            for a in (1,max(1,U//3)):
                for k in (1,2,3):
                    ph=lambda t:sum(rough(m,head+(p,)) for m in range(1,t+1))
                    old=lambda t:sum(rough(m,head) for m in range(1,t+1))
                    t=U//p**k;assert ph(t)==old(t)-old(t//p)
                    ans=ph(t)-ph((a-1)//p**k)-int(k==1 and a<=p<=U)
                    truth=sum(proper(p,x) and rough(x,head) and depth(p,x)==k for x in range(a,U+1))
                    assert ans==truth;checks['phi_seed']+=1
        for k in range(1,5):
            for r in range(k,6):
                x=p**k*pn**(r-k);f=direct_factor(x);assert f[0]==(p,k) and sum(e for _,e in f)==r;checks['birth']+=1
        assert p*pn*pnn==decode(24,qrmul(24,qrmul(24,grid(24,p),grid(24,pn)),grid(24,pnn)))
    # Exact seam: distinguish full owner period from a partially masked depth clock.
    seams=[]
    for N in (10000,100000,1000000):
        a,U,L=geom(N);q0=nextp(L,bank)
        for p in (19,4003):
            B=1
            # Avoid constructing enormous complete 4003#; p^2 and p=19 full period suffice.
            if p==19:
                for q in bank:
                    if q>p:break
                    B*=q
            raw=Mask.full(24,a,U).phase(p*p,0);R=head_mask(24,a,U,tuple(q for q in bank if q<q0))
            seams.append({'N':N,'L':L,'p':p,'raw_depth_ge2':raw.count(),'head_clear_depth_ge2':raw.had(R).count(),'L_over_p2':rat(L,p*p),'L_over_exact_shell_period':rat(L,p*p*B) if p==19 else None})
    save('controls',{'checks':dict(checks),'examples':examples,'complete':complete,'masked':masked,'rank_linear':sample,'seams':seams,'finite_scope':True})
    print('controls',dict(checks),flush=True)
