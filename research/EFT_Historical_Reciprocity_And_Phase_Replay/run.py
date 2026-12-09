"""Exact integer historical EFT diagnostics. Independent reference opens after forecast.
Local quotient masks have physical slot width; not a strict macro-compression claim.
"""
import json
from pathlib import Path
from functools import lru_cache
from itertools import combinations,product
ROOT=Path(__file__).resolve().parent

def ceil(a,b):return -((-a)//b)
def root(n,k=2):
    lo=0;hi=1<<ceil(max(1,n.bit_length()),k)
    while lo<hi:
        m=(lo+hi+1)//2
        if m**k<=n:lo=m
        else:hi=m-1
    return lo
@lru_cache(None)
def primes(n):
    if n<2:return ()
    a=bytearray(b'\1')*(n+1);a[:2]=b'\0\0'
    for p in range(2,root(n)+1):
        if a[p]:a[p*p:n+1:p]=b'\0'*((n-p*p)//p+1)
    return tuple(i for i in range(2,n+1) if a[i])
def factor(n,bank):
    f=[]
    for p in bank:
        if p*p>n:break
        if n%p==0:
            e=0
            while n%p==0:n//=p;e+=1
            f.append((p,e))
    if n>1:f.append((n,1))
    return f

def chi(n):return (0,1,0,-1)[n%4]
def rail_count(a,b,r,m):return max(0,(b-r)//m-(a-1-r)//m) if a<=b else 0
def bez(a,b):
    x,y=1,0
    while b:
        q,r=divmod(a,b);a,b=b,r;x,y=y,x-q*y
    return a,x

def merge(r,m,s,n):
    g,x=bez(m,n)
    if (s-r)%g:return None
    t=(s-r)//g*x%(n//g);v=m*(n//g)
    return (r+m*t)%v,v

def affine_phase(a,d,r,m):
    g,x=bez(d,m)
    if (r-a)%g:return None
    T=m//g
    return ((r-a)//g*x)%T,T

def typed_count(lo,hi,rails,origin=1,stride=2,extra=None):
    j0=ceil(lo-origin,stride);j1=(hi-origin)//stride
    rr,mm=0,1
    for r,m in rails+([] if extra is None else [extra]):
        ph=affine_phase(origin,stride,r,m)
        if ph is None:return 0
        v=merge(rr,mm,*ph)
        if v is None:return 0
        rr,mm=v
    return rail_count(j0,j1,rr,mm)

def crt_test():
    n=0;untyped_wrong=0;half_wrong=0;chiral_wrong=0;qr=0;examples=[]
    for E in [60,62,100,1048,2012,2014,518400,250000000,1000000000]:
      for a in [3,11,25,max(3,E//4-41)]:
       for b in [min(E//2,a+21),min(E//2,a+120)]:
        if b<a:continue
        for m,k in product([3,5,7,9,12,16,25,27],repeat=2):
         for l,u in product([0,1],repeat=2):
          r=0 if l==0 else E%m;s=0 if u==0 else E%k
          rails=[(r,m),(s,k)]
          ref=[x for x in range(a,b+1) if x%2 and x%m==r and x%k==s]
          count=typed_count(a,b,rails);assert count==len(ref);n+=1
          v=merge(r,m,s,k);flat=0 if v is None else rail_count(a,b,*v)
          untyped_wrong+=flat!=count;half_wrong+=flat//2!=count
          pos=typed_count(a,b,rails,extra=(1,4));neg=typed_count(a,b,rails,extra=(3,4))
          assert (pos,neg)==(sum(x%4==1 for x in ref),sum(x%4==3 for x in ref))
          chiral_wrong+=pos!=neg
          if flat!=count and flat//2!=count and len(examples)<5:examples.append([E,a,b,m,k,l,u,flat,count,pos,neg])
        for x in range(a,b+1,2):
         for A in [6,12,24,30,120,210,2310]:
          t,r=divmod(x,A);T,R=divmod(E,A);borrow=int(r>R);tu,ru=T-t-borrow,R-r+A*borrow
          assert A*tu+ru==E-x and 0<=ru<A
          assert (r%2,ru%2)==(x%2,(E-x)%2)
          qr+=1
    assert 15%15==30%15 and 15%2!=30%2
    assert 11%30==41%30 and chi(11)!=chi(41)
    assert (5*15)%25==0 and 5%25 and 15%25
    return dict(cases=n,untyped_wrong=untyped_wrong,halve_wrong=half_wrong,unequal_chiral_populations=chiral_wrong,qr_checks=qr,examples=examples)

@lru_cache(maxsize=64)
def ap(n,off,d):
    if off>=n:return 0
    k=(n-1-off)//d+1
    z=0;unit=1;w=d
    while k:
        if k&1:z=(z<<w)|unit
        k>>=1
        if k:unit|=unit<<w;w*=2
    return z<<off

def interval_mask(n,off,hi):
    lo=max(0,off);hi=min(n-1,hi)
    return ((1<<(hi-lo+1))-1)<<lo if lo<=hi else 0

def mask_rail(n,start,stride,r,p):
    v=affine_phase(start,stride,r,p)
    return 0 if v is None else ap(n,*v)

def rank_bound(bank,V):
    d=0;P=1
    for p in bank:
        if P*p>V:break
        P*=p;d+=1
    return d

def owner_row(M,p,cuts,bank):
    E=2*M;H=M-1
    if E%p==0:return None
    lo=p;hi=H//p
    if lo>hi:return None
    n=(hi-lo)//2+1
    unit=[1,5,7,11,13,17,19,23]
    rails=[r for r in unit if (E-p*r)%24 in unit]
    raw=0
    for r in rails:raw|=mask_rail(n,lo,2,r,24)
    prev=[q for q in bank if 3<q<p]
    short=[q for q in prev if q*q<=hi]
    z=raw;old=raw
    for q in prev:old &= ~mask_rail(n,lo,2,0,q)
    for q in short:z &= ~mask_rail(n,lo,2,0,q)
    assert z==old
    J=z.bit_count();single={};floor_old={};rawcounts={};veto={};union=0;unions={};clipops=0
    eligible=[q for q in bank if 5<=q<=max(cuts)]
    # Evaluate each chiral lane as well as total counts, preserving position.
    lanemasks={r:z&mask_rail(n,lo,2,r,24) for r in rails}
    assert sum(t.bit_count() for t in lanemasks.values())==J
    chiral={}
    for ell in eligible:
        maxk=min(hi,(E-ell*ell)//p)
        h=interval_mask(n,0,(maxk-lo)//2)
        strike=mask_rail(n,lo,2,E*bez(p,ell)[1]%ell,ell) if p!=ell else 0
        strike &= h
        rawhit=raw&strike;ownhit=z&strike
        if ell<=31:
            rawcounts[ell]=rawhit.bit_count()
            vv=sum((rawhit&mask_rail(n,lo,2,0,q)).bit_count() for q in prev)
            veto[ell]=vv;floor_old[ell]=max(0,rawcounts[ell]-vv);single[ell]=ownhit.bit_count()
        union|=ownhit;clipops+=1
        if ell in cuts:
            unions[ell]=union.bit_count()
            chiral[ell]={r:(m&~union).bit_count() for r,m in lanemasks.items()}
            assert sum(chiral[ell].values())==J-unions[ell]
    maxOmega=0;v=1
    while v*p<=H:v*=p;maxOmega+=1
    rr=rank_bound([q for q in bank if q>=p],H)
    return {'M':M,'p':p,'k_range':[lo,hi],'odd_slots':n,'J':J,'raw':raw.bit_count(),'prior_checks':len(prev),'contracted_prior_checks':len(short),'max_Omega':maxOmega,'max_distinct_rank':rr,'credits':unions,'source5':{'raw':rawcounts.get(5,0),'veto':veto.get(5,0),'old_floor':floor_old.get(5,0),'exact':single.get(5,0)},'best_individual_old_31':max(floor_old.values(),default=0),'best_individual_exact_31':max(single.values(),default=0),'raw_counts':rawcounts,'single_credits':single,'clip_ops':clipops,'mask_bits':n,'surviving_mod24_lanes':chiral}

def reference_row(M,p,cuts,bank):
    E=2*M;hi=(M-1)//p;a=p;n=hi-a+1
    clear=bytearray(b'\1')*n
    for q in bank:
        if q>=p:break
        st=(-a)%q
        if st<n:clear[st:n:q]=b'\0'*((n-1-st)//q+1)
    eligible=[i for i in range(n) if clear[i] and (E-p*(a+i))%6 in (1,5)]
    # Independent sliced byte-array marking on the original full cofactor lattice.
    # Includes exact original phase and square onset; never tests reflected primality.
    covered=bytearray(n);out={}
    for q in bank:
        if q<5:continue
        if q>max(cuts):break
        if p!=q:
            st=(E*pow(p,-1,q)-a)%q;last=min(n-1,(E-q*q)//p-a)
            if st<=last:covered[st:last+1:q]=b'\1'*((last-st)//q+1)
        if q in cuts:out[q]=sum(covered[i] for i in eligible)
    return len(eligible),out

def row_tests():
    bank=primes(10559);cuts=[31,97,251,499,769];out=[]
    for M,p in [(2097153,17),(2097153,19),(2097153,101),(2097153,1009),(2097154,1009),(111546646,17),(111546646,19),(111546646,101),(111546646,1009),(111546648,1009)]:
        row=owner_row(M,p,cuts,bank)
        if row is None:continue
        J,cr=reference_row(M,p,cuts,bank)
        assert J==row['J'] and cr==row['credits'],(M,p,J,cr,row)
        row['post_open_reference_cuts']=cuts
        out.append(row);print('ROW',M,p,row['J'],row['source5'],row['credits'],row['prior_checks'],row['contracted_prior_checks'],flush=True)
    return out

def physical_arm(E,a,b,h):
    bank=primes(root(E-a));n=(b-a)//2+1;z=(1<<n)-1
    for p in bank:
        if p>h:break
        if p==2:continue
        z &= ~(mask_rail(n,a,2,0,p)&interval_mask(n,ceil(p*p-a,2),n-1))
        z &= ~(mask_rail(n,a,2,E%p,p)&interval_mask(n,0,(E-p*p-a)//2))
    return bank,n,z

def birth(P,q0):
    # Minimum address divisible by each distinct source and meeting every
    # square onset, on a q0-rough carrier. Any nonunit multiplier >=q0.
    if not P:return 2
    d=1
    for p in P:d*=p
    mx=max(P)**2
    return d if d>=mx else d*max(q0,ceil(mx,d))

def possible_assignment(P,E,a,b,q0):
    # Every raw paired hit chooses at least one of its two arm incidences.
    # Ignore further phase constraints for this necessary condition.
    for bits in product((0,1),repeat=len(P)):
        L=[p for p,t in zip(P,bits) if t==0];U=[p for p,t in zip(P,bits) if t==1]
        if max(a,birth(L,q0))<=min(b,E-birth(U,q0)):return True
    return False

def graph_case(E,a,b,h):
    assert a%2==1
    bank,n,S=physical_arm(E,a,b,h);A={}
    q0=next(p for p in bank if p>h)
    # We use the roughness bound only when all head sources are square active.
    assert min(a,E-b)>=h*h
    for p in bank:
        if p<=h:continue
        H=(mask_rail(n,a,2,0,p)&interval_mask(n,ceil(p*p-a,2),n-1))|(mask_rail(n,a,2,E%p,p)&interval_mask(n,0,(E-p*p-a)//2))
        H &= S
        if H:A[p]=H
    K=S.bit_count();I=sum(m.bit_count() for m in A.values());union=0
    for m in A.values():union|=m
    exact=K-union.bit_count();nodes=sorted(A)
    edges=[];tests=0;pruned=0
    for p,q in combinations(nodes,2):
        tests+=1
        if not possible_assignment((p,q),E,a,b,q0):
            assert not (A[p]&A[q]);pruned+=1;continue
        v=(A[p]&A[q]).bit_count()
        if v:edges.append((v,p,q))
    parent={p:p for p in nodes}
    def rt(p):
        while parent[p]!=p:p=parent[p]
        return p
    forest=[];fcredit=0;rest=[]
    for w,p,q in sorted(edges,key=lambda e:(-e[0],e[1],e[2])):
        x,y=rt(p),rt(q)
        if x!=y:parent[x]=y;forest.append((p,q));fcredit+=w
        else:rest.append((w,p,q))
    adj={p:set() for p in nodes}
    for p,q in forest:adj[p].add(q);adj[q].add(p)
    path_steps=0
    def live_path(p,q,m,seen):
        nonlocal path_steps
        path_steps+=1
        if not m:return False
        if p==q:return True
        return any(live_path(v,q,m&A[v],seen|{v}) for v in sorted(adj[p]) if v not in seen)
    credit=fcredit;accepted=[];rejected=0
    for w,p,q in rest:
        if live_path(p,q,A[p]&A[q],{p}):rejected+=1;continue
        adj[p].add(q);adj[q].add(p);credit+=w;accepted.append([p,q,w])
    assert K-I+fcredit<=K-I+credit<=exact
    physical=[];rankmax=0;active_acyclic_checks=0
    for j,x in enumerate(range(a,b+1,2)):
        if not ((S>>j)&1):continue
        H={p for p in bank if p>h and ((p*p<=x and x%p==0) or (p*p<=E-x and (E-x)%p==0))}
        assert H=={p for p in nodes if (A[p]>>j)&1}
        rankmax=max(rankmax,len(H));r=sum(q in H for p in H for q in adj[p])//2
        assert r<=max(0,len(H)-1)
        # independent union-find on induced physical graph, not just total edge bound
        par={p:p for p in H}
        def find(p):
            while p!=par[p]:p=par[p]
            return p
        for p in sorted(H):
            for q in sorted(adj[p]&H):
                if p<q:
                    f,g=find(p),find(q);assert f!=g;par[f]=g
        active_acyclic_checks+=1
        if not H:physical.append(x)
    assert len(physical)==exact
    return {'E':E,'window':[a,b],'h':h,'carrier':K,'raw_incidence':I,'forest_credit':fcredit,'forest_floor':K-I+fcredit,'local_credit':credit,'local_floor':K-I+credit,'exact':exact,'extra_edges':len(accepted),'accepted':accepted,'rejected_live_cycles':rejected,'pair_tests':tests,'birth_pruned_pairs':pruned,'rankmax':rankmax,'witnesses':physical[:5],'path_steps':path_steps,'active_acyclic_checks':active_acyclic_checks}

def graph_tests():
    out=[graph_case(1048,263,383,5)]
    for E in [2012,2014,2688,16968,30030,518400,250000000,1000000000]:
        a=max(3,E//4-120);a+=1-a%2
        b=min(E//2,a+480)
        if E>=250000000:a=510511;b=a+480
        out.append(graph_case(E,a,b,13 if E<1000000 else 17))
    for E,h,a,width in [(518400,13,30031,20000),(250000000,17,510511,10000),(1000000000,17,510511,10000)]:
        out.append(graph_case(E,a,a+width,h))
    for x in out:print('GRAPH',x['E'],x['window'],x['carrier'],x['forest_floor'],x['local_floor'],x['exact'],x['extra_edges'],x['birth_pruned_pairs'],x['pair_tests'],flush=True)
    return out

def reciprocity_tests():
    bank=primes(300);checks=0;stronger=0;examples=[];rot=0;fixed=0;distinct_improved=0
    for z in [2,3,5,7,11,13,17,19,23,31,47]:
        eligible=[p for p in bank if p>z]
        for k in [2,3,4,5,6]:
            P=1
            for p in eligible[:k]:P*=p
            U=P-1;p=eligible[0];x=p**k
            if x<=U:
                assert p**k==x and k>1
                stronger+=1
                if len(examples)<8:examples.append({'head':z,'k':k,'U':U,'pure_power':x,'Omega':k,'omega':1,'distinct_birth':P})
        for x in range(1,16001):
            f=factor(x,bank)
            if any(p<=z for p,e in f):continue
            Om=sum(e for p,e in f);w=len(f);P=1
            for p in eligible[:w]:P*=p
            assert (z+1)**Om<=x and P<=x
            r=rank_bound(eligible,x);assert w<=r
            d=0;t=1
            while t*eligible[0]<=x:t*=eligible[0];d+=1
            distinct_improved+=r<d
            D=T=R=S=C=1
            for p,e in f:
                D*=p**(e%2);T*=p**(e//2);c=int(e>=3 and e%2==1);R*=p**int(e==1);S*=p**(e//2-c);C*=p**c
            assert D*T*T==x and R*S*S*C**3==x and D==R*C and T==S*C and bez(D,T)[0]==C
            if z>=3:assert T*T%24==1 and x%24==D%24
            checks+=1
            for k in (2,3,4,5):
                a=b=1
                for p,e in f:a*=p**(e%k);b*=p**(e//k)
                assert a*b**k==x and all(e<k for p,e in factor(a,bank));rot+=1
    for p in bank:
        if p<5:continue
        for r in [1,5,7,11,13,17,19,23]:
            for t in [0,1,10,10**12]:
                x=24*t+r;y=x*p*p
                assert y%24==r and y//24==p*p*t+(p*p-1)*r//24;fixed+=1
    return dict(rough_checks=checks,distinct_birth_strict_examples=stronger,examples=examples,square_absorber_checks=checks,all_power_checks=rot,mod24_quotient_transport_checks=fixed,distinct_rank_strictly_sharper=distinct_improved)

def power_qr_controls():
    # Generalize the native square-horizon reciprocal exchange to d = p^e.
    # This checks the exact QR guard, not the separate support-size horizon.
    tests=locked=outside=nonexchange=transport=0
    for p in primes(47):
        for e in range(1,7):
            d=p**e
            for q in sorted({1,max(1,d//2),d-1,d,d+1,2*d,10**12}):
                for rem in sorted({v for v in (0,1,d-1,q-1,q) if 0<=v<d}):
                    n=d*q+rem
                    assert divmod(n,d)==(q,rem)
                    assert divmod(n,q)==(d+rem//q,rem%q)
                    assert (divmod(n,q)==(d,rem))==(rem<q)
                    tests+=1
                    if n>=d*d:
                        assert rem<q;locked+=1
                    else:
                        outside+=1;nonexchange+=int(rem>=q)
            for A in (6,24,30,120,210,2310,10**12+39):
                t,v=divmod(d,A)
                for u in (1,p,24,10**24+1):
                    j,w=divmod(u,A)
                    carry,res=divmod(v*w,A)
                    ix=A*t*j+t*w+v*j+carry
                    assert divmod(d*u,A)==(ix,res)
                    transport+=1
    return dict(exchange_tests=tests,square_guard_locked=locked,outside_square_guard=outside,unmodified_exchange_failures_outside_guard=nonexchange,power_grid_transport=transport,negative_control={'N':63,'d':8,'forward_QR':[7,7],'reciprocal_QR':[9,0]})

if __name__=='__main__':
    out={'crt':crt_test(),'rows':row_tests(),'graph':graph_tests(),'reciprocity':reciprocity_tests(),'power_qr':power_qr_controls()}
    (ROOT/'RESULTS.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
    print('DONE',out['crt'],out['reciprocity'],flush=True)
