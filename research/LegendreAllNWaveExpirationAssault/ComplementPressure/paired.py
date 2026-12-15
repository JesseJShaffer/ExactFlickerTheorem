"""Lag ownership and even-label matching. Keep only one contact per placement."""
from bisect import bisect_left,bisect_right
from collections import Counter
from fractions import Fraction as Q
from math import isqrt
from physical import verify_shape, frozen


def by_distance(n,s,contacts,keys):
    """E axis at N>=64. For the small anchors retain p as a separate index."""
    pos=sorted((p+u,p,i,f) for p,u,i,f in contacts)
    labels=[e for e,_,_,_ in pos]
    if n>=64:
        assert len(labels)==len(set(labels))
        counts=Counter(p for _,p,_,_ in pos)
        for j,(e,p,i,f) in enumerate(pos):
            left=bisect_left(labels,e-2*s)
            right=bisect_right(labels,e+2*s)
            # Labels for distinct columns decrease with p, and every slice is contiguous.
            assert pos[left][1]==pos[right-1][1]==p and right-left==counts[p]
            if j:
                assert pos[j-1][1]>=p
    live=[c for c in pos if c[-1]]
    if n<64:
        live.sort(key=lambda c:(c[1],c[0]))
    result=Counter()
    for j,(e,p,i,f) in enumerate(live):
        result['diagonal']+=p-1
        for k in range(j+1,len(live)):
            d,q,h,g=live[k]
            if (d-e>2*s if n>=64 else p!=q):
                break
            assert p==q and 0<h-i<2*n and h-i==p*(d-e)
            ell=(h-i)//2
            assert keys[ell]==p and 0<(d-e)//2<=s
            result['pairs']+=1
            result['same' if f==g else 'opposite']+=2*(p-1)
    result['forward_doubled']=result['same']-result['opposite']
    result['pressure']=result['diagonal']+result['forward_doubled']
    return live,result


def erase(n,s,live,r):
    """Greedy disjoint pairing on even complements. At small n explicitly require a common p."""
    assert r<=2*s
    pos=[c for c in live if c[-1]>0]
    neg=[c for c in live if c[-1]<0]
    rem=Counter(c[1] for c in live)
    i=j=0
    matches=0
    for _ in range(len(live)):
        if i==len(pos) or j==len(neg):
            break
        a,p,_,_=pos[i]
        d,q,_,_=neg[j]
        if n<64 and p!=q:
            i+=p<q
            j+=p>q
        elif a+r<d:
            i+=1
        elif d+r<a:
            j+=1
        else:
            assert p==q and abs(a-d)<=r
            rem[p]-=2
            i+=1
            j+=1
            matches+=1
    return sum((p-1)*v*v for p,v in rem.items()),matches


def obstruction(pos,neg,r):
    # Consecutive negative labels i..j can use at most the positives
    # between neg[i]-r and neg[j]+r. A shortfall excludes every matching.
    start=0
    excess=-1
    for j,e in enumerate(neg):
        left=bisect_left(pos,e-r)
        if left-j>excess:
            start=j
            excess=left-j
        end=bisect_right(pos,e+r)
        if end<j+1+excess:
            near=pos[bisect_left(pos,neg[start]-r):end]
            need=neg[start:j+1]
            assert len(near)<len(need)
            return dict(radius=r,negative=need,positive_candidates=near)
    raise AssertionError("no obstruction")


def floor_from(B,budget):
    return B-isqrt(budget.numerator//budget.denominator)


def ppm(r):
    return r.numerator*1000000//r.denominator


def coupled(n,b,s,z,T,cols,early,upper,twin,tally):
    keys=[0]*n
    bank=frozen(z)
    checkbank=frozen(isqrt((n*n+2*n)//(s+1)))
    keymass=Q(0)
    theta=[Q(0),Q(0)]
    control_mass=[Q(0),Q(0)]
    exact=[]
    lifted=[]
    C=Counter()
    for p in bank:
        if p<=s:
            continue
        for lag in range(p,n,p):
            assert keys[lag]==0
            keys[lag]=p
        keymass+=Q(1,p-1)
        a=c=d=deleted=parity=parity_a=parity_d=0
        for u,i in cols.get(p,()):
            f=1-upper[i]
            a+=f
            parity_a+=f*twin[i]
            d+=f<0
            parity_d+=twin[i]*(f<0)
            lifted.append((p,u,i,f))
            if i in early:
                assert f>=0
                deleted+=f
            else:
                verify_shape(n,n*n+i,p,u,z,f,checkbank)
                exact.append((p,u,i,f))
                c+=f
                parity+=f*twin[i]
        assert a==c+deleted and -d<=c<=a
        if parity:
            control_mass[parity<0]+=Q(1,p-1)
        if c:
            theta[c<0]+=Q(1,p-1)
        C.update(D=c,E=(p-1)*c*c,E_early=(p-1)*a*a,
                 reversal=(p-1)*max(0,d*d-a*a),parity_D=parity,parity_E=(p-1)*parity*parity,
                 parity_cap=(p-1)*max(parity_a**2,parity_d**2),deleted=deleted)
    assert sum(map(len,cols.values()))==len(lifted)
    theta=max(theta)
    assert 0<=theta<=keymass<1
    assert C['D']==T['B']-T['P'] and C['D']**2<=theta*C['E']
    assert C['E']<=C['E_early']+C['reversal']
    assert C['parity_D']==T['parity_B']
    assert T['parity_lift']<=T['parity_B']
    assert T['parity_B']**2<=max(control_mass)*C['parity_E']<=keymass*C['parity_E']<=keymass*C['parity_cap']
    C['parity_ppm']=ppm(max(control_mass)*C['parity_E']/max(T['parity_B']**2,1))
    assert max(0,T['parity_lift'])**2<=keymass*C['parity_cap']
    out=dict(n=n,b=b,s=s,z=z,**T,**C,theta_ppm=ppm(theta),key_ppm=ppm(keymass))
    for role,items,weight,price,B,E in [
        ('exact',exact,theta,0,T['B'],C['E']),
        ('lifted',lifted,keymass,C['reversal'],T['lift'],C['E_early'])]:
        live,stats=by_distance(n,s,items,keys)
        assert stats['pressure']==E
        stats['contacts']=len(items)
        stats['nonzero']=len(live)
        stats['negative']=sum(f<0 for _,_,_,f in live)
        stats['matched']={}
        ratio=weight*(E+price)/max(B*B,1)
        stats['ratio_ppm']=ppm(ratio)
        stats['floor']=floor_from(B,weight*(E+price))
        assert stats['floor']<=T['P']
        assert B>0 and weight*(E+price)<B**2
        for r in sorted({0,6,min(30,2*s),min(60,2*s),2*s}):
            m,hits=erase(n,s,live,r)
            assert m>=E and (r<2*s or m==E)
            stats['matched'][str(r)]=dict(pairs=hits,cost=m,ratio_ppm=ppm(weight*(m+price)/B**2),
                                           floor=floor_from(B,weight*(m+price)))
        if n>=64:
            # A nearest neighbor need not give a disjoint matching.
            L=sorted(e for e,p,i,f in live if f>0)
            D=[e for e,p,i,f in live if f<0]
            for key,v in list(stats['matched'].items()):
                r=int(key)
                v['isolated_negative']=sum(bisect_left(L,e-r)==bisect_right(L,e+r) for e in D)
                assert v['pairs']<=len(D)-v['isolated_negative']
            if n==510510:
                # Every smaller even radius is tested, and every placement label is even.
                for r in range(0,2*s+1,2):
                    m,hits=erase(n,s,live,r)
                    if hits==len(D):
                        stats["first_full_matching_radius"]=r
                        stats["previous_radius_obstruction"]=obstruction(L,D,r-2)
                        assert m==E
                        break
                assert "first_full_matching_radius" in stats
        out[role]=stats
        tally.update(lag_key_unique=stats['pairs'],off_diagonal_single_owner=stats['pairs'],
                     contact_injection=len(items)*(n>=64),label_energy_exact=n>=64,
                     complementary_species=len(items)*(role=='exact'),matching_bound=n>=64)
    return out
