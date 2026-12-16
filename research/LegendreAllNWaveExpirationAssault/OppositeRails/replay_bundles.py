"""KorialStep on the full shell. Compare a prime interval with all fixed-size choices."""
from itertools import combinations
from math import comb,prod
from replay_rails import (pulse,frozen,cube_root,towers,U,LARGE,CASES,json,sha256,Counter,
                          Q,isqrt,src,HERE,labels,read)
from replay_pairs import one

def replacement():
    prior=(2,3,5,7)
    last=11
    row=[prior]+[tuple(q for q in prior if q!=p)+(last,) for p in (2,3,7,5)]
    assert set(row)==set(combinations(prior+(last,),4))
    assert all(prod(prior)*last==p*prod(S) for p,S in zip((2,3,7,5),row[1:]))
    return [(S,prod(S)) for S in row]

def independent(n,a,ops,samples):
    bank=frozen(n)
    b,s=cube_root(n),isqrt(n)
    idx={p:i for i,p in enumerate(bank)}
    axes=Counter()
    book={}
    for x in range(n*n+1,n*n+2*n+1):
        if any(pulse(p,x) for p in bank if p<=b):continue
        t=x%12
        assert t in (1,5,7,11)
        t=5 if t==1 else t
        labels=[p for p in bank if b<p<=n and (p<=s or p%12 not in (1,t)) and pulse(p,x)]
        opts=[q for q,v in towers(x,bank) if q<=n and (q<=s or q%12 not in (1,t))]
        assert labels==opts and len(labels)<=5
        ops['explicit_rows']+=1
        for j in range(len(labels)+1):
            for S in combinations(labels,j):
                d=prod(S)
                assert pulse(d,x)
                axes[j]+=1
                if j in (2,4) and idx[S[-1]]-idx[S[0]]==j-1:axes[6+j]+=1
                if j>=3:
                    cap=(n*n+2*n)//d
                    u=cap if cap%2 else cap-1
                    assert d>n and x==d*u
                    ops['odd_return']+=1
                    if j==3:
                        assert book.setdefault(d,x)==x
                    if j==4:
                        for C in combinations(S,3):
                            assert book[prod(C)]==x
                        assert u==1 or towers(u,bank)==[(u,u)]
                    if j==5:assert d==x
                    if j not in samples or (u>1 and not samples[j]['u']>1):
                        samples[j]=dict(n=n,x=x,t=t,wave=x//30,slot=x%30,core=S,
                                       d=d,u=u,hit=labels,W=30)
    assert [axes[j] for j in range(6)]==a[6:12] and [axes[8],axes[10]]==a[16:18]

def run(stream):
    physical=stream('../ProjectiveGram/gram_scan.cpp')
    d=sha256(physical).hexdigest()
    assert d==json.loads((HERE.parent/'ProjectiveGram/receipt_pairs.json').read_text())['sha256']
    signed=stream('rail_scan.cpp')
    current=stream('bundle_scan.cpp')
    original=sha256()
    ops,passed=Counter(),Counter()
    ns,chosen,examples=[],{},{}
    missing=[]
    near={}
    for layer,rays,bundles in zip(physical.splitlines(),signed.splitlines(),current.splitlines(),strict=True):
        n,*g=map(int,layer.split())
        m,*tokens=map(int,rays.split())
        a,*h=map(int,bundles.split())
        ns.append(n)
        assert n==m==a and len(h)==54
        row=g[:27]+[v for j in range(27,len(g),19) for v in g[j:j+10]]
        raw=read(n,row,tokens,Counter(),Counter(),{})
        gram=one(n,g,Counter(),original)
        if n<=160 or n in (210,350,840,1024,1030,2310,3500,10000):
            independent(n,h[::3],ops,examples)
        summary={}
        for i,key in enumerate(CASES):
            z=h[i::3]
            hist=z[:6]
            V=z[6:12]
            G,refund,early,late,adj2,adj4=z[12:18]
            M,V1,V2,V3,V4,V5=V
            r=raw[key]
            t=gram[key]
            assert all(sum(comb(k,j)*cnt for k,cnt in enumerate(hist))==V[j] for j in range(6))
            assert G==hist[0]==M-V1+V2-V3+V4-V5
            assert G+late==r['R']+refund and late==r['I']==r['bad']+refund
            assert G==M-early-r['bad'] and (M,V1)==(r['M'],r['Lraw']+r['Iall'])
            assert V4==hist[4]+5*V5 and 4*V4-10*V5==V3-hist[3]
            assert adj2<=V2 and adj4<=V4 and G*2<=r['F']+r['P']+1
            ops['exact_cross_checks']+=1
            spare=1-Q(r['rUpper'])
            err=Q(r['Dupper'])
            assert t['F']==r['F'] and t['B']==r['B']
            assert (2*G-1)*spare<=(1+spare)*r['P']+err
            floors={'single':M-V1,'adjacent_pair':M-V1+Q(2*adj2,5),
                    'all_pairs':M-V1+Q(2*V2,5),'cubic':M-V1+V2-V3,
                    'adjacent_fourth':M-V1+V2-V3+Q(4*adj4,5),
                    'fourth':M-V1+V2-V3+Q(4*V4,5),'exact':G}
            for tag,H in floors.items():
                assert H<=G
                ok=spare>0 and (2*H-1)*spare>err
                passed[key+'_signed_'+tag]+=int(ok)
                if not i and tag=='adjacent_pair' and not ok:missing.append(n)
                if not i and tag in ('single','adjacent_pair','all_pairs','exact'):
                    q=((2*H-1)*spare-err)/M
                    if tag not in near or q<Q(near[tag][0]):
                        near[tag]=[str(q),n]
                if i:assert not ok
                passed[key+'_quarter_'+tag]+=int(4*H>M+2)
            E,lag,T,S,Td=Q(t['upper_hi']),Q(t['off']),Q(t['T']),t['S'],Q(t['dense_T'])
            dg=Q(r['dense'][1])
            checks={'absolute':(2*G-1)*spare>Q(r['abs_upper']),
                    'guarded_dense':4*(dg+S)<2*G-1 and spare>=Q(1,4),
                    'guarded_directed':12*E+8*S<2*G-1 and spare>=Q(1,4),
                    'guarded_lag':3*lag+(12 if i!=2 else 24)*T<4*(2*G-1) and spare>=Q(1,4),
                    'toll_small':60*T<=M,'energy':2*E<=5*Td,
                    'stress_quarter_without_toll':2*E<=5*Td and 4*G>M+2,
                    'stress_lag_without_toll':3*lag+Q(M,5)<4*(2*G-1),
                    'stress_dense_without_toll':4*dg+Q(M,15)<2*G-1}
            for tag,ok in checks.items():
                if i and tag.startswith('guarded'):assert not ok
                passed[key+'_'+tag]+=int(ok)
            summary[key]=dict(V=V,adjacent=[adj2,adj4],dist=hist,G=G,refund=refund,
                shift3=4*V4-10*V5,screened=r['R'],short_loss=late,primes=r['P'],
                signed_margin=str((2*G-1)*spare-err),lag=str(lag),sparse=S,toll=str(T),
                energy=str(E),dense=str(dg),err=str(err),fano_ok=2*E<=5*Td)
        if n in LARGE or n in (30,60,210,1030,2310,3500) or n in missing:chosen[n]=summary
    assert ns==list(range(30,3501))+LARGE
    assert original.hexdigest()==json.loads((HERE.parent/'RailPressure/receipt_pressure.json').read_text())['sha256']
    return dict(all_checks_ok=True,shells=len(ns),unit=U,counts=passed,addresses=examples,
                samples=chosen,native_operator_receipts=ops,replacement=replacement(),
                signed_adjacent_failed=missing,smallest_per_row=near,gram=d,ledger=sha256(signed).hexdigest(),bundle=sha256(current).hexdigest(),
                scope='Only signed and guarded branches are actual receivers. Stress tests omit the onset or the toll. Quarter is one premise only.')
if __name__=='__main__':
    assert __debug__
    print(json.dumps(run(src.cells.replay_fold.sweep),sort_keys=True,separators=(',',':')))
