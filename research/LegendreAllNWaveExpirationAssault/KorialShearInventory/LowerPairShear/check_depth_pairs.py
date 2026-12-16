"""Binary height on a clipped two-strand EFT tensor. All decisions use integers."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
PREV=HERE.parent/"TensorRectangles"
sys.path.insert(0,str(PREV))
from check_rectangles import load, frozen, pulse, V

MODES=("physical","delete","even")
TESTS=("singleton_only","one_heavy","isolated_double","through_N","through_11_10",
       "through_7_6","all_pairs","price_160_and_reference","unsigned_labels","unsigned_channels","trim_4_paid")
def bits(p):
    assert p>0
    return p.bit_length()-1


def reference(n,bank,D,tally):
    # Enclose the signed center in units 1/(D V²), with a monotone partner endpoint.
    # Both orientations are paid. A label's own square is never eligible.
    endpoint=n**7
    scaled=[]
    for extra in (0,1):
        a=[V//p+extra for p in bank]
        j=len(a)
        partial=sum(a)
        total=0
        for i,p in enumerate(bank):
            for _ in range(j):
                if (p*bank[j-1])**6<=endpoint:
                    break
                j-=1
                partial-=a[j]
            if j==0:
                break
            assert (p*bank[j-1])**6<=endpoint and (j==len(bank) or (p*bank[j])**6>endpoint)
            total+=bits(p)*a[i]*(partial-(a[i] if i<j else 0))
        scaled.append((sum(a),total))
    (a,t),(b,u)=scaled
    l,h=D*V*(V-b)+t,D*V*(V-a)+u
    assert l<=h
    if n<=128 or n==210:
        center=1-sum(Q(1,p) for p in bank)+sum(
            Q(bits(p)+bits(r),D*p*r) for p,r in combinations(bank,2) if (p*r)**6<=endpoint)
        assert l<=center*D*V*V<=h
        tally["exact_reference_check"]+=1
    return l,h


def components(n,bank,D,A,counts,edges,err,tally):
    # Outward bounds for the load, signed margin, and pure two-strand interaction.
    # All three prices below have the same fixed denominator D*V².
    index=len(bank)
    J=sum(V//p for p in bank)
    H=sum(bits(p)*(V//p) for p in bank)
    H2=sum(bits(p) for p in bank)
    low=high=peak=single_only=unmixed=0
    upper_lo=upper_hi=upper_contacts=0
    for i,p in enumerate(bank):
        a=bits(p)
        for _ in range(index):
            if (p*bank[index-1])**6<=n**7:
                break
            index-=1
            q=bank[index]
            J-=V//q
            H-=bits(q)*(V//q)
            H2-=bits(q)
        diag=int(i<index)
        beta=a*J+H-2*diag*a*(V//p)
        radius=a*index+H2-2*diag*a
        assert 0<=beta<=beta+radius<=D*V
        peak=max(peak,beta+radius)
        c=counts[p]
        l=c*V-A*(V//p+1)
        h=c*V-A*(V//p)
        vals=[(D*V-k)*w for k in (beta,beta+radius) for w in (l,h)]
        low+=min(vals)
        high+=max(vals)
        unmixed+=D*V*h
        single_only+=max(map(abs,vals))
        if 4*p>2*n:
            upper_lo+=min(vals)
            upper_hi+=max(vals)
            upper_contacts+=c
    cross=(err[0]-high,err[1]-low)
    if n<=128 or n==210:
        exact=0
        for p,q in combinations(bank,2):
            if (p*q)**6<=n**7:
                X=p*q*edges[p,q]-p*counts[p]-q*counts[q]+A
                exact-=Q((bits(p)+bits(q))*X,D*p*q)
        assert cross[0]<=exact*D*V*V<=cross[1]
        tally["independent_signed_tensor"]+=1
    assert upper_hi<=D*V*V*upper_contacts
    return dict(single=[low,high],cross=cross,peak=peak,alone=single_only,untilted=unmixed,
                top=[upper_lo,upper_hi,upper_contacts])


def independent(n,ids,bank,tally):
    # Rebuild the occupied cells by lifting the quotient at both shell endpoints.
    L=n*n
    U=L+2*n
    S=set(x+L for x in ids)
    cols={p:sum(t*p in S for t in range(L//p+1,U//p+1)) for p in bank}
    score=0
    for i,p in enumerate(bank):
        for q in bank[i+1:]:
            d=p*q
            if d**6>n**7:
                break
            assert U%d==U%p+p*(U//p%q)
            assert L%d==L%p+p*(L//p%q)
            cnt=sum(t*d in S for t in range(L//p//q+1,U//p//q+1))
            tally["lifted_quotient_remainder_identity"]+=2
            if n<=128 or n==210:
                X=sum((p*pulse(p,x)-1)*(q*pulse(q,x)-1) for x in S)
                assert d*cnt==X+p*cols[p]+q*cols[q]-len(S)
                tally["clipped_tensor_count"]+=1
            score+=(bits(p)+bits(q))*cnt
    return sum(cols.values()),score


def evaluate(n,b,z,rows,bank,D,ref,mode,tally):
    keep=[i for i,r in rows.items() if mode=="physical" or
          (r[4]>1 if mode=="delete" else r[4]%2==0)]
    A=len(keep)
    charges=Counter()
    counts=Counter()
    edges=Counter()
    for i in keep:
        ps,k,_,c,depth=rows[i]
        x=n*n+i
        h=len(ps)-k
        counts.update(ps)
        charges["actual"]+=depth==1
        charges["contacts"]+=len(ps)
        charges["overlap"]+=h*k+c
        assert sum(map(bits,ps))<=D
        w=0
        eligible=False
        for p,r in combinations(ps,2):
            d=p*r
            assert d*int(x//d)==x and p!=r
            a=bits(p)+bits(r)
            charges["all"]+=a
            if d<=n:
                charges["short"]+=a
            if d**10<=n**11:
                charges["middle"]+=a
            if d**6<=n**7:
                assert max(p,r)**6 < n**5
                charges["clipped"]+=a
                charges["pairs"]+=1
                if n<=128 or n==210:
                    edges[min(p,r),max(p,r)]+=1
                charges["mixed" if min(p,r)<=z<max(p,r) else "within"]+=a
            if d>n and max(p,r)<=z:
                w+=1
                eligible|=not pulse(min(p,r)**2,x)
        charges["heavy"]+=w
        charges["isolated"]+=w+int(w==1 and eligible)
        assert w+int(w==1 and eligible)<=h*k+c
        tally["rung_row_bound"]+=1
    c=charges
    raw=A-c["contacts"]
    assert raw+c["overlap"]==c["actual"]
    assert c["all"]<=c["overlap"]*D
    assert c["clipped"]==c["within"]+c["mixed"]
    if n<=319 or n in (510,1024,2310,10000,30030,100003,510510):
        assert independent(n,keep,bank,tally)==(c["contacts"],c["clipped"])
        tally["independent_transpose"]+=1
    L,H=ref
    base=D*raw
    floor=base+c["clipped"]
    err=(A*L-floor*V*V,A*H-floor*V*V)
    gt=160*L>=D*V*V
    assert gt or 160*H<D*V*V
    ok=160*err[1]<A*D*V*V
    assert ok or 160*err[0]>=A*D*V*V
    floors=[base,D*(raw+c["heavy"]),D*(raw+c["isolated"]),base+c["short"],
            base+c["middle"],floor,base+c["all"]]
    assert max(floors)<=D*c["actual"]
    if mode!="physical":
        assert c["actual"]==0 and max(floors)<=0 and not (ok and gt)
    tests=[int(k>0) for k in floors]+[int(ok and gt)]
    v=components(n,bank,D,A,counts,edges,err,tally)
    ref=L*A
    abs_single=max(map(abs,v["single"]))
    abs_cross=max(map(abs,v["cross"]))
    top_low,top_high,mt=v["top"]
    # Every proposed certificate is tested with its actual finite cost.
    tests.extend(int(z<ref) for z in (v["alone"]+abs_cross,abs_single+abs_cross,
                       err[1]-top_low+mt*D*V*V))
    assert mode=="physical" or not any(tests)
    return dict(A=A,P=c["actual"],sums=c,floors=floors,err=err,tests=tests,**v)


def trial(prev,tally):
    n=prev["n"]
    b,z,_,rows,_,_,_=load(n,tally)
    D=bits(n*n+2*n)
    bank=[p for p in frozen(n) if p>b]
    ref=reference(n,bank,D,tally)
    r={m:evaluate(n,b,z,rows,bank,D,ref,m,tally) for m in MODES}
    for m in MODES:
        assert r[m]["P"]==prev[m]["P"] and r[m]["A"]==prev[m]["A"]
        assert r[m]["sums"]["contacts"]==prev[m]["L"]+prev[m]["U"]
    assert r["delete"]["floors"][5]==r["physical"]["floors"][5]-D*r["physical"]["P"]
    return dict(n=n,b=b,z=z,den=D,reference=ref,**r)


def stats(rows,m):
    def report(q):
        a,n=q
        return [n,a.numerator,a.denominator]
    return dict(passes=dict(zip(TESTS,map(sum,zip(*(row[m]["tests"] for row in rows))))),
        smallest_floor=report(min((Q(row[m]["floors"][5],row["den"]*row[m]["A"]),
                                  row["n"]) for row in rows)),
        largest_return=report(max((Q(row[m]["err"][1],V*V*row["den"]*row[m]["A"]),
                                  row["n"]) for row in rows)))


if __name__=="__main__":
    assert __debug__
    tally=Counter()
    prev=json.loads((PREV/"receipt_intercept.json").read_text())["rows"]
    rows=[trial(v,tally) for v in prev]
    g={i:Q(2*i+1,2*i*(i+1))+Q(1,5000) for i in range(6,18)}
    flux=sum(Q(i,37)*v*w for i,v in g.items() for j,w in g.items() if i+j<=19)
    assert sum(g.values())<=Q(11032,10000) and flux>=Q(1099,10000)
    assert max(sum(Q(i+j+2,36)*v for j,v in g.items() if i+j<=21) for i in g)<=Q(1,2)
    assert 1-sum(g.values())+flux-sum(g.values())/10000>Q(1,160)
    assert all(v["physical"]["tests"][5] for v in rows)
    print(json.dumps(dict(all_checks_ok=True,native_operator_receipts=tally,tests=TESTS,
        unit=V,rows=rows,summary={m:stats(rows,m) for m in MODES},
        grid=dict(cap=str(sum(g.values())),flux=str(flux))),sort_keys=True,separators=(",",":")))
