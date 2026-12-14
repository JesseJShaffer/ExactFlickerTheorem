"""Independent cross-check. No imports from the evaluator and no supplied prime table."""
from array import array
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt, prod
import json
import sys


def bank_to(limit):
    # #171 in independent 6j+1 and 6j+5 coordinates. A round reads the old bank only.
    bank = array("I",[2,3])
    last = 3
    while last < limit:
        high = min(limit,last*last+2*last)
        start = last//6
        size = high//6-start+1
        clear = (bytearray([1])*size,bytearray([1])*size)
        for q in bank[2:]:
            if q*q>high:
                break
            bottom = max(q,last//q+1)
            for phase in (1,5):
                first = q*(bottom+(phase-bottom)%6)
                lane = clear[int(first%6==5)]
                for j in range(first//6-start,size,q):
                    lane[j]=0
        for j in range(size):
            x=6*(start+j)+1
            if clear[0][j] and last<x<=high:
                bank.append(x)
            if clear[1][j] and last<x+4<=high:
                bank.append(x+4)
        last=high
    return bank


def audit_domain(entry,ps):
    # Count square exclusions instead of summing the nonsquare runs.
    n=entry["n"]
    W=prod(ps[:n+1])
    def top(i):
        a=3*ps[i+1]
        return (a*a*prod(ps[:i+1])+3)//4
    lo=max(top(n-1),4483 if n==3 else 0)//ps[n]+1
    end=top(n)
    assert W==entry["W"] and (lo,end)==(entry["lo"],entry["end"]) and lo>W
    b=isqrt(lo*W-1)+1
    e=isqrt((end+2)*W-1)
    assert 2*b+1>2*W and b<=e
    # j² removes starts floor(j²/W)-1 and floor(j²/W), with clipped endpoint pairs.
    u,v=b*b//W,e*e//W
    count=end-lo+1-2*(e-b+1)+int(u==lo)+int(v==end+1)
    assert count==entry["fresh"]==entry["all_starts_symbolic"]
    assert (entry["first"],entry["last"])==(max(lo,u+1) if u<=lo+1 else lo,
                                             min(end,v-2) if v>=end else end)
    assert entry["runs"]==e-b+int(u>=lo+2)+int(v<end)
    # Promote the unit coset explicitly. Every rejected address has a proper divisor.
    slots=[0]
    width=1
    for q in ps[:n+1]:
        slots=[j*width+r for r in slots for j in range(q) if (j*width+r)%q]
        width*=q
    assert width==W and len(slots)==entry["phi"] and len(set(slots))==len(slots)
    assert W-len(slots)==entry["forced_composite_slots"] and 2*count*len(slots)==entry["unit_occurrences"]
    # Compare the basis of free physical prime variables in both linear forms.
    # On the board a slot contributes i to P and 1-i to shadow. Outside the
    # board no variable remains if a proper prefix source works for the entire run.
    projected=bytearray(2*W)
    for r in slots:
        for wave in (0,1):
            k=wave*W+r
            assert divmod(k,W)==(wave,r) and not projected[k]
            projected[k]=1
    for k,flag in enumerate(projected):
        q=next((p for p in ps[:n+1] if k%p==0),None)
        if q is None:
            assert flag==1
        else:
            assert flag==0 and W%q==0 and lo*W+k>q
    assert projected.count(1)==2*entry["phi"]
    if n<=3:
        direct=0
        for t in range(lo,end+1):
            j=isqrt(t*W)
            if j*j>=t*W or (j+1)*(j+1)<(t+2)*W:
                continue
            direct+=1
            a,b=bisect_right(ps,t*W-1),bisect_right(ps,(t+2)*W-1)
            assert all(all(x%p for p in ps[:n+1]) for x in ps[a:b])
            assert b-a<=2*len(slots)
        assert direct==entry["physical_counts"]==count


def block(row,ps):
    n,t=(row[s] for s in ("n","t"))
    W=prod(ps[:n+1])
    L=t*W
    U=L+2*W-1
    z,y=row["z"],row["y"]
    top=((9*W*ps[n+1]*ps[n+1]+3)//4+2)*W-1
    assert z*z*z<=top<(z+1)*(z+1)*(z+1)
    assert (z+1)*y*y*y<=top<(z+1)*(y+1)*(y+1)*(y+1)
    assert W==row["W"] and L>isqrt(L)*isqrt(L) and (isqrt(L)+1)*(isqrt(L)+1)>U
    assert t*ps[n]>max((9*(W//ps[n])*ps[n]*ps[n]+3)//4,4483 if n==3 else 0)
    # Join in reverse order. A physical address can carry at most two sources > z.
    size=2*W//3
    pure=bytearray([1])*size
    base=bytearray([1])*size
    one=array("I",[0])*size
    two=array("I",[0])*size
    for i in range(2,bisect_right(ps,isqrt(U))):
        p=ps[i]
        v=(L+p-1)//p
        if v*p>U:
            continue
        for phase in (1,5):
            start=(v+(phase-v)%6)*p-L
            for k in range(start//3,size,2*p):
                pure[k]=0
                if i<=n:
                    base[k]=0
                elif p>z and base[k]:
                    if one[k]:
                        assert not two[k]
                        two[k]=p
                    else:
                        one[k]=p
    assert pure.count(1)==row["blockPure"] and base.count(1)-pure.count(1)==row["shadow"]
    assert base.count(1)==2*prod(p-1 for p in ps[:n+1])
    cells=[]
    for a in ps[bisect_right(ps,y):bisect_right(ps,isqrt(U//(z+1)))]:
        for x in range((L//a+1)*a,U+1,a):
            j=x-L
            if j%6 not in (1,5) or not one[j//3]:
                continue
            for p in (one[j//3],two[j//3]):
                if p:
                    b=x//(a*p)
                    assert a*p*b==x
                    if b>=a and b*a>=2*p:
                        assert b<(y+1)*(y+1) and p*a>2*W
                        cells.append((a,p,b,x))
    cells.sort()
    code=sha256()
    for cell in cells:
        code.update(("%d %d %d %d\n"%cell).encode())
    assert code.hexdigest()==row["rows_sha256"] and len(cells)==row["cap2Card"]
    assert {str(k):v for k,v in Counter(Counter(c[3] for c in cells).values()).items()}==row["fibers"]
    vals=[c[2] for c in cells]
    assert sum(ps[bisect_right(ps,v)-1]==v for v in vals)==row["spill4"]
    assert row["max_b"]==max(vals)<row["wall"]==(y+1)*(y+1)
    assert F(*row["wall_error"])==F(-len(vals),row["wall"])
    ex=row["example"]
    x=ex["x"]
    assert (ex["a"],ex["p"],ex["b"],x) in cells and (ex["wave"],ex["slot"])==divmod(x,W)
    assert divmod(U,ex["a"])==(ex["t_wave"],ex["r_slot"]) and U-x==ex["rem"]==U%(ex["m"]*ex["p"]*ex["a"])
    assert ex["mid"]==[p for p in ps[n+1:bisect_right(ps,y)] if ex["b"]%p==0]
    return vals


def matrix(row, form, vals, ps):
    # Direct membership, rational columns, pairwise intersections of physical b-bitmaps.
    n,W,t,y=(row[k] for k in ("n","W","t","y"))
    cut=form["cut"]
    L=t*W
    U=(t+2)*W-1
    A=len(vals)
    bank=ps[:bisect_right(ps,y)]
    D={}
    for d in range(1,cut+1):
        S=[p for p in bank if d%p==0]
        if prod(S)==d and all(p>ps[n] for p in S):
            D[d]=S
    col={d:F(1,prod(p-1 for p in S)) for d,S in D.items()}
    G=sum(col.values())
    w={d:(1-2*(len(D[d])%2))*d*sum(col[e] for e in D if e%d==0)/G for d in D}
    assert len(D)==form["support"] and len(D)*len(D)==form["ordered"] and G==F(*form["G"])
    # The diagonal column identity checks the optimizer independently.
    for d in D:
        assert sum(w[e]/e for e in D if e%d==0)==(1-2*(len(D[d])%2))*col[d]/G
    mask={d:int.from_bytes(bytes(b%d==0 for b in vals),"little") for d in D}
    weights=defaultdict(F)
    multiplicity=Counter()
    raw=tri=F(0)
    hits={}
    ranks={}
    for d in D:
        for e in D:
            m=d*prod(p for p in D[e] if d%p)
            ranks[m]=len(set(D[e]+D[d]))
            c=w[d]*w[e]
            weights[m]+=c
            multiplicity[m]+=1
            h=(mask[d]&mask[e]).bit_count()
            assert hits.setdefault(m,h)==h
            term=c*(h-F(A,m))
            raw+=term
            tri+=abs(term)
    assert 1/G==sum(c/m for m,c in weights.items())==F(*form["inverseG"])
    assert len(hits)==form["image"]
    # Count short unit clips by exact prefix-coset deletion on the quotient.
    divs=[(1,1)]
    for p in ps[:n+1]:
        divs.extend([(p*d,-s) for d,s in divs])
    tally=Counter()
    sha=sha256()
    small=large=grouped=upper=control=F(0)
    ratios=[None,None]
    pos=0
    for m,c in sorted(weights.items()):
        Z=sum(s*(U//(m*d)-(L-1)//(m*d)) for d,s in divs)
        h=hits[m]
        side=int(m>y)
        assert h<=(2-side)*Z and m<(y+1)*(y+1)
        if Z and (not ratios[side] or F(h,Z)>F(*ratios[side][:2])):
            ratios[side]=[h,Z,m]
        j=ranks[m]
        tally[j,multiplicity[m],prod([3]*j)]+=1
        num=c*form["weight_denominator"]
        assert num.denominator==1
        sha.update(("%d %d %d %d %d\n"%(m,num.numerator,h,Z,multiplicity[m])).encode())
        term=c*(h-F(A,m))
        grouped+=abs(term)
        if side:
            large+=term
            upper+=max(c,0)*Z-c*F(A,m)
            control+=max(c,0)*2*Z-c*F(A,m)
            pos+=int(c>0)
        else:
            small+=term
    assert sha.hexdigest()==form["matrix_sha256"]
    assert [[*k,v] for k,v in sorted(tally.items())]==form["collision_histogram"]
    assert ratios==form["fiber_ratios_A_Z_m"]
    assert sum(m<=y for m in hits)==form["bands"]["small"]
    assert sum(m>y for m in hits)==form["bands"].get("large",0)
    assert pos==form["bands"].get("large_positive",0)
    assert small==F(*form["small"]) and large==F(*form["large"])
    assert raw==small+large==F(*form["signed"]) and raw+A/G==F(*form["form"])
    assert A/G==F(*form["main"])
    assert tri==F(*form["EFT_OFF"]["weighted_triangle"]) and grouped==F(*form["EFT_ON"]["grouped_triangle"])
    assert upper==F(*form["EFT_ON"]["large_centered_upper"]) and control==F(*form["EFT_OFF"]["large_centered_upper"])
    assert tri-grouped==F(*form["saved_triangle"])
    assert sum(2*w[p]*w[p]*abs(hits[p]-F(A,p)) for p in D if len(D[p])==1)==F(*form["prime_credit"])
    assert (F(*form["reduction_factor"])==tri/grouped if grouped else form["reduction_factor"] is None)
    assert (raw<=A/G)==form["tail98_at_cut"]
    assert (A/G+min(A/G,grouped,small+upper)<row["blockPure"])==form["tail99_at_cut"]
    assert (A/G+raw<row["blockPure"])==form["exact_budget"]
    assert (A/G+grouped<row["blockPure"])==form["grouped_budget"]


def check_stage_three(data,ps):
    # Generate terminals first. Accumulate wave columns before taking adjacent pairs.
    domain=data["domains"][1]
    n=domain["n"]
    W,end,lo=(domain[k] for k in ("W","end","lo"))
    y,z=data["stages"][0]["y"],data["stages"][0]["z"]
    U=(end+2)*W-1
    cols=[Counter() for _ in range(end+2)]
    mid=list(ps[n+1:bisect_right(ps,y)])
    for b in range(y+1,(y+1)*(y+1)):
        if any(b%q==0 for q in ps[:n+1]):
            continue
        S=tuple(p for p in mid if b%p==0)
        assert len(S)<=2
        for a in ps[bisect_right(ps,y):bisect_right(ps,b)]:
            ab=a*b
            if (z+1)*ab>U:
                break
            start=bisect_right(ps,max(z,(lo*W-1)//ab))
            stop=bisect_right(ps,min(ab//2,U//ab))
            for p in ps[start:stop]:
                cols[p*ab//W][S]+=1
    M={}
    P={}
    nr=0
    for t in range(lo,end+1):
        j=isqrt(t*W)
        if j*j<t*W and (t+2)*W<=(j+1)*(j+1):
            P[t]=bisect_right(ps,(t+2)*W-1)-bisect_right(ps,t*W-1)
            M[t]=P[t]-cols[t][()]-cols[t+1][()]
            nr+=cols[t].total()+cols[t+1].total()
    trough=[t for t in M if M.get(t-1,M[t]+1)>M[t]<=M.get(t+1,M[t])]
    target=data["stage3"]
    assert (len(M),len(trough),nr)==tuple(target[k] for k in ("fresh","troughs","rows"))
    assert target["distinct_cut_classes"]==[1]+mid
    # Every support at this stage contains only 1 and individual primes.
    for c in [1]+mid:
        subset=[p for p in mid if p<=c]
        G=1+sum((F(1,p-1) for p in subset),F(0))
        w={p:-F(p,p-1)/G for p in subset}
        charges={}
        passed=0
        slack=[]
        for t in trough:
            form=F(0)
            freq=cols[t]+cols[t+1]
            for hits,k in freq.items():
                if hits not in charges:
                    v=1+sum(w.get(p,0) for p in hits)
                    charges[hits]=v*v
                form+=k*charges[hits]
            assert form*G<=2*freq.total()
            passed+=int(form<P[t])
            if c==11:
                slack.append(P[t]-form)
        assert passed==target["exact_form_passes"][str(c)]
        if c==11:
            assert min(slack)==target["tail99_min_margin"]>0
    assert target["tail99_witness_cut"]==11
    assert target["tail98_over_troughs"]==target["tail99_over_troughs"]==len(trough)
    print("Stage 3 terminal-first exact scan PASS",len(trough),"troughs",nr,"rows",flush=True)


def reject(s):
    raise ValueError(s)


def check(path):
    assert __debug__
    with open(path,"rb") as f:
        data=json.load(f,parse_float=reject,parse_constant=reject)
    assert data["mission"]=="P4-LEG-V350B-TAIL98-LARGE-LCM-SPLIT" and data["all_checks_ok"]
    rows=data["stages"]
    assert [d["n"] for d in rows]==list(range(3,8))
    assert [d["t"] for d in rows]==[42918,811944,18306703,413851892,9587896482]
    assert [d["n"] for d in data["domains"]]==list(range(2,7))
    ps=bank_to(isqrt(max((r["t"]+2)*r["W"]-1 for r in rows)))
    assert ps[-1]==data["bank_max"] and len(ps)==data["prime_bank_card"]
    for d in data["domains"]:
        audit_domain(d,ps)
        print("Fresh-domain check",d["n"],d["fresh"],flush=True)
    check_stage_three(data,ps)
    for row in rows:
        vals=block(row,ps)
        y=row["y"]
        assert [r["cut"] for r in row["forms"]]==[isqrt(y),isqrt(isqrt(y*y*y))]
        for form in row["forms"]:
            matrix(row,form,vals,ps)
        print("Placed cells and rational matrices PASS",row["n"],len(vals),flush=True)


if __name__=="__main__":
    check(sys.argv[1] if len(sys.argv)>1 else "receipt_v350b.json")
