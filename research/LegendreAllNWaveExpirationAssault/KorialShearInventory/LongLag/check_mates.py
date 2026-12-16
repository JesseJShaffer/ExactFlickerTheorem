"""Independent mixed-shear return from physical rows, quotient digits and odd clipping."""
from collections import Counter
from itertools import combinations
from math import isqrt
from pathlib import Path
import sys

PARENT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(PARENT))
from check_inventory import pulse, record_rows


def clipped(hi, p, q):
    a = hi//q//p
    return max(0, a-1+a%2)


def reflect(n, data, ref, audit):
    b, s, z, _, _, _, high, _, bank, rows, digits, _ = data
    lo, hi = n*n, n*n+2*n
    counts = Counter()
    D = [p for p in bank if p<=b]
    H = [p for p in bank if p>z]
    example = {}
    for p in bank:
        if not b < p <= z:
            continue
        starts = []
        cells = {}
        physical = set()
        for i in rows.get(p, ()):
            x = lo+i
            u = x//p
            qs = [j for j in digits[i] if j>z]
            assert len(qs)==high[i]
            if len(qs)==2:
                physical.add(u)
            for q in qs:
                # Disjoint supports. The mixed address is read via the lifted endpoint.
                assert q not in cells
                w = clipped(hi, p, q)
                d = p*q
                e = hi-x
                assert x==d*w and pulse(d,x) and pulse(p*w,x) and u==q*w
                assert d>n and p*w>n and 0<w<=n and w%2 and 0<=e<2*n
                v, r = divmod(hi,d)
                assert r==hi%q + q*(hi//q%p)
                assert divmod(hi,v)==(d+r//v,r%v)
                assert divmod(hi,w)==(d+e//w,e%w)
                assert divmod(hi,p*w)==(q+e//(p*w),e%(p*w))
                assert clipped(hi,p,w)==q and v-w==e//d
                left, right = e//d, e//(p*w)
                assert max(left,right)<=1
                assert min(left,right)==0
                if q<=w:
                    assert 2*n < p*w and hi//(p*w)==q
                if 2*(b+1)<=p:
                    assert 2*n < d and left==0
                    counts["strip_free"]+=1
                cells[q]=w
                counts["carry"+str(left)+str(right)]+=1
                counts["naive_loses"]+=hi//v!=d
                counts["max_rebase"]=max(counts["max_rebase"],e//w)
                counts["fixed"]+=q==w
                if q==w:
                    assert high[i]==1
                if q<w and w>z and w in digits[i]:
                    starts.append(q)
                if n==80 and p==11 and q==19:
                    example["turn"]=dict(x=x,offset=i,slot=divmod(x,30),p=p,q=q,u=u,w=w,
                      U=hi,quotient_residue=(v,r),return_at_w=divmod(hi,w),
                      return_at_pw=divmod(hi,p*w),mate=clipped(hi,p,w))
        ks=sorted(cells)
        assert all(cells[q]>cells[r] for q,r in zip(ks,ks[1:]))
        assert {q*cells[q] for q in starts}==physical and len(starts)==len(physical)
        assert all(cells[cells[q]]==q for q in starts)
        assert 2*len(starts)==sum(w in cells and w!=q for q,w in cells.items())
        # Sweep from every negative start to every smaller upper key, including empty cells.
        for r in starts:
            c=cells[r]
            y=p*r*c
            tests=raw=success=0
            for q in H:
                if q>=r:
                    break
                tests+=1
                d=p*q
                j,rem=divmod(hi-y+p*(r-q)*(c-q),2*d)
                a=c+r-q+2*j
                assert d*a+rem==hi and a==clipped(hi,p,q)
                if rem>=2*n:
                    assert q not in cells
                    continue
                same = p*(r-q)*(c-q) < y-lo
                assert same == (j==0)
                counts["same_in_clip"]+=same
                raw+=1
                eligible=all(not pulse(l,a) for l in D)
                assert eligible==(q in cells)
                if eligible:
                    assert cells[q]==a
                    success+=1
                    counts["same_eligible"]+=same
                    if n==210 and (p,q,r)==(7,59,71):
                        example["encounter"]=dict(p=p,q=q,r=r,a=a,c=c,x=d*a,y=y,
                            D=hi-y+p*(r-q)*(c-q),steps=j,remainder=rem)
            counts["tested"]+=tests
            counts["in_clip"]+=raw
            counts["screened"]+=success
            counts["zero_lower_neighbor"]+=not success
            counts["none_available"]+=not tests
            counts["phase_empty"]+=bool(tests) and not raw
            counts["bank_empty"]+=bool(raw) and not success
            if tests and not success:
                example.setdefault("miss",[n,p,r,c,y,tests,raw])
        counts["edges"]+=len(ks)
        counts["starts"]+=len(starts)
        counts["nonempty"]+=bool(starts)
        counts["reversals"]+=max(0,len(ks)-1)
        # Test every pair of negative starts and the larger set allowing composite mates.
        for group, keys in (("T",sorted(starts)), ("all",[q for q in ks if q<=cells[q]])):
            for q,r in combinations(keys,2):
                a,c=cells[q],cells[r]
                assert q<r<=c<a and p*q>n
                dq, dw=r-q,a-c
                assert dw>=dq and (dw>dq or p*dq*dq<2*n)
                # Recover the exact even shift of the two midpoints by one reciprocal read.
                drift, rem=divmod(dq*(c-q),2*q)
                assert (dw-dq)%2==0
                j=(dw-dq)//2
                x,y=p*q*a,p*r*c
                assert y-x==p*(dq*(c-q)-2*q*j)
                assert j==drift+(y<x)
                assert (lo-x)//(2*p*q)<=(y-x)//(2*p*q)<=0
                assert j==(x-lo-1+p*dq*(c-q))//(2*p*q)
                assert (y-lo-1)==(x-lo-1+p*rem)%(2*p*q)
                counts[group+"_pairs"]+=1
                counts[group+"_equal"]+=dw==dq
                counts[group+"_strict_forced"]+=p*dq*dq>=2*n
                counts[group+"_borrow"]+=y<x
                if group=="T":
                    label = "equal" if dw==dq else ("forced" if p*dq*dq>=2*n else "strict")
                    if label not in example:
                        example[label]=[n,p,q,r,a,c,x,y,j]
    assert counts["edges"]==ref["grid"]["edges"]
    assert counts["starts"]==ref["short"]["B"]+ref["middle"]["B"]
    audit.update(mate_cell=counts["edges"],quotient_return_full=counts["edges"],
        mate_strict_reverse=counts["reversals"],mate_negative_count=counts["starts"],
        mate_encounter_iff=counts["tested"],no_double_carry=counts["edges"],
        beyond_carry_strip=counts["strip_free"],mate_gap_expands=counts["all_pairs"],mate_spacing=counts["T_pairs"])
    return dict(counts),example
