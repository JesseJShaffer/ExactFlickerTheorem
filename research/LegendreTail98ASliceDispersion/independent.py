"""Independent cross-check. No imports from the evaluator and no supplied prime table."""
from array import array
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt, prod
import json
import sys
from pathlib import Path
from math import lcm

HOME = Path(__file__).resolve().parent
SURVEY = HOME.parent/"v3_50A_Legendre_Tail98_Dispersion_Survey5_Lab"/"receipt_v3_50A.json"
SHA = "f7b2c59e4baee45512790838f61dc0cd8d86e32800ef8209d10e64b2293d44f8"
SC = 1000000000000

# Independent 6j±1 rails and reverse physical join adapted from v3.50B.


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


def block(row,ps,check=True):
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
    depth=bytearray(size)
    left=bytearray(size)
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
                elif p<=z and base[k]:
                    depth[k]+=1
                    if p<=y:
                        left[k]=1
                elif p>z and base[k]:
                    if one[k]:
                        assert not two[k]
                        two[k]=p
                    else:
                        one[k]=p
    P=pure.count(1)
    if check:
        assert P==row["blockPure"] and base.count(1)-P==row["shadow"]
    assert base.count(1)==2*prod(p-1 for p in ps[:n+1])
    if check:
        h=row["head"]
        early=sum(depth)
        un=depth.count(0)
        extra=early-(size-un)
        assert h["earlyGridHits"]==early and h["earlyExtra"]==extra
        assert h["headSupply"]==base.count(1)+extra
        near=late=leaks=wide=0
        for j,p in enumerate(one):
            if not p or left[j]:
                continue
            x=L+3*j+(1 if j%2==0 else 2)
            for v in (p,two[j]):
                if v and v*v<=x:
                    assert x%v==0
                    late+=1
                    leak=bool(depth[j])
                    leaks+=leak
                    if x>=2*v*v:
                        wide+=leak
                    else:
                        near+=not leak
        assert (late+early,leaks,wide,near)==(h["headBill"],h["headSpill"],h["wideSpill"],h["nearPairs"])
        assert h["splitBill"]==early+late-leaks+wide
        assert h["signedMargin"]==h["headSupply"]-h["splitBill"]==P-wide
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
    spill=sum(ps[bisect_right(ps,b)-1]==b for a,p,b,x in cells)
    if not check:
        return P-spill
    assert spill==row["head"]["wideSpill"]
    cells.sort()
    code=sha256()
    for cell in cells:
        code.update(("%d %d %d %d\n"%cell).encode())
    assert code.hexdigest()==row["cells_sha256"] and len(cells)==row["cap2Card"]
    ex=row["example"]
    x=ex["x"]
    assert (ex["a"],ex["p"],ex["b"],x) in cells and (ex["wave"],ex["slot"])==divmod(x,W)
    assert divmod(U,ex["a"])==(ex["t_wave"],ex["r_slot"]) and U-x==ex["rem"]==U%(ex["m"]*ex["p"]*ex["a"])
    assert ex["mid"]==[p for p in ps[n+1:bisect_right(ps,y)] if ex["b"]%p==0]
    assert ex["quotient"]==ex["b"]
    return cells


def frac(parts):
    return F(*(int(c,0) if isinstance(c,str) else c for c in parts))


def compact(x):
    if max(abs(x.numerator),x.denominator)<int("1"+"0"*180):
        return x
    num=(abs(x.numerator)*SC+x.denominator//2)//x.denominator
    return F(num if x>=0 else -num,SC)


def up(x):
    return F(-((-x.numerator*SC)//x.denominator),SC)


def root_up(x):
    assert x>=0
    a=isqrt(x.numerator*SC*SC//x.denominator)
    return F(a+(a*a*x.denominator!=x.numerator*SC*SC),SC)


def matrix(row,form,cells,ps):
    n,y,cut,P=row["n"],row["y"],form["cut"],row["blockPure"]
    N=len(cells)
    primes=ps[:bisect_right(ps,y)]
    D={}
    for d in range(1,cut+1):
        factors=[p for p in primes if d%p==0]
        if prod(factors)==d and all(p>ps[n] for p in factors):
            D[d]=factors
    col={d:F(1,prod(p-1 for p in factors)) for d,factors in D.items()}
    G=sum(col.values())
    w={d:(1-2*(len(D[d])%2))*d*sum(col[e] for e in D if e%d==0)/G for d in D}
    for d in D:
        assert sum(w[e]/e for e in D if e%d==0)==(1-2*(len(D[d])%2))*col[d]/G
    exact={k:frac(q) for k,q in form["exact"].items()}
    assert len(D)==form["support"] and G==exact["G"] and cut<=y
    # Form the ordered pair tensor before grouping. No weights from the evaluator.
    den=lcm(G.numerator,*(v.denominator for v in w.values()))
    wi={d:int(v*den) for d,v in w.items()}
    base=den*den
    center=base*G.denominator//G.numerator
    weights=defaultdict(int)
    for d in D:
        for e in D:
            weights[lcm(d,e)]+=wi[d]*wi[e]
    assert len(weights)==form["moduli"] and weights[1]==base
    # Index by b and attach every support divisor, reversing the evaluator's join.
    divs={b:[1] for a,p,b,x in cells}
    end=max(divs)+1
    for d in D:
        if d==1:
            continue
        for v in range(d,end,d):
            if v in divs:
                divs[v].append(d)
    N_a,N_p,E_a,E_p=(Counter() for _ in range(4))
    by_m=defaultdict(Counter)
    row_diag=0
    for a,p,b,x in cells:
        ds=divs[b]
        hit=sum(wi[d] for d in ds)
        psi=hit*hit-center
        row_diag+=psi*psi
        N_a[a]+=1
        N_p[p]+=1
        E_a[a]+=psi
        E_p[p]+=psi
        for m in {lcm(d,e) for d in ds for e in ds}:
            by_m[m][a]+=1
    assert by_m[1]==N_a and len(N_a)==form["active_a"] and len(N_p)==form["active_p"]
    # Center every modulus, including zero-hit columns. Transposed second moments.
    mult=lcm(*N_a.values())
    rad=prod(p for p in primes if ps[n]<p<=cut)
    sum2=sum(s*s for s in N_a.values())
    diag=wdiag=mass=err=grouped=norm=energy=0
    for m,weight in weights.items():
        assert weight%m==0 and rad%m==0
        lam=weight//m
        mass+=lam
        if m==1:
            continue
        hit=by_m.get(m,{})
        c=sum(hit.values())
        diff=m*c-N
        err+=lam*diff
        grouped+=abs(lam*diff)
        s=sum2
        s_w=(N-2*m*c)*mult
        for a,k in hit.items():
            s+=m*k*(m*k-2*N_a[a])
            s_w+=m*m*k*k*(mult//N_a[a])
        assert s>=0 and s_w>=0
        sq=lam*lam
        diag+=sq*s
        wdiag+=sq*s_w
        norm+=m*sq
        energy+=diff*diff*(rad//m)
    assert mass==center and err==sum(E_a.values())==sum(E_p.values())
    assert exact["coherent"]==F(err,base) and exact["grouped"]==F(grouped,base)
    assert exact["main"]==N/G and exact["quadratic"]==N/G+F(err,base)
    def square(e,sizes):
        d=lcm(*sizes.values())
        return (F(sum(i*i for i in e.values()),base*base),
                F(sum(v*v*(d//sizes[i]) for i,v in e.items()),base*base*d))
    s,ws=square(E_a,N_a)
    sp,wsp=square(E_p,N_p)
    assert s==exact["a_sq"] and ws==exact["a_weighted_sq"]
    assert exact["row_diag"]==F(row_diag,base*base)
    assert F(diag,base*base)==exact["a_diag"]==s-exact["a_offDiag"]
    assert F(wdiag,mult*base*base)==exact["a_weighted_diag"]==ws-exact["a_weighted_offDiag"]
    assert exact["m_weight_norm"]==F(norm,base*base) and exact["m_error_energy"]==F(energy,rad)
    cs=dict(a=s*len(N_a),a_wt=N*ws,p=sp*len(N_p),p_wt=N*wsp,m_wt=F(norm*energy,base*base*rad))
    for k,v in cs.items():
        assert v==frac(form["cs_squared"][k]) and v>=F(err*err,base*base)
        assert frac(form["cs_over_P_upper"][k])==root_up(v/(P*P))
        assert frac(form["main_plus_upper_over_P"][k])==N/G/P+root_up(v/(P*P))
    B=exact["B"]
    assert B==P*root_up(N*ws/(P*P)) and B*B>=N*ws and B>=0
    assert exact["slack"]==P-N/G-B>0 and N*ws<(P-N/G)*(P-N/G)
    u=row["U"]
    assert frac(form["p_scaled_upper"])==root_up(cs["p_wt"]/u)
    def twelve(x):
        s=x*x*x
        return s*s*s*s
    threshold=cs["a_wt"]*G
    aa=frac(form["a_scaled_upper"])
    test=threshold*threshold*threshold/(u*u)
    assert twelve(aa-F(1,SC))<test*test/u<=twelve(aa)
    return exact


def compare(row,form,ref):
    assert (ref["n"],ref["t"],ref["W"],ref["blockPure"],ref["cap2Card"],ref["spill4"])==(
        row["n"],row["t"],row["W"],row["blockPure"],row["cap2Card"],row["head"]["wideSpill"])
    P=row["blockPure"]
    f=ref["d_cut_sweep"]["y_full" if form["cut"]==row["y"] else "y_3_4"]
    assert (f["D_cut"],f["D_card"],f["lcm_image_card"])==(form["cut"],form["support"],form["moduli"])
    x={k:frac(q) for k,q in form["exact"].items()}
    s=f["type2_bilinear_dispersion"]
    assert (s["a_active_slices"],s["p_active_slices"])==(form["active_a"],form["active_p"])
    assert frac(f["G_exact"])==compact(x["G"])
    for a,b in (("main","main"),("quad","quadratic"),("coh_err","coherent")):
        assert frac(f[a+"_over_P"])==compact(x[b]/P), (a,row["n"])
    assert frac(f["grouped_tri_over_P"])==up(x["grouped"]/P)
    assert frac(f["main_plus_grouped_tri_over_P"])==compact(x["main"]/P+up(x["grouped"]/P))
    assert frac(s["CS_a_diag_only_over_P"])==root_up(x["row_diag"]*form["active_a"]/(P*P))
    for k in ("a","a_wt","p","p_wt","m_wt"):
        assert frac(s["CS_"+k+"_over_P"])==frac(form["cs_over_P_upper"][k]),(k,row["t"])
        if k!="p":
            assert frac(s["main_plus_CS_"+k+"_over_P"])==compact(frac(form["main_plus_upper_over_P"][k]))
    assert frac(s["CS_m_l2_weight_norm"])==up(x["m_weight_norm"])
    assert frac(s["CS_m_l2_err_mean_over_N"])==up(x["m_error_energy"]/((form["moduli"]-1)*row["cap2Card"]))
    return True


def reject_float(s):
    raise ValueError(s)


def survey(data):
    raw=SURVEY.read_bytes()
    assert sha256(raw).hexdigest()==SHA
    ref=json.loads(raw,parse_float=reject_float,parse_constant=reject_float)
    by_t={r["t"]:r for r in ref["track_1_tail98_lcm_grouping_and_dispersion"]
          ["trough_and_fresh_dcut_sweeps"].values()}
    heads=ref["track_2_tail99_blockpure_anatomy_and_floors"]["candidate_B_and_C_shadow_parity_and_head_balance"]
    checked=0
    head_count=0
    for r in data["stages"]:
        n,t=r["n"],r["t"]
        ref=by_t[t]
        label="n%d_t%d"%(n,t)
        if label in heads:
            h=heads[label]["cofactor_head_balance"]
            for k in ("earlyGridHits","earlyExtra","S_card","splitBill","headSupply"):
                assert h[k]==r["head"][k]
            assert h["shieldSpill"]==r["head"]["wideSpill"]
            assert h["headSupply_minus_splitBill"]==r["head"]["signedMargin"]
            head_count+=1
        for f in r["forms"]:
            if (n,t,f["cut"])==(7,9587896483,6147):
                assert "y_full" not in ref["d_cut_sweep"]
                continue
            checked+=int(compare(r,f,ref))
    assert checked==8 and head_count==5
    return f"Survey {SHA}. Exact published rational parity on {checked} overlapping cutoffs and {head_count} head tables."


def verify(data):
    assert data["mission"]=="P4-LEG-V351B-ASLICE-DISPERSION"
    starts=[(3,42918),(4,811944),(5,18306703),(6,413851891),(6,413851892),(7,9587896482),(7,9587896483)]
    assert [(r["n"],r["t"]) for r in data["stages"]]==starts
    ps=bank_to(isqrt(9587896486*9699690-1))
    assert len(ps)==data["prime_bank_card"] and ps[-1]==data["bank_max"]
    margins={}
    count=0
    for r in data["stages"]:
        n,t,W,Y=r["n"],r["t"],r["W"],r["y"]
        cells=block(r,ps)
        assert r["U"]==(t+2)*W-1 and len(cells)==r["cap2Card"]
        margins[n,t]=r["head"]["signedMargin"]
        assert [f["cut"] for f in r["forms"]]==[isqrt(isqrt(Y*Y*Y))]+([Y] if n==7 else [])
        for f in r["forms"]:
            matrix(r,f,cells,ps)
            count+=1
        del cells
        print("Reverse join and rational moments PASS",n,t,flush=True)
    for r in data["stages"]:
        n,t,W=r["n"],r["t"],r["W"]
        assert set(r["adjacent_fresh_margins"])=={str(t-1),str(t+1)}
        for i in (t-1,t+1):
            assert i<=(9*W*ps[n+1]*ps[n+1]+3)//4
            if (n,i) not in margins:
                margins[n,i]=block(dict(r,t=i),ps,False)
            assert margins[n,i]==r["adjacent_fresh_margins"][str(i)]
        assert r["dualTrough"]==(margins[n,t-1]>margins[n,t]<=margins[n,t+1])
    assert [r["n"] for r in data["stages"] if r["dualTrough"]]==list(range(3,8))
    assert count==9 and len(margins)==17
    print("PASS. Seven dual blocks, 17 fresh margins, nine support tests, zero JSON floats.")
    print(survey(data))


if __name__=="__main__":
    assert __debug__
    data=json.loads((HOME/"receipt_v351b.json").read_bytes(),parse_float=reject_float,parse_constant=reject_float)
    verify(data)
