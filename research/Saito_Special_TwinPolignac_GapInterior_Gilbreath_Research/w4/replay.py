"""Recompute both independent sieves, the two absorber proofs and physical controls."""
import csv, hashlib, json, math, os, subprocess, tempfile
from bisect import bisect_right
from concurrent.futures import ThreadPoolExecutor
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
RECEIPTS=ROOT/"receipts"

def digest(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def dump(name,o):
    (RECEIPTS/name).write_text(json.dumps(o,indent=2,sort_keys=True)+"\n")
def guard():
    rows=(ROOT/"FORECAST_COMMITMENTS.txt").read_text().splitlines()
    for i in range(1,9):
        p=ROOT/"forecasts"/f"F{i}.json";h=digest(p)
        assert any(h in line and p.name in line for line in rows),f"missing F{i} seal"

def execute(args,threads=1):
    subprocess.run(list(map(str,args)),check=True,env={**os.environ,"OMP_NUM_THREADS":str(threads)})

def representations(n):
    ga=[];ei=[]
    for a in range(1,math.isqrt(n)+1):
        b=math.isqrt(n-a*a)
        if a*a+b*b==n:ga.append((a,b))
    for a in range(1,math.isqrt(4*n//3)+1):
        d=4*n-3*a*a;s=math.isqrt(d)
        if s*s==d:
            for z in sorted({a-s,a+s}):
                if not z%2 and 0<=z//2<a:ei.append((a,z//2))
    return ga,ei

def controls(base):
    shells=[31,100,190,198,316,500,1000,2000,3161]
    def prime(p):
        return p>=2 and all(p%q for q in base[:bisect_right(base,math.isqrt(p))])
    out=[]
    for n in shells:
        L=n*n;U=L+2*n;d={}
        for q in base:
            if q*q*5>U:break
            if q<5:continue
            s=q*q
            for p in range(L//s+1,U//s+1):
                m=p*s
                if p<5 or p==q or not prime(p):continue
                a,b=representations(m)
                ap=[xy for xy in a if math.gcd(*xy)==1]
                bp=[xy for xy in b if math.gcd(*xy)==1]
                if q%4==3:assert not ap
                if q%3==2:assert not bp
                if m%12==11:assert not a and not b
                if m%12==5:assert not b
                if m%12==7:assert not a
                if m in (39401,36163):
                    assert (len(a),len(ap))==(2,0) if m==39401 else (len(b),len(bp))==(2,0)
                assert m not in d
                d[m]=[p,q,m%12,len(a),len(ap),len(b),len(bp)]
        out.append({"N":n,"max_address":U,"samples":[[m,*v] for m,v in sorted(d.items())]})
    return out

def main():
    guard();RECEIPTS.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory() as name:
        t=Path(name)
        def compile_one(src):
            execute(["g++","-std=c++17","-O3","-fopenmp","-march=native",HERE/(src+".cpp"),"-o",t/src])
        with ThreadPoolExecutor(3) as ex:list(ex.map(compile_one,["wheel","independent","shock"]))
        # Four jobs with a fixed small thread budget. Only temporary prime lists
        # are shared between the primary square-immunity and shock checks.
        with ThreadPoolExecutor(4) as ex:
            jobs=[ex.submit(execute,[t/engine,cmd,t/(engine+"_"+cmd)],threads)
                  for engine,cmd,threads in [("wheel","shells",2),("independent","shells",2),("wheel","tables",1),("independent","tables",2)]]
            for job in jobs:job.result()
        expected=t/"wheel_shells";other=t/"independent_shells"
        assert expected.read_bytes()==other.read_bytes()
        rows=[tuple(map(int,a)) for a in csv.reader(expected.open())]
        assert [r[0] for r in rows]==list(range(10,100001))
        detail=RECEIPTS/"w4_shells.csv"
        detail.write_bytes(b"N,twin2,cousin4,consecutive6\n"+expected.read_bytes())
        with localcontext() as ctx:
            ctx.prec=45
            zeros={d:[r[0] for r in rows if r[i]==0] for i,d in enumerate(("twin2","cousin4","consecutive6"),1)}
            bands=[]
            for l,h in [(10,124),(125,1000),(1001,10000),(10001,50000),(50001,100000)]:
                rr=rows[l-10:h-9];res={}
                for i,key in enumerate(("twin2","cousin4","consecutive6"),1):
                    low=min(r[i] for r in rr)
                    where=[r[0] for r in rr if r[i]==low];n=Decimal(where[0])
                    hl=2*Decimal("0.6601618")*2*n/(2*n.ln())**2
                    res[key]={"minimum":low,"all_minimizers":where,"HL_twin_baseline_at_first":str(hl.quantize(Decimal(".0001")))}
                bands.append({"N":[l,h],"species":res})
        primary=(t/"wheel_tables").read_text().splitlines();ind=(t/"independent_tables").read_text().splitlines()
        locks=[list(map(int,l.split()[1:])) for l in primary if l.startswith("lock ")]
        assert locks==[list(map(int,l.split()[1:])) for l in ind if l.startswith("lock ")]
        assert [r[2] for r in locks[:4]]==[15,35,65,95] and locks[-1][1]==50847534
        ps=[int(l.split()[1]) for l in primary if l.startswith("p ")]
        (t/"early").write_text("\n".join(map(str,ps)));execute([t/"shock",t/"early",t/"shocks"])
        shocks=[list(map(int,l.split())) for l in (t/"shocks").read_text().splitlines()]
        assert [r[3] for r in shocks[:3]]==[82,112,212]
        with localcontext() as ctx:
            ctx.prec=40
            shock_rows=[{"n":n,"p_at_index_zero_based":p,"original_gap":g,"minimum_even_breaking_shock":c,"gcrit_per_n":str(Fraction(c,n)),
                         "unchanged_head_at_first_possible_arrival":head==1,
                         "heads_at_arrival_and_following_row":[head,following],
                         "even_shocks_tested":c//2,"full_triangle_crosschecks":check,"ln_p_squared":str((Decimal(p).ln()**2).quantize(Decimal(".000001"))),
                         "twice_sqrt_p":str((2*Decimal(p).sqrt()).quantize(Decimal(".000001")))}
                        for n,p,g,c,head,following,check in shocks]
        dump("w4_gilbreath.json",{"evidence_class":"RETROSPECTIVE_CONTROL","lock_rows":[{"X":x,"prime_count":count,"k_lock":k,"max_gap":m,"ratio":str(Fraction(k,m)),"verified_left_edge_rows":[1,count-1]} for x,count,k,m in locks],"shock_rows":shock_rows,"shock_horizon":"gap prefix [0,n+1] with one changed entry at index n; tested all k through the last available cell; all smaller positive even shocks cleared",
            "methods":["wheel-30 full rows with checkpoint maxima","odd-index bit sieve plus overlapping causal tiles with scaled even tail"],"crosscheck_discrepancies":0})
        rail=[list(map(int,l.split()[1:])) for l in primary if l.startswith("class ")]
        joint=[list(map(int,l.split()[1:])) for l in primary if l.startswith("joint ")]
        hetero=(2,6,30,210)
        assert all(not (pairs or gaps) or ((ch in (1,2))==(d in hetero)) for w,d,c,ch,pairs,gaps in joint)
        assert [c[-1] for c in rail if c[0]==30 and c[2]==0]==[1,2,4,3,6,6]
        splits=[]
        for w in (30,210):
            for d in (2,4,6,12,30,210):
                values=[r for r in joint if r[:2]==[w,d]]
                splits.append({"W":w,"d":d,"pair_bias_33_minus_11":sum((1 if r[3]==3 else -1 if r[3]==0 else 0)*r[4] for r in values),
                               "gap_bias_33_minus_11":sum((1 if r[3]==3 else -1 if r[3]==0 else 0)*r[5] for r in values),
                               "pair_sum":sum(r[4] for r in values),"gap_sum":sum(r[5] for r in values)})
        norm=controls(ps)
        assert {39401,36163}.issubset({r[0] for b in norm for r in b["samples"]})
        dump("w4_rails.json",{"evidence_class":"RETROSPECTIVE_CONTROL","X":10**9,"pair_source":"all p>=5, p+d<=X, gcd(p(p+d),W)=1","class_rows_W_d_vulnerable_arms_card":rail,"cell_rows_W_d_vulnerable_arms_chirality_pairs_gaps":joint,"chirality_order":["11","13","31","33"],"sum_and_bias":splits,
                              "R14_TP3_sample_columns":["m","p","q","m_mod12","gauss_all","gauss_coprime","eisen_all","eisen_coprime"],"R14_TP3_samples":norm})
        gap=[list(map(int,l.split()[1:])) for l in ind if l.startswith("gap ")]
        interiors=[list(map(int,l.split()[1:])) for l in ind if l.startswith("interior ")]
        lookup={(x,d):n for x,d,n in gap}
        for X,d,*v in interiors:
            assert v[0]==lookup[X,d]
            assert sum((-1)**i*sum(math.comb(j,i)*n for j,n in enumerate(v) if j>=i) for i in range(6))==v[0]
            if d==6:assert sum(v[2:])==0
            if d<=4:assert sum(v[1:])==0
            if d==12:assert sum(v[4:])==0 and v[3]>0
        dump("w4_independent_gaps.json",{"evidence_class":"RETROSPECTIVE_CONTROL","scope":"lower p>=5, upper endpoint<=X","D_X_d_count":gap,"hist_X_d_r0_to_r5":interiors})
        dump("w4_survival.json",{"evidence_class":"CERTIFIED_FINITE","both_endpoints_in_open_square_shell":True,"shells":len(rows),"HL_comparison":{"evidence_class":"OPEN","C2_display":"0.6601618","formula":"2*C2*2N/(2 ln N)^2; reported for context at the first minimum, not used to certify a count"},"all_zero_shells":zeros,"minima":bands,
             "independent_receivers":["wheel30 sequential adjacent primes in contiguous batches","odd bits at offsets 1,2,3 with interior veto at gap six"],"all_rows_verified":True,"csv_sha256":digest(detail)})
if __name__=="__main__":main()
