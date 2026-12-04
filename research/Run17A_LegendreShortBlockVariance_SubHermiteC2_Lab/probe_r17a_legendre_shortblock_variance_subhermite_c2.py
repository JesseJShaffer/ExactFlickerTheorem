"""Run 17A. Invoke with OPENBLAS_NUM_THREADS=1 and python3 -B."""
from bisect import bisect_right
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from decimal import Decimal, localcontext
from fractions import Fraction
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import sys

import mpmath as mp
import numpy as np

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parent
RAILS = (1, 5, 7, 11)
XS = (200, 500, 1000, 2000, 4000)
FAMILIES = ("xi", "zeta_Qi", "zeta_Qw")
PROFILES = {"quarter":"1/4", "midpoint":"57/200", "three_tenths":"3/10",
            "third":"1/3", "log_quarter":"1/4"}
PREVIOUS = next(RESEARCH.glob("Run16B_*/receipt_*.json"))
W2_PATH = next(RESEARCH.glob("Run14B_Full*/receipt_*w2.json"))
W3_PATH = next(RESEARCH.glob("Run14B_Full*/receipt_*w3.json"))
P16 = next(PREVIOUS.parent.glob("probe_*.py"))
P3 = next(W3_PATH.parent.glob("probe_*w3*.py"))


def load_module(path,name):
    spec = importlib.util.spec_from_file_location(name,path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def canonical(data):
    return json.dumps(data,sort_keys=True,separators=(",",":"),allow_nan=False).encode()


def widths(x):
    return {"sqrt":math.isqrt(x-1)+1,"log3":max(8,int(x/math.log(x)**3)),
            "log2":max(16,int(x/math.log(x)**2))}


def rat(x):
    return [hex(x.numerator),hex(x.denominator)]


def short(x):
    return mp.nstr(x,36)


def mp_value(x):
    return mp.mpf(x.numerator)/x.denominator if isinstance(x,Fraction) else x


def grids(maximum,primes):
    anchors = {}
    for name,seq in (("P",primes),("F",range(2,100))):
        a=[1]
        for step in seq:
            a.append(a[-1]*step)
            if a[-1]>maximum:
                break
        anchors[name]=a
    return anchors


def anchor_counts(levels,primes,op,receipts):
    """Count primes at past calibration endpoints on translated 720 wave copies."""
    slots,_ = op.build_wave0_coprime_slots(720,receipts)
    slots=np.array(slots,dtype=np.int64)
    maximum=max(levels)
    counts={a:sum(p<=a for p in (2,3,5)) for a in levels}
    block=128
    waves=maximum//720+1
    for first in range(0,waves,block):
        n=(720*np.arange(first,min(first+block,waves))[:,None]+slots).ravel()
        n=n[(n>5)&(n<=maximum)]
        found=[]
        for q in primes[3:]:
            if not n.size or q*q>n[-1]:
                break
            cut=n.searchsorted(q*q)
            if cut:
                found.append(n[:cut])
                n=n[cut:]
            wave,slot=np.divmod(n,720)
            aq,ar=divmod(720,q)
            carry,rem=np.divmod(wave*ar+slot,q)
            assert np.array_equal(n,q*(wave*aq+carry)+rem)
            receipts.wave_shear_live_carrier_checks+=len(n)
            receipts.b_pulse_and_tdm_checks+=len(n)
            n=n[op.b_pulse_z(q,n)==0]
        found.append(n)
        for a in levels:
            if a>=first*720:
                counts[a]+=sum(int(x.searchsorted(a,side="right")) for x in found)
    return counts


def shell_densities(n, t, prod, harmonic, anchors, counts):
    L=n*n
    R=(n+1)**2
    span=R-L-1
    mu={"additive":t*(1-harmonic),"product":t*prod}
    coords={}
    for name in ("P","F"):
        levels=anchors[name]
        i=bisect_right(levels,L)-1
        prev,lo=levels[i-1:i+1]
        completed=Fraction(counts[lo]-counts[prev],lo-prev)
        mantissa=Fraction(L-lo,lo)
        compressed=mantissa/(1+mantissa)
        coords[name]={"rank":i+int(name=="F"),"prev":prev,"anchor":lo,
                      "density":rat(completed),"mantissa":rat(mantissa),"compressed":rat(compressed)}
        mu["plog" if name=="P" else "flog"]=span*completed
    # A completed tile's influence is the remaining fraction 1-flickerCompress.
    # At the common left endpoint the normalized weights simplify to A_P/(A_P+A_F).
    a,b=coords["P"]["anchor"],coords["F"]["anchor"]
    mu["binocular"]=(a*mu["plog"]+b*mu["flog"])/(a+b)
    mu["li"]=mp.li(R)-mp.li(L)
    # Monotone integral bounds; directed Decimal ln with outward guard ulps.
    with localcontext() as ctx:
        ctx.prec=70
        bot=Fraction(ctx.next_minus(Decimal(L).ln()))
        top=Fraction(ctx.next_plus(Decimal(R).ln()))
    enclosure=(Fraction(R-L)/top,Fraction(R-L)/bot)
    assert mp_value(enclosure[0])<=mu["li"]<=mp_value(enclosure[1])
    return mu,enclosure,coords


def shell(n, primes, slots, op, receipts, common, anchors, counts):
    t, strikes, addr=op.generate_tz4_wave_raster(n,primes,slots,receipts)
    z=math.isqrt(n)
    qs=primes[bisect_right(primes,z):bisect_right(primes,n)]
    owned=Counter(v[0] for v in strikes.values() if v)
    clear={x for x in t if not strikes[x]}
    assert len(clear)+sum(owned.values())==len(t)
    assert {q%12 for q in qs}<=set(RAILS)
    cut=math.isqrt((n+1)**2//(z+1))
    hi_count=0
    for x in t:
        if strikes[x] and strikes[x][0]>cut:
            q=strikes[x][0]
            u=x//q
            assert u>q and (q**3>x) and op.tdm_endpoint_pulse(math.isqrt(u),u,primes,receipts)
            op.verify_wave_shear_carrier(720,*addr[x],q,u,0,receipts)
            hi_count+=1
    tsize=len(t)
    remaining=common
    total_debit=0
    series={"additive":[],"ordered":[]}
    for q in qs:
        step=common//q
        assert remaining%q==0
        first=remaining//q
        remaining-=first
        total_debit+=step
        for mode,expected in (("additive",step),("ordered",first)):
            series[mode].append((q,owned[q]*common-tsize*expected))
    mu,box,coords=shell_densities(n,tsize,Fraction(remaining,common),Fraction(total_debit,common),anchors,counts)
    for mode,center in (("additive","additive"),("ordered","product")):
        assert sum(x for _,x in series[mode])==(mu[center]-len(clear))*common
    payload={"N":n,"T":tsize,"prime_count":len(clear),"z4":z,"cut":cut,
             "actual_density_over_interior":rat(Fraction(len(clear),2*n)),
             "actual_density_on_T":rat(Fraction(len(clear),tsize)),
             "q_owner_counts":[[q,owned[q]] for q in qs],"high_LPF_semiprimes":hi_count,
             "prime_rail_counts":[sum(x%12==a for x in clear) for a in RAILS],
             "anchor_coordinates":coords,"li_bounds":list(map(rat,box)),
             "density":{k:(rat(v) if isinstance(v,Fraction) else short(v)) for k,v in mu.items()},
             "delta":{k:(rat(len(clear)-v) if isinstance(v,Fraction) else short(len(clear)-v)) for k,v in mu.items()}}
    return payload,mu,box,series,clear


def density_block(items,mode):
    centers=[it[1][mode] for it in items]
    dif=[it[0]["prime_count"]-m for it,m in zip(items,centers)]
    h=len(items)
    ss=sum(x*x for x in dif)
    worst=max(range(h),key=lambda j:abs(dif[j]))
    mn=min(centers)
    signed=sum(dif)
    cor=[]
    def pearson(a,b):
        a=[mp_value(x) for x in a]
        b=[mp_value(x) for x in b]
        am,bm=sum(a)/len(a),sum(b)/len(b)
        aa,bb=[x-am for x in a],[x-bm for x in b]
        norm=mp.sqrt(sum(x*x for x in aa)*sum(x*x for x in bb))
        return float(sum(x*y for x,y in zip(aa,bb))/norm) if norm else None
    for lag in range(1,5):
        cor.append(pearson(dif[:-lag],dif[lag:]))
    out={"V":float(ss/h),"worst_abs":float(abs(dif[worst])),"worst_N":items[worst][0]["N"],
         "min_mu":float(mn),"ceiling":float(mp.sqrt(mp_value(ss))),"ratio":float(mp.sqrt(mp_value(ss))/mp_value(mn)),
         "pass":bool(ss<mn*mn and mn>0),"lag_corr":cor,"union_residual":float(signed),
         "mean_squared_bias":float((signed/h)**2),"centered_variance":float(ss/h-(signed/h)**2),
         "union_average":float(signed/h),"union_sum_over_worst":float(abs(signed/dif[worst])) if dif[worst] else None}
    if isinstance(mn,Fraction):
        out["exact"]={k:rat(v) for k,v in (("V",ss/h),("min_mu",mn),("worst_abs",abs(dif[worst])),
                                             ("ratio_squared",ss/mn**2),("union_delta",signed))}
    else:
        # Enclose the gate against both directions of the li quadrature error.
        boxes=[(it[0]["prime_count"]-it[2][1],it[0]["prime_count"]-it[2][0]) for it in items]
        sslo=sum(0 if a<=0<=b else min(a*a,b*b) for a,b in boxes)
        sshi=sum(max(a*a,b*b) for a,b in boxes)
        low=sslo/min(it[2][1] for it in items)**2
        high=sshi/min(it[2][0] for it in items)**2
        assert high<1 if out["pass"] else low>=1
        out["ratio_squared_enclosure"]=[rat(low),rat(high)]
        out["V_36digits"]=short(ss/h)
    return out


def covariance(items,mode,P,pc):
    # All owner deviations have denominator P. Keep exact integer products even
    # where block membership changes at a square boundary.
    diag=total=0
    bands=[0,0,0]
    cross=[[0]*4 for _ in RAILS]
    sum_q=Counter()
    sum_rails=[0]*4
    rail_pair_cs=[0,0]
    ordered_cross=group_total=0
    for rec,_,_,series,_ in items:
        low=high=dl=dh=0
        rails=[0]*4
        rail_diag=[0]*4
        running=0
        for q,v in series[mode]:
            ordered_cross+=2*running*v
            running+=v
            i=RAILS.index(q%12)
            sum_q[q]+=v
            rails[i]+=v
            sq=v*v
            rail_diag[i]+=sq
            if q<=rec["cut"]:
                low+=v
                dl+=sq
            else:
                high+=v
                dh+=sq
        diag+=dl+dh
        total+=(low+high)**2
        bands[0]+=low*low-dl
        bands[1]+=2*low*high
        bands[2]+=high*high-dh
        for i in range(4):
            sum_rails[i]+=rails[i]
            for j in range(4):
                cross[i][j]+=rails[i]*rails[j]-(rail_diag[i] if i==j else 0)
        rail_pair_cs[0]+=4*sum(x*x for x in rails)
        rail_pair_cs[1]+=2*((rails[0]+rails[3])**2+(rails[1]+rails[2])**2)
        group_total+=((rails[0]+rails[3])+(rails[1]+rails[2]))**2
    h=len(items)
    den=h*P*P
    off=total-diag
    assert off==sum(bands)==sum(map(sum,cross))==ordered_cross
    assert total==group_total
    within_groups=sum(cross[i][j] for ij in ((0,3),(1,2)) for i in ij for j in ij)
    between=off-within_groups
    paired_diag=diag+within_groups
    assert paired_diag+between==total and total<=rail_pair_cs[1]<=rail_pair_cs[0]
    # Separate true population covariances from the requested uncentered moments.
    centered=[[h*cross[i][j]-sum_rails[i]*sum_rails[j]+
               (sum(v*v for q,v in sum_q.items() if q%12==RAILS[i]) if i==j else 0)
               for j in range(4)] for i in range(4)]
    centered_diag=h*diag-sum(v*v for v in sum_q.values())
    assert sum(map(sum,centered))+centered_diag==h*total-sum(sum_rails)**2
    def mean(x):return x/den
    exact={"total":hex(total),"diag":hex(diag),"off":hex(off),"bands":list(map(hex,bands)),
           "rail_matrix":[list(map(hex,row)) for row in cross],"rail_mean_sums":list(map(hex,sum_rails)),
           "centered_matrix":[list(map(hex,row)) for row in centered],
           "centered_diag":hex(centered_diag),"paired_diag":hex(paired_diag),"between":hex(between),
           "CS":list(map(hex,rail_pair_cs))}
    return {"total":mean(total),"diag":mean(diag),"off":mean(off),"sign":(off>0)-(off<0),
            "off_over_diag":off/diag,"repulsive_or_bounded":off<=0 or abs(off)<diag,
            "diag_le_pi":diag<=pc*den,"pi_X_plus_H":pc,"bands":list(map(mean,bands)),
            "largest_positive_band":("lo_lo","lo_hi","hi_hi")[max(range(3),key=bands.__getitem__)] if max(bands)>0 else None,
            "rail_matrix":[list(map(mean,row)) for row in cross],
            "centered_rail_matrix":[[v/(h*den) for v in row] for row in centered],
            "centered_diag":centered_diag/(h*den),"centered_off":sum(map(sum,centered))/(h*den),
            "centered_off_over_diag":sum(map(sum,centered))/centered_diag,
            "pair_grouping_total":mean(group_total),"grouping_reduces_total":group_total<total,
            "paired_diag":mean(paired_diag),"paired_between":mean(between),
            "CS_before_after":list(map(mean,rail_pair_cs)),"exact_numerators":exact}


def telescope(x,h,items,primes,op,ops):
    L=x*x
    R=(x+h)**2
    phases=[]
    for q in primes[:bisect_right(primes,x+h)]:
        union=(R//q-L//q)-sum(int(op.b_pulse_z(q,k*k)) for k in range(x+1,x+h+1))
        actual=0
        max_one=0
        seam_count=0
        for n in range(x,x+h):
            A,B=n*n,(n+1)**2
            u,ra=divmod(A,q)
            v,rb=divmod(B,q)
            op.verify_wave_shear_carrier(720,*divmod(B,720),q,v,rb,ops)
            end=int(op.b_pulse_z(q,B))
            single=v-u-end
            exact=q*single-2*n
            assert exact==ra-rb+1-q*end
            actual+=single
            seam_count+=end
            max_one=max(max_one,abs(exact))
        drift=q*actual-(R-L-h)
        assert actual==union and drift==L%q-R%q+h-q*seam_count
        phases.append([q,actual,seam_count,drift,max_one])
    # Independent full-interval enumeration uses native square-onset decisions.
    winners=set().union(*(it[4] for it in items))
    for start in range(L+1,R,32768):
        n=np.arange(start,min(start+32768,R),dtype=np.int64)
        n=n[np.isin(n%12,RAILS)]
        for q in primes[2:bisect_right(primes,math.isqrt(R-1))]:
            if not n.size or q*q>n[-1]:
                break
            wave,slot=np.divmod(n,720)
            aq,ar=divmod(720,q)
            carry,rem=np.divmod(wave*ar+slot,q)
            assert np.array_equal(n,q*(wave*aq+carry)+rem)
            ops.wave_shear_live_carrier_checks+=len(n)
            ops.b_pulse_and_tdm_checks+=len(n)
            n=n[(n<q*q)|(op.b_pulse_z(q,n)==0)]
        assert set(n.tolist())=={t for t in winners if start<=t<start+32768}
    return {"per_source_q_union_hits_excluded_squares_scaled_drift_max_single":phases,
            "prime_union":len(winners),"least_shell_prime_count":min(len(it[4]) for it in items),
            "largest_absolute_union_drift":max(abs(r[3])/r[0] for r in phases),
            "largest_absolute_single_drift":max(r[4]/r[0] for r in phases)}


def section_a():
    mp.mp.dps=70
    op=load_module(P3,"run17a_w3")
    ops=op.NativeOperatorReceipts()
    last=max(x+max(widths(x).values()) for x in XS)
    primes=op.generate_primes_pure_pulse(last,ops)
    slots,_=op.build_wave0_coprime_slots(720,ops)
    anchors=grids(last**2,primes)
    levels=set()
    for x in XS:
        for n in range(x,x+max(widths(x).values())):
            for seq in anchors.values():
                i=bisect_right(seq,n*n)-1
                levels.update(seq[i-1:i+1])
    counts=anchor_counts(sorted(levels),primes,op,ops)
    old=json.loads(PREVIOUS.read_bytes())["results"]["D"]["rows"]
    w3=json.loads(W3_PATH.read_bytes())["results"]["section_A_legendre_plog_and_paths"]["by_scale"]
    blocks=[]
    shells=[]
    epochs={}
    for x in XS:
        wh=widths(x)
        P=math.prod(primes[:bisect_right(primes,x+max(wh.values()))])
        epochs[str(x)]=hex(P)
        bucket=[shell(n,primes,slots,op,ops,P,anchors,counts) for n in range(x,x+max(wh.values()))]
        for it in bucket:
            n=it[0]["N"]
            for ref in old:
                if n==ref["S"]:
                    assert len(it[4])==ref["primes"] and it[0]["T"]==ref["T"]
                    assert abs(float(it[1]["additive"])-ref["main_term"])<1e-10
            if str(n) in w3:
                orig=w3[str(n)]
                assert (it[0]["T"],it[0]["cut"],len(it[0]["q_owner_counts"]))==(
                    orig["T0_card"],orig["cut_Qlo_S"],orig["Q_band_card"])
            shells.append(it[0])
        for label,h in wh.items():
            items=bucket[:h]
            dens={k:density_block(items,k) for k in items[0][1]}
            cov={m:covariance(items,m,P,bisect_right(primes,x+h)) for m in ("additive","ordered")}
            for m,center in (("additive","additive"),("ordered","product")):
                v=Fraction(int(cov[m]["exact_numerators"]["total"],16),h*P*P)
                assert rat(v)==dens[center]["exact"]["V"]
            blocks.append({"X":x,"H":h,"width":label,"density":dens,"owner":cov,
                           "boundary":telescope(x,h,items,primes,op,ops)})
    return {"blocks":blocks,"shells":shells,"common_P_hex":epochs,
            "anchor_pi":[[n,counts[n]] for n in sorted(counts)],"native":{k:v for k,v in ops.to_dict().items() if v>0}}


def coefficients(key,c,m):
    alpha=Fraction(PROFILES[key])
    power=Decimal(alpha.numerator)/Decimal(alpha.denominator)
    values=[]
    for n in range(1,m+1):
        value=c*(Decimal(n)**power)
        if key=="log_quarter":
            value*=(1+Decimal(n).ln())**power
        values.append(value)
    return values


def mp_spectrum(B,steps,scale=None):
    """Independent high-precision eigensolver on the explicit congruence."""
    m=len(B)
    def real(x):
        return mp.mpf(str(x))
    raw=mp.matrix([[real(x) for x in row] for row in B])
    C=mp.zeros(m)
    C[0,0]=1
    for j in range(m-1):
        for i in range(j+2):
            term=C[j,i-1] if i else 0
            if j:
                term-=real(steps[j-1])*C[j-1,i]
            C[j+1,i]=term/real(steps[j])
    if scale is None:
        mat=C*raw*C.T
    else:
        v=mp.diag([real(s) for s in scale])*(C**-1)
        mat=v.T*raw*v
        norm=mp.diag([1/mp.sqrt(mat[j,j]) for j in range(m)])
        mat=norm*mat*norm
    a=mp.eigsy(mat,eigvals_only=True)
    assert a[0]>0
    return [float(mp.log10(a[0])),float(mp.log10(a[m-1]/a[0])),float(mp.log10(a[0]/sum(mat[i,i] for i in range(m))))]


def family_scan(family):
    old=load_module(P16,"run17a_c2_"+family)
    archive=json.loads(PREVIOUS.read_bytes())["results"]["A"]["families"]
    prior=next(f for f in archive if f["family"]==family)
    historic=json.loads(W2_PATH.read_bytes())["results"]["section_a_c2"]["families"][family]
    truth=prior["true_moment_certificate"]
    assert truth["all_true_wedge_positive"] and truth["certified_Kim_Lee_thresholds"]
    mp.mp.dps=112
    rows=[]
    audit=[]
    archive_err=0.
    with localcontext() as ctx:
        ctx.prec=85
        def mids(pairs):
            return [(Decimal(lo)+Decimal(hi))/2 for lo,hi in pairs]
        even=mids(truth["raw_even_moment_intervals"])
        odd=mids(truth["raw_odd_moment_intervals"])
        gamma=[v*math.factorial(i)/math.factorial(2*i) for i,v in enumerate(even)]
        w2_samples=max(abs(float(gamma[int(k)]/Decimal(v)-1)) for k,v in historic["gamma_samples"].items() if int(k)<len(gamma))
        assert w2_samples<1e-15
        c0=(even[1]/even[0]-(odd[0]/even[0])**2).sqrt()
        assert abs(c0-Decimal(prior["recurrences_by_shift"]["0"]["a"][0]))<Decimal("1e-70")
        zero=[0]*33
        steps={k+"_"+cal:coefficients(k,c,33) for k in PROFILES for cal,c in (("unit",Decimal(1)),("family",c0))}
        bases={k:old.a_basis(a,zero,33) for k,a in steps.items()}
        baseH=old.a_basis([Decimal(i).sqrt() for i in range(1,34)],zero,33)
        for prev in prior["rows"]:
            d,n=prev["d"],prev["n"]
            assert d in range(5,33) and n<prior["stars"][str(d)]
            rec={"d":d,"n":n}
            for variant,m,old_key in (("direct",d,"spectra"),("historical",d+1,"historical_convention_spectra")):
                B,root,_=old.a_matrices(gamma,m,n)
                with localcontext() as lc:
                    lc.prec=62
                    f,inv,piv=old.a_factors(B)
                assert min(piv)>0
                f,inv=f.astype(np.longdouble),inv.astype(np.longdouble)
                if variant=="direct":
                    scale=None
                    def calc(base):return old.a_metrics(f,inv,base,m)
                else:
                    tau=(1-gamma[n+m-2]*gamma[n+m]/gamma[n+m-1]**2).sqrt()
                    scale=[v*tau**i for i,v in enumerate(root)]
                    sc=np.array([str(v) for v in scale],dtype=np.longdouble)
                    def calc(base):return old.a_smoke(f,inv,base,sc)
                h=calc(baseH)
                archive_err=max(archive_err,max(abs(x-y) for x,y in zip(h,prev[old_key]["hermite"])))
                rec[variant]={k:calc(base) for k,base in bases.items()}
                if d in (5,16,32) and n==0:
                    tag={5:"quarter_unit",16:"midpoint_family",32:"log_quarter_unit"}[d]
                    hi=mp_spectrum(B,steps[tag],scale)
                    peak=max(abs(x-y) for x,y in zip(hi,rec[variant][tag]))
                    assert peak<5e-7
                    audit.append([d,n,variant,tag,hi,peak])
            rows.append(rec)
    assert archive_err<1e-7
    slopes={}
    xs=np.arange(5,33)
    for kind in ("direct","historical"):
        slopes[kind]={}
        for tag in bases:
            vals=[[r[kind][tag][0] for r in rows if r["d"]==d] for d in xs]
            first=float(np.polyfit(xs,[v[0] for v in vals],1)[0])
            worst=float(np.polyfit(xs,[min(v) for v in vals],1)[0])
            pooled=float(np.polyfit([r["d"] for r in rows],[r[kind][tag][0] for r in rows],1)[0])
            slopes[kind][tag]={"n0":first,"wedge_min":worst,"all_rows":pooled,
                               "pass":first>-.10 and worst>-.10}
    return {"family":family,"family_scale":str(c0),"rows":rows,"scales_from_n0_degree5":True,"slopes":slopes,
            "w2_gamma_relative_error":w2_samples,"previous_hermite_max_log_error":archive_err,"independent_mp_eigen_checks":audit}


def main():
    if not __debug__ or not sys.dont_write_bytecode or os.environ.get("OPENBLAS_NUM_THREADS")!="1":
        raise SystemExit("Use OPENBLAS_NUM_THREADS=1 and python3 -B.")
    expected=("7d07d4f2701c44d4f057f95a37314e501df133e7a3e406d02d5f8fa87c2fa36a",
              "ad3edd0de2e26ea7c8c2aaf1cf2057f291cc71d7e25ec3eb7cbeaaf8d4f70bcb",
              "1f6a81d3559888928a8f6856a6be27afef4b0f65a37a85939e95498324fff4c0")
    sources=(W2_PATH,W3_PATH,PREVIOUS,P16,P3)
    def hashes():
        return {str(p.relative_to(RESEARCH)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    custody=hashes()
    for p,h in zip(sources,expected):
        j=json.loads(p.read_bytes())
        assert j["all_checks_ok"] and j["results_sha256"]==h==hashlib.sha256(canonical(j["results"])).hexdigest()
    with ProcessPoolExecutor(max_workers=3) as pool:
        futures=[pool.submit(family_scan,f) for f in FAMILIES]
        a=section_a()
        b=[f.result() for f in futures]
    assert hashes()==custody and sum(len(f["rows"]) for f in b)==1085
    blocks=a["blocks"]
    gates={"A_chebyshev_survival":{k:all(x["density"][k]["pass"] for x in blocks) for k in blocks[0]["density"]},
           "A_offdiag_repulsive_or_bounded":{k:all(x["owner"][k]["repulsive_or_bounded"] for x in blocks) for k in ("additive","ordered")},
           "A_diag_le_pi":{k:all(x["owner"][k]["diag_le_pi"] for x in blocks) for k in ("additive","ordered")},
           "A_pairing_strictly_reduces_unmodified_total":all(x["owner"][m]["grouping_reduces_total"]
                  for x in blocks for m in ("additive","ordered")),
           "B_subhermite_breaks_neg010":{v:any(all(f["slopes"][v][k]["pass"] for f in b) for k in b[0]["slopes"][v]) for v in ("direct","historical")}}
    findings={}
    for name,sub in gates.items():
        for key,val in (sub.items() if isinstance(sub,dict) else [("",sub)]):
            lbl=(name+("-"+key if key else "")).replace("_","-")
            findings[("R17A-POS-" if val else "R17A-GUARD-")+lbl]=val
    findings.update({"R17A-POS-LPF-conservation":True,"R17A-POS-open-square-seams":True,
                     "R17A-POS-spectral-replay":True,"R17A-POS-rail-Cauchy-pairing":True})
    native=a.pop("native")
    result={"A":a,"B":b,"gates":gates,"finding_ids":findings,"upstream_files":custody}
    data=canonical(result)
    assert canonical(json.loads(data))==data
    receipt={"all_checks_ok":True,"tier":"C","results":result,"results_sha256":hashlib.sha256(data).hexdigest(),
             "native_operator_receipts":native}
    payload=canonical(receipt)+b"\n"
    (HERE/"receipt_r17a_legendre_shortblock_variance_subhermite_c2.json").write_bytes(payload)
    print(receipt["results_sha256"],hashlib.sha256(payload).hexdigest(),len(payload))


if __name__=="__main__":
    main()
