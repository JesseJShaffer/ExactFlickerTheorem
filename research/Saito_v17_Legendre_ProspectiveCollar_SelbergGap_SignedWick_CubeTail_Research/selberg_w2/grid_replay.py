"""All 252 aggregate-majorant models. Prices are checked independently of LP discovery."""
import zlib
from exact import *
from wick_price import rough_tree,cube_floor
from majorant import inputs

def tree_check(s,z,coef):
    # Every cut subtree has positive root sign. Its untruncated contribution is
    # X_D prod_{p<least(D)}(1-X_p)>=0 for every possible tuple of bits X_p.
    # These disjoint missing subtrees partition the full Boolean expansion.
    assert coef[1]==1
    ps=primes(z)
    for p in ps:assert coef[p]==-1
    for d,v in coef.items():
        if d==1:continue
        least=next(p for p in ps if d%p==0)
        assert d%(least*least) and coef[d//least]==-v
        if v>0:
            for p in ps:
                if p>=least:break
                assert coef[d*p]==-1
    return True

def prepare(n,kind,literal):
    s=Support(n);lo,hi=inputs(n,kind);q=s.Q;z=cube_floor(hi);tree=rough_tree(s,z)
    assert (z+1)**3>hi and lo>=n and tree_check(s,z,tree)
    law=dict(tree)
    for p in primes(n):
        if p*n>lo:law[p]=law.get(p,0)-1
    ell=sum(v*s.row(d) for d,v in law.items())
    dom=None
    if literal:
        dom=[]
        for a,b in ((1,n),(lo+1,hi)):
            for h,fs in domain(n,a,b):
                ds=divisors(fs,q);u=sum(ln(p)[0] for p in fs);v=sum(ln(p)[1] for p in fs)
                val=sum(law.get(d,0) for d in ds)
                assert val<=int(h<=n and (not fs or fs[0]>z))
                dom.append((h,ds,u,v))
    return s,lo,hi,z,ell,dom

def verify_model(s,hi,dom,b,cert,unit_rail=False):
    den,aa,_,M,H=standard(s,b,unit_rail);unit=S*den**2;norm=H/den**2
    price=int(cert['price_unit']);y={j:int(v) for j,v in cert['deficit_dual_ticks']}
    assert all(1<=d<=s.Q for d in y)
    pm={h:F(int(v),int(k)) for h,v,k in (cert.get('primal') or [])}
    assert all(v>0 for v in pm.values())
    marks=[0]*(s.Q+1);pvalue=F(0);seen=set()
    for h,ds,hlo,hhi in dom:
        w=sum(aa.get(d,0) for d in ds)**2 if gcd(h,b)==1 else 0
        assert sum(y.get(d,0) for d in ds)*unit<=max(0,w*(ln(hi)[0]-hhi))*price
        if h in pm:
            for d in ds:marks[d]+=pm[h]
            pvalue+=pm[h]*w*(ln(hi)[1]-hlo)
            seen.add(h)
    upper=None
    if pm:
        nonhead=set(primes(s.Q))-set(primes(s.n));assert seen==pm.keys()
        assert all(marks[d]==s.row(d) for d in range(1,s.Q+1) if d not in nonhead)
        upper=(F(M*(ln(s.l)[1]-ln(hi)[0]),unit)+pvalue/unit)/norm
    low=(F(M*(ln(s.l)[0]-ln(hi)[1]),unit)+F(sum(v*s.row(d) for d,v in y.items()),price))/norm
    assert upper is None or low<=upper
    return low,upper,len(pm)

def verify():
    pc=json.loads(zlib.decompress((Path(__file__).parent/'majorant_witnesses.dat').read_bytes()))
    data={(r['N'],r['base'],r['collar'],r.get('unit_rail',False)):r for r in pc}
    rows=[];units=[];weighted=[]
    for n in [128,256,512,1024,2048,4096,8192,16384,32768]:
        for kind in ['sym2','sym4','sym8','sym16','buf1','buf4','buf16']:
            # Every model is priced using exhaustive symbolic partition into small,
            # nonrough and rough large heads. Explicit enumeration verifies a second
            # route on all LP cells and all BUF(1) cells.
            literal=kind=='buf1' or any((n,b,kind,False) in data for b in [1,2,6,30])
            s,lo,hi,z,ell,dom=prepare(n,kind,literal)
            for b in [1,2,6,30]:
                den,_,_,M,H=standard(s,b);unit=S*den**2;norm=H/den**2
                u=max(0,ell)*(ln(hi)[0]-ln(n)[1]);ys=F(M*(ln(s.l)[0]-ln(hi)[1]),unit)+F(u,S)
                lower=ys/norm;upper=None;choice='signed rough-minorant dual';primal=0
                cert=data.get((n,b,kind,False))
                if cert:
                    low,upper,primal=verify_model(s,hi,dom,b,cert)
                    if low>lower:lower=low;choice='pointwise repriced LP dual'
                if upper is not None:assert lower<=upper
                rows.append({'N':n,'base':b,'collar':kind,'collar_open_low':lo,'collar_closed_high':hi,'target_label_queries':s.target_label_queries,'max_period':s.max_period,
                    'method':choice,'raw_profiles_enumerated':len(dom) if literal else None,'logical_profile_partition_exhaustive':True,
                    'B_safe_over_H_lower_ticks_2^-66':str(ticks(lower)),'B_safe_over_H_LP_optimum_upper_ticks_2^-66':None if upper is None else str(-ticks(-upper)),
                    'feasible_primal_atoms':primal,'LP_optimum_status':'finite primal/dual interval' if upper is not None else 'open, one-sided feasible-dual certificate',
                    'trivial_M_logU_over_H_reference_ticks_2^-66':str(ticks(F(M*ln(s.u)[1],S)/H)),'trivial_B_over_H_reference_ticks_2^-66':str(ticks(F(M*(ln(s.l)[0]-ln(s.u)[1]),S)/H))})
                if kind=='buf1' and n<=2048 and b in (2,6,30):
                    weighted.append({'N':n,'base':b,'collar':kind,'B_safe_lower_ticks_2^-66':str(ticks(lower*norm)),
                                     'target_label_queries':s.target_label_queries})
                uc=data.get((n,b,kind,True))
                if uc:
                    lower,upper,pc=verify_model(s,hi,dom,b,uc,True)
                    _,_,_,_,h=standard(s,b,True)
                    units.append({'N':n,'base':b,'collar':kind,'B_safe_unit_rail_lower_ticks_2^-66':str(ticks(lower*h)),
                                  'upper_ticks_2^-66':str(-ticks(-upper*h)) if upper is not None else None,'target_label_queries':s.target_label_queries})
    dump(ROOT/'receipts'/'selberg_majorants.json',{'evidence_class':'CERTIFIED_FINITE','definition':'standard harmonic selector z=floor(sqrt(2N/b)); log-deficit dual plus separately identified LP optimum enclosures. Each linear collar includes h<=N.','rows':rows,'unit_wheel_bridge':units,'weighted_bridge':weighted})
if __name__=='__main__':verify()
