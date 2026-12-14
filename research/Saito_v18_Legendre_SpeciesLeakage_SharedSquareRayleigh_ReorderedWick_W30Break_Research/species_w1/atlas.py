"""Open physical shell truth after the forecast seal; audit each admissible species law."""
from algebra import *
from collections import Counter,defaultdict
from decimal import Decimal, localcontext
from math import lcm
import hashlib
NAMES=('P1','P2_mix','P2_sm','P3_mix','P3_sm','P4_mix','P4_sm','P5plus_mix','P5plus_sm')
def seal():
    lines=(ROOT/'FORECAST_COMMITMENTS.txt').read_text().splitlines()
    assert len(lines)==8
    for line in lines:
        h,p=line.split();assert hashlib.sha256((ROOT/p).read_bytes()).hexdigest()==h

def fmt(v):
    with localcontext() as ctx:
        ctx.prec=64
        return format(Decimal(v.numerator)/Decimal(v.denominator),'.4f')

def precert():
    for name in ['incidence','log']:
        rows=json.loads((HERE/f'parent_{name}_sha256.json').read_bytes())
        for p,h in rows.items():assert hashlib.sha256((HERE/'parent'/p).read_bytes()).hexdigest()==h

def law_read(conf):
    p=HERE/'parent'/conf['path'];o=json.loads(p.read_bytes())
    if conf['member']:o=o[conf['member']]
    while 'zero_from' in o:o=json.loads((HERE/'parent/witnesses'/o['zero_from']).read_bytes())
    return {int(s):F(t) for s,t in o['x'].items() if F(t)}

@cache
def dd(s,n):
    return tuple(ex.divisors(factors(s),2*n))

def verify_law(n,w,x,lo,hi,need=0):
    rhs=rc.rows(n,w);marks=Counter();den=lcm(*(v.denominator for v in x.values()))
    for s,t in x.items():
        assert t>0 and gcd(abs(s),w)==1 and (lo<s<=hi if s>0 else 1<=-s<=n)
        f=factors(abs(s));assert all(p<=n for p in f)
        if s>0:assert len(f)>=need
        ti=int(t*den)
        for d in dd(abs(s),n):marks[d]+=ti
    assert marks=={d:v*den for d,v in rhs.items()}

@cache
def physical(n,w):
    seal();l=n*n;work=list(range(l+1,l+2*n+1))
    for p in ex.primes(n):
        for i in range((-l-1)%p,len(work),p):
            while work[i]%p==0:work[i]//=p
    out=Counter()
    for i,rem in enumerate(work,1):
        m=l+i
        if gcd(m,w)>1:continue
        if rem==1:out[m]+=1
        else:
            assert rem>n and m//rem<=n
            out[-(m//rem)]+=1
    return dict(out)

def stats(n,x,inventory=False):
    z=[F() for i in range(9)];bands=[F()for _ in range(4)];literal=[F()for _ in range(4)]
    odd=om=H=F();p2sm=[];inv=defaultdict(lambda:[0,F()]);donors=[]
    a=isqrt(2*n);b=n//16;c=n//4
    for s,t in x.items():
        f=factors(abs(s));r=len(f)+int(s<0);mixed=s<0
        if r==1:i=0
        else:i=1+2*(min(r,5)-2)+int(not mixed)
        z[i]+=t
        if i==2:p2sm.append([s,str(t)])
        if r%2:odd+=t
        om+=r*t
        cnt=Counter(f)
        for p,e in cnt.items():
            H+=sum(p**j>2*n for j in range(1,e+1))*t
        if i==1:
            p=f[0];ix=0 if p<=a else 1 if p<=b else 2 if p<=c else 3
            bands[ix]+=t
            for k,take in enumerate((p<=a,a<p<=b,b<p<=c,c<p<=n)):
                if take:literal[k]+=t
        if inventory and 0<s<=n*n:
            g=profile(f,n);inv[g][0]+=1;inv[g][1]+=t
            donors.append([s,str(t),list(g)])
    assert sum(bands)==z[1]
    return z,bands,literal,odd,om,H,p2sm,[[list(g),v[0],str(v[1])] for g,v in sorted(inv.items())],donors

def logvec(n,law,phys=False):
    out=Counter()
    for s,t in law.items():
        if s<0 or phys:
            for p in factors(n):out[p]+=2*t
            for p in factors(abs(s)):out[p]-=t
    return {p:t for p,t in out.items() if t}

def logiv(c):
    lo=hi=F()
    for p,t in c.items():
        l,h=ex.ln(p)
        if t<0:l,h=h,l
        lo+=t*l;hi+=t*h
    return lo/ex.S,hi/ex.S

def logopt(n,w,ph):
    f=f'{n}_{w}_T2b_0.json';r=json.loads((HERE/'parent/post'/f).read_bytes())
    proof=json.loads((HERE/'parent/precision_witnesses'/f).read_bytes())
    xlo={int(s):F(t)for s,t in r['x_lo'].items()};xhi={int(s):F(t)for s,t in r['x_hi'].items()}
    for x in (xlo,xhi):verify_law(n,w,x,n*n,n*n+2*n)
    cs=[logvec(n,x,mode) for x,mode in ((ph,True),(xlo,False),(xhi,False))]
    B,la,ha=[logiv(c) for c in cs]
    assert la[1]<B[0]<=B[1]<ha[0]
    t0=(B[0]-la[1])/(ha[1]-la[1]);t1=(B[1]-la[0])/(ha[0]-la[0]);assert 0<t0<=t1<1
    def interpolate(u,v):
        t=[u+(v-u)*t for t in (t0,t1)]
        return [str(min(t)),str(max(t))]
    low,high=stats(n,xlo),stats(n,xhi)
    # Integer prime factorization implies Q-linear independence of distinct log primes.
    allp=sorted(set().union(*cs))
    coeff={p:(cs[0].get(p,0)-cs[1].get(p,0),cs[2].get(p,0)-cs[1].get(p,0)) for p in allp}
    pivot=next(p for p,(u,v) in coeff.items() if v);u,v=coeff[pivot]
    other=next((p for p,(a,b) in coeff.items() if a*v!=b*u),None)
    irrational=other is not None
    zs=[interpolate(u,v)for u,v in zip(low[0],high[0])]
    # Independently reprice the archived all-column dual at the current log precision.
    a,b,rr,keys,_=rc.matrix(n,w,'T2b',0);scale=1<<135
    yy={int(i):int(v) for i,v in proof['row_prices_ticks135'].items()};eta=int(proof['charge_ticks135'])
    lL,hL=ex.ln(n*n)
    for j,k in enumerate(keys):
        l,h= ((lL-ex.ln(-int(k))[1],hL-ex.ln(-int(k))[0]) if k<0 else (0,0))
        price=sum(yy.get(int(i),0) for i in a.indices[a.indptr[j]:a.indptr[j+1]])-int(j==0)*scale
        assert price*ex.S+eta*(h if eta>=0 else l)<=0
    lb=(sum(int(v)*yy.get(i,0) for i,v in enumerate(b))+eta*(B[0] if eta>=0 else B[1]))/scale
    lb=F(lb)
    ub=F(zs[0][1]);tl=lb*(1<<66)//1;th=-(-ub*(1<<66)//1)
    assert th-tl<=1,(f,th-tl)
    return dict(N=n,W=w,evidence_class='RETROSPECTIVE_CONTROL',target_optimum_ticks66=[str(tl),str(th)],
           formula='S(alpha)=S0+alpha*(S1-S0); alpha=(B-Q0)/(Q1-Q0), log vectors as prime: rational coefficient',
           logarithms={k:{str(p):str(t)for p,t in c.items()}for k,c in zip(('B','Q0','Q1'),cs)},
           irrational_mixing_proven=irrational,nonproportional_prime_coordinates=[pivot,other] if irrational else [],
           provably_irrational_species=[NAMES[i] for i,(a,b) in enumerate(zip(low[0],high[0])) if irrational and a!=b],
           alpha_enclosure=list(map(str,(t0,t1))),rational_endpoint_species=[list(map(str,low[0])),list(map(str,high[0]))],
           interpolated_species_enclosures=zs,interpolated_species_four_decimals=[[fmt(F(u)),fmt(F(v))]for u,v in zs],
           leakage_intervals=[[str(F(u)-phv),str(F(v)-phv)]for (u,v),phv in zip(zs,stats(n,ph)[0])])

def run():
    precert();seal();specs=json.loads((HERE/'incidence_index.json').read_bytes());rows=[];phys=[];logs=[];graphs=[];profiles=[]
    for r in specs:
        n,w=r['N'],r['W'];ph=physical(n,w);verify_law(n,w,ph,n*n,n*n+2*n)
        truth=stats(n,ph);pz,pb=truth[0],truth[1]
        assert pz[2]==0
        phys.append(dict(N=n,W=w,species=list(map(str,pz)),P2mix_bands=list(map(str,pb)),odd=str(truth[3]),
                         total_omega=str(truth[4]),hidden_primepower_count=str(truth[5])))
        logs.append(logopt(n,w,ph));by={}
        for case in r['cases']:
            k,p=case['family'],case['parameter'];law=law_read(case)
            lo,hi,need=rc.interval(n,k,p);verify_law(n,w,law,lo,hi,need)
            z,bands,literal,odd,om,H,examples,cat,addresses=stats(n,law,k=='BUF' and n>=512 and w in (2,6))
            delta=[v-t for v,t in zip(z,pz)];nonsmooth=sum(delta[i]for i in (0,1,3,5,7))
            smooth=sum(delta[i]for i in (2,4,6,8));pm=sum(delta[i]for i in (1,3,5,7))
            assert sum(delta)==0 and -smooth==nonsmooth and om-truth[4]==nonsmooth+H-truth[5]
            even=sum(z)-odd;pe=sum(pz)-truth[3]
            assert odd-truth[3]==pe-even
            rows.append(dict(N=n,W=w,universe=k,parameter=p,first_zero=(k=='BUF'and p==r['first_zero']),
                    species=list(map(str,z)),delta=list(map(str,delta)),species_four_decimals=list(map(fmt,z)),delta_four_decimals=list(map(fmt,delta)),
                    odd=str(odd),even=str(even),delta_odd=str(odd-truth[3]),delta_even=str(even-pe),
                    delta_smooth=str(smooth),delta_mixed_composites=str(pm),delta_mixed_including_prime=str(nonsmooth),
                    delta_omega=str(om-truth[4]),delta_unseen_head_prime_powers=str(H-truth[5]),
                    P2mix_bands=list(map(str,bands)),delta_P2mix_bands=[str(v-t)for v,t in zip(bands,pb)],
                    literal_P2mix_bands=list(map(str,literal)),P2smooth_counterexamples=examples))
            if k=='BUF':
                by[p]=bands
                if addresses:
                    graphs.append(dict(N=n,W=w,k=p,profile_key=['Omega','E_2N','E_N','T_2N','cycle_rank','has_N_matching'],
                                       all_positive_subsquare_active_columns=addresses,classification=cat,
                                       requested_subinterval_count=sum(p*s>n*n for s,t,g in addresses),
                                       requested_subinterval_mass=str(sum((F(t) for s,t,g in addresses if p*s>n*n),F())),
                                       requested_subinterval_lower_open_rational=str(F(n*n,p))))
        if r['first_zero'] and r['first_zero'] in by:
            d=[v-t for v,t in zip(by[r['first_zero']],by[1])];tot=sum(d)
            profiles.append(dict(N=n,W=w,k=r['first_zero'],delta_bands=list(map(str,d)),small_share=str(d[0]/tot)if tot else None,
                                 large_share=str(sum(d[1:])/tot)if tot else None))
    dump(ROOT/'receipts/w1_species.json',dict(evidence_class='RETROSPECTIVE_CONTROL',species_order=NAMES,rows=rows,physical=phys,buffer_break_band_flow=profiles,
        odd_defined_by_full_Omega=True,band_rule='apply sqrt(2N) cutoff first; literal bands also supplied if N/16 falls below sqrt(2N)'))
    dump(ROOT/'receipts/w1_active_graphs.json',dict(evidence_class='RETROSPECTIVE_CONTROL',rows=graphs,graph_vertices='prime factor occurrences with multiplicity'))
    dump(ROOT/'receipts/w1_T2b_log_laws.json',dict(evidence_class='RETROSPECTIVE_CONTROL',species_order=NAMES,rows=logs))
if __name__=='__main__':run()
