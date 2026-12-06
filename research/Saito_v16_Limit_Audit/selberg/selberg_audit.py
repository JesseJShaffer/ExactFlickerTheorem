"""Independent W2 arithmetic and a capability-limited audit of the archived upper estimators."""
from argparse import ArgumentParser
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd,isqrt,lcm,prod
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import hashlib,json,sys

PIN='9af4b09e1ec88792755aec177238c522afa2dc16af4b8aceb66e71fe54ad0083'
SCALE=10**54
SHOW=10**9
F=Fraction

def require(ok,message):
    if not ok:raise AssertionError(message)

def divup(x,y):return -((-x)//y)

def lognear(a,b):
    # t=(a-b)/(a+b); for b<=a<=2b, 0<=t<=1/3.
    if a==b:return (0,0)
    require(b<a<=2*b,'log range')
    x,y=a-b,a+b
    lo=SCALE*x//y
    hi=divup(SCALE*x,y)
    lower=upper=0
    for i in range(62):
        lower+=(2*lo)//(2*i+1)
        upper+=divup(2*hi,2*i+1)
        lo=(lo*x*x)//(y*y)
        hi=divup(hi*x*x,y*y)
    return lower,upper+divup(2*hi*y*y,125*(y*y-x*x))

LN2=lognear(2,1)
@lru_cache(None)
def logint(n):
    e=n.bit_length()-1
    a,b=lognear(n,1<<e)
    return a+e*LN2[0],b+e*LN2[1]

def logratio(a,b):
    if b<=a<=2*b: return lognear(a,b)
    x,y=logint(a);l,h=logint(b);return x-h,y-l

def add(a,b):return (a[0]+b[0],a[1]+b[1])
def sub(a,b):return (a[0]-b[1],a[1]-b[0])
def price(v,interval):return (v*interval[0],v*interval[1])

def store_bounds(iv,den):
    v=F(SHOW,den*SCALE)
    a=iv[0]*v;b=iv[1]*v
    return [a.numerator//a.denominator,divup(b.numerator,b.denominator)]

def confirm(arch,iv,den):
    low,high=(F(x,SCALE*den) for x in iv)
    require(F(arch[0],SHOW)<=low<=high<=F(arch[1],SHOW),(arch,iv,den))
def rational(v):return F(int(v[0]),int(v[1]))

@lru_cache(None)
def primes(limit):
    # Trial primality via the previous prime list, independent of the archive's bit sieve.
    out=[]
    for k in range(2,limit+1):
        good=True
        for p in out:
            if p*p>k:break
            if k%p==0:good=False;break
        if good:out.append(k)
    return out

def factor(v,ps):
    r=v;f=[]
    for p in ps:
        if p*p>r:break
        if r%p==0:
            e=1;r//=p
            while r%p==0:e+=1;r//=p
            f.append((p,e))
    if r>1:f.append((r,1))
    return f

@lru_cache(None)
def fitted(z,base):
    ps=primes(z)
    # On a squarefree r the numerator of the inverse totient is a product of 1/(p-1).
    rows={}
    for r in range(1,z+1):
        if gcd(r,base)>1:continue
        f=factor(r,ps)
        if any(e>1 for p,e in f):continue
        rows[r]=F(1,prod(p-1 for p,e in f)),(-1)**len(f)
    H=sum(t[0] for t in rows.values())
    coeff={r:sg*r*sum(v for j,(v,s) in rows.items() if j%r==0)/H for r,(_,sg) in rows.items()}
    require(coeff[1]==1,'normalization')
    # Independent optimum equations: first variations of the infinite-period Gram square.
    for r in rows:
        if r>1:require(sum((a/lcm(r,s) for s,a in coeff.items()),F())==0,'Selberg normal equations')
    common=lcm(*(x.denominator for x in coeff.values()))
    return common,{r:int(a*common) for r,a in coeff.items()}

def amp(f,z,weights):
    ds=[1]
    for p,e in f:
        if p>z:break
        ds += [p*d for d in ds if p*d<=z]
    return sum(weights.get(d,0) for d in ds)


def candidate_cap(L,Q,d,head_primes):
    # Every queried physical period is the scattered multiplier d times a divisor of the wheel.
    y=Q//d;small=[];smallprod=1;intersections=[(1,1)]
    def count(x):
        k=d*x
        require(k<=Q,'unavailable physical period')
        return (L+Q)//k-L//k
    best=count(1)
    while True:
        rail=sum(sign*count(v) for v,sign in intersections)
        best=min(best,rail)
        if not best:break
        idx=bisect_right(head_primes,y//smallprod)
        for p in head_primes[len(small):idx]:
            covered=sum(sign*count(v*p) for v,sign in intersections)
            require(0<=covered<=rail,'rough union')
            best=min(best,rail-covered)
            if not best:break
        if not best or len(small)>=len(head_primes):break
        p=head_primes[len(small)]
        if smallprod*p>y:break
        small.append(p);smallprod*=p
        intersections += [(p*v,-sign)for v,sign in intersections]
    return best

def run(extract):
    src=extract/'selberg'
    pre=json.loads((src/'prospective.json').read_bytes())
    sup=json.loads((src/'quotient_audit.json').read_bytes())
    post=json.loads((src/'physical.json').read_bytes())
    # The independent physical receiver below uses no campaign modules. The two archived
    # conservative routines are additionally instrumented when they request an actual row.
    sys.path.insert(0,str(src))
    import forecast,quotient

    rows=[];prior_n=None;alternative_over_full=0
    for a,s,g in zip(pre['rows'],sup['rows'],post['rows']):
        n=a['N'];base=a['W'];L=n*n;Q=2*n;U=L+Q;z=isqrt(Q//base);ps=primes(n)
        require((n,base)==(s['N'],s['W'])==(g['N'],g['W']),'grid alignment')
        if n!=prior_n:
            all_f=[factor(v,ps) for v in range(L+1,U+1)]
            low_f=[factor(d,ps) for d in range(n+1)]
            small_caps={d:candidate_cap(L,Q,d,primes(Q)) for d in range(2,n+1)}
            period_cache={}
            prior_n=n
        den,weights=fitted(z,base);nn=den*den;un=SCALE*nn
        rep={r:F(int(x),int(a['weight_common_den']))for r,x in a['lambda_numerators']}
        require({r:F(v,den) for r,v in weights.items()}==rep,'lambda')
        require(max((base*lcm(r,t) for r in weights for t in weights))<=Q,'Selberg mass support')
        M=0;P=mixed=0;k={p:0 for p in ps};G=(0,0);R=(0,0);incidence=Counter()
        for m,f in zip(range(L+1,U+1),all_f):
            require(prod(p**e for p,e in f)==m,'integer factorization')
            w=0 if gcd(m,base)>1 else amp(f,z,weights)**2
            M+=w
            for p,e in f:
                if p<=n:k[p]+=w*e
            if f==[(m,1)]:
                require(w==nn,'prime-weight');P+=1
            elif f[-1][0]>n:
                p,e=f[-1];require(e==1,'unseen exponent');d=m//p
                dw=0 if gcd(d,base)>1 else amp(low_f[d],z,weights)**2
                require(dw==w,'mixed-weight')
                mixed+=1;incidence[d]+=1
                G=add(G,price(w,logratio(L,d)))
            else:R=add(R,price(w,lognear(m,L)))
        require(M==nn*rational(a['M']),'M')
        publ_den=int(a['weight_common_den'])**2
        require(all(k[p]*publ_den==nn*int(v) for p,v in zip(ps,a['K_log_numerators'])),'K coefficients')
        K=(0,0)
        for p,v in k.items():K=add(K,price(v,logint(p)))
        B=sub(price(M,logint(L)),K)
        confirm(a['K'],K,nn)
        confirm(a['B'],B,nn)
        require((P,mixed)==(g['prime_equalities'],g['mixed_equalities']),'counts')
        Hraw=rational(a['H'])*nn;term=[0]*(n+1);newcap=(0,0)
        pset=set(ps)
        reverse={}
        for d in range(2,n+1):
            w=0 if gcd(d,base)>1 else amp(low_f[d],z,weights)**2
            if not w:continue
            term[d]=F(Q*w,d)
            if d not in period_cache:
                t=isqrt(Q//d);bd,bt=fitted(t,1);c=Counter()
                for x,i in bt.items():
                    for y,j in bt.items():c[lcm(x,y)]+=i*j
                num=sum(v*((U//(d*r))-(L//(d*r)))for r,v in c.items())
                require(max(d*r for r in c)<=Q,'slice projection support')
                odd=(U//d-L//d)-(U//(2*d)-L//(2*d))
                period_cache[d]=(F(num,bd**2),odd)
            sq,odd=period_cache[d];old=min(odd,int(sq))
            new=min(small_caps[d],old)
            require(incidence[d]<=new,'counterexample to improved supported cap')
            newcap=add(newcap,price(w*new,logratio(L,d)))
            if d>z and d in pset:
                t=isqrt(Q//d)
                grp=reverse.setdefault(t,[F(),0,0,[]])
                grp[0]+=sq;grp[1]+=odd;grp[2]+=old;grp[3].append(d)
        require(sum(term)==Hraw,'independent exact H')
        confirm(a['B_over_H'],B,Hraw);confirm(g['G_over_H'],G,Hraw)
        confirm(g['R'],R,nn)
        for t,dmin,dmax,length,cap,ufloor,hfloor in a['reverse_blocks']:
            ut,oc,prev,ds=reverse[t]
            require([min(ds),max(ds),len(ds)]==[dmin,dmax,length],'reverse members')
            require(int(ut)==ufloor and cap==min(oc,ufloor,hfloor),'block')
            require(ufloor<=hfloor and prev<=cap,'joint grouping necessarily monotone upward')
        m=s['quotient_counterexample']
        if m:
            h=m['pe'];k0=m['k'];qfit,qs=fitted(m['t'],base)
            amp_full=F(amp(factor(m['m'],ps),z,weights),den)
            amp_small=F(amp(factor(k0,ps),m['t'],qs),qfit)
            require(L<m['m']==h*k0<=U and gcd(k0,base)==1,'counterexample location')
            require(amp_full==rational(m['full_amplitude']) and amp_small==rational(m['quotient_amplitude']) and amp_full**2>amp_small**2,'bare refit')
        clocks=Counter()
        def watch(l,u,d):
            require((l,u)==(L,U) and 1<=d<=Q,'illegal period in original K majorant')
            clocks[d]+=1
            return u//d-l//d
        forecast.count=watch;quotient.count=watch
        v0=forecast.safe_charges(n,base,z,ps)[0]
        v1=[[int(e) for e in vs] for vs in quotient.per_case(n,base)['upper_numerators']]
        costs=[]
        for v in v0+v1:
            require(len(v)==len(ps),'p-index')
            require(all(nn*val>=k[p]*publ_den for p,val in zip(ps,v)),'a per-prime upper underestimated the true prime-power charge')
            cost=(0,0)
            for p,x in zip(ps,v):cost=add(cost,price(x,logint(p)))
            costs.append(cost)
        archive_costs=[forecast.two(ps,v)[1] for v in v0+v1]+[int(M*publ_den//nn)*forecast.logtick(U)[1]]
        methods=('direct shrink','truncated Cauchy','per-event minimum','corrected quotient square','signed expansion','per-power minimum','total log U')
        winners=[name for name,value in zip(methods,archive_costs) if value==min(archive_costs)]
        cost=price(M*publ_den//nn,logint(U));costs.append(cost)
        Mp=M*publ_den//nn
        low=sub(price(Mp,logint(L)),(min(t[0]for t in costs),min(t[1]for t in costs)))
        expect=store_bounds(low,Hraw*publ_den/nn)[0]
        require(abs(expect-s['best_safe_over_H_lower'])<=1,'independent rounding of B_safe')
        # Fresh alternatives also use only periods <=Q. Exact log(m) improves the termwise
        # total-debit upper and is valid on every slot; the new mixed cap uses wheel exclusions.
        supported_upper=(0,0)
        selector=[0]*Q
        for d,v in weights.items():
            for i in range((-L-1)%d,Q,d):selector[i]+=v
        for i,v in enumerate(selector):
            m=L+1+i
            if gcd(m,base)==1:
                supported_upper=add(supported_upper,price(v*v,lognear(m,L)))
        certified_B_alt=max(s['best_safe_over_H_lower'],store_bounds((-supported_upper[1],-supported_upper[0]),Hraw)[0])
        nc=store_bounds(newcap,Hraw)
        require(nc[1]<=a['mixed_caps']['slice']['over_H'][1]+1,'alternative cap')
        alternative_over_full+=int(nc[1]<a['B_over_H'][0])
        rows.append(dict(N=n,base=base,P=P,mixed_incidence=mixed,majorant_checks=6*len(ps),
            support_calls=sum(clocks.values()),max_accessed_period=max(clocks),
            best_archived_safe_ratio_lower=s['best_safe_over_H_lower'],alternative_supported_ratio_lower=certified_B_alt,
            archived_winning_K_upper_methods=winners,B_over_H=a['B_over_H'],observed_G_over_H=g['G_over_H'],old_slice_cap=a['mixed_caps']['slice']['over_H'],
            reverse_cap=a['mixed_caps']['joint']['over_H'],improved_slice_cap=nc,
            corrected_alternative_cap_below_physical_B=nc[1]<a['B_over_H'][0],
            independent_counterexample_checked=m is not None))
    return dict(scale=SHOW,archive_hash=PIN,rows=rows,
        improved_cap_below_full_B_cells=alternative_over_full,
        peak_archived_safe_lower=max(r['best_archived_safe_ratio_lower']for r in rows),
        reverse_cap_weakly_above_slice_all_cells=all(r['reverse_cap'][0]>=r['old_slice_cap'][0]for r in rows),
        chronological_class='retrospective audit of sealed records')
def main():
    sys.set_int_max_str_digits(0)
    pa=ArgumentParser();pa.add_argument('archive',type=Path);pa.add_argument('output',type=Path);args=pa.parse_args()
    require(hashlib.sha256(args.archive.read_bytes()).hexdigest()==PIN,'v16 artifact hash')
    with TemporaryDirectory(prefix='selberg_audit_room_')as tmp:
        root=Path(tmp); sd=root/'selberg';sd.mkdir()
        with ZipFile(args.archive)as z:
            pre=args.archive.stem+'/selberg/'
            if pre+'forecast.py' not in z.namelist():pre=next(k[:-len('forecast.py')]for k in z.namelist()if k.endswith('/selberg/forecast.py'))
            for f in ('forecast.py','quotient.py','arithmetic.py','prospective.json','physical.json','quotient_audit.json'):
                (sd/f).write_bytes(z.read(pre+f))
        receipt=run(root)
    args.output.write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n')
if __name__=='__main__': main()
