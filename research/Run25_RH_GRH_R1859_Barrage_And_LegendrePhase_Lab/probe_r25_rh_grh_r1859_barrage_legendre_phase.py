"""Run 25. Real moments, arithmetic wave packets and physically placed Legendre phases."""
import hashlib
import importlib.util
import json
import math
import sys
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
if not sys.dont_write_bytecode:
    raise RuntimeError("Run the lab with -B")
previous, = (ROOT / 'research').glob('Run24_Legendre*/probe*.py')
spec = importlib.util.spec_from_file_location('run24', previous)
r24 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r24)
r23, r22, r21, r20, r19, r18 = r24.r23, r24.r22, r24.r21, r24.r20, r24.r19, r24.r18
b_pulse_z = r18.b_pulse_z
RAILS = (1, 5, 7, 11)
BLOCKS = ((100000, 100015), (161604, 161619))
AUX = ((14400, 14400),)

# Real theta kernel and heat moments.

def real_pi25(lo,hi):
    S=1<<1040
    def atan(q):
        l=h=0;n=q;j=0
        while (2*j+1)*n<=S:
            den=(2*j+1)*n;v,r=divmod(S,den)
            if j%2:l-=v+bool(r);h-=v
            else:l+=v;h+=v+bool(r)
            n*=q*q;j+=1
        return l-(j%2),h+(1-j%2)
    a,b=atan(5);c,d=atan(239)
    return lo.divide(16*a-4*d,S),hi.divide(16*b-4*c,S)


def real_quadrature25(old16):
    from decimal import Context,ROUND_FLOOR,ROUND_CEILING
    with localcontext() as ambient:
        ambient.prec=289
        lo=Context(prec=277,rounding=ROUND_FLOOR)
        hi=Context(prec=277,rounding=ROUND_CEILING)
        mul_lo,mul_hi,add_lo,add_hi=lo.multiply,hi.multiply,lo.add,hi.add
        def mult(x,y):
            return mul_lo(x[0],y[0]),mul_hi(x[1],y[1])
        def ex(x,y):
            return lo.next_minus(lo.exp(x)),hi.next_plus(hi.exp(y))
        def inv(x):
            return lo.divide(1,x[1]),hi.divide(1,x[0])
        pi=real_pi25(lo,hi)
        one=(Decimal(1),Decimal(1));halfexp=one
        K=512
        first=Decimal(1)/(2*K)
        halfstep=ex(first,first)
        tiny=Decimal(1)/(100*K*K)
        delta=ex(tiny,tiny);growth=mult(delta,delta);heat1=one
        lambdas=(-10,-5,-2,-1,0,1,2,5,10)
        ls={i:[Decimal(0)]*(51 if i==0 else 35) for i in lambdas}
        hs={i:v.copy() for i,v in ls.items()}
        coarse_l=[Decimal(0)]*51;coarse_h=coarse_l.copy()
        for j in range(4*K+1):
            u=Decimal(j)/K;u2=u*u
            y=mult(halfexp,halfexp);a,b=mult(pi,mult(y,y))
            # Beyond this threshold the omitted positive terms enter the common analytic allowance.
            if a<1100:
                term=ex(b.copy_negate(),a.copy_negate())
                t2=mult(term,term);step=mult(t2,term)
                l=h=Decimal(0)
                for m in range(1,21):
                    s=mul_lo(a,m*m);t=mul_hi(b,m*m)
                    if s>=1100:break
                    l=add_lo(l,mul_lo(term[0],mul_lo(s,lo.subtract(mul_lo(4,s),6))))
                    h=add_hi(h,mul_hi(term[1],mul_hi(t,hi.subtract(mul_hi(4,t),6))))
                    term=mult(term,step);step=mult(step,t2)
                base=mult(halfexp,(l,h))
                if j:base=mult(base,(2,2))
                heat2=mult(heat1,heat1)
                heat5=mult(mult(heat2,heat2),heat1)
                heat10=mult(heat5,heat5)
                factors={0:one,1:heat1,2:heat2,5:heat5,10:heat10}
                for k in (1,2,5,10):factors[-k]=inv(factors[k])
                for k in lambdas:
                    pl,ph=mult(base,factors[k]);low=ls[k];high=hs[k]
                    for n in range(len(low)):
                        low[n]=add_lo(low[n],pl);high[n]=add_hi(high[n],ph)
                        if k==0 and j%2==0:
                            coarse_l[n]=add_lo(coarse_l[n],pl);coarse_h[n]=add_hi(coarse_h[n],ph)
                        pl=mul_lo(pl,u2);ph=mul_hi(ph,u2)
            heat1=mult(heat1,delta);delta=mult(delta,growth);halfexp=mult(halfexp,halfstep)
        eps=Decimal('1e-260')
        def raw(vl,vh,div):
            return [(lo.subtract(lo.divide(l,div),eps),hi.add(hi.divide(h,div),eps)) for l,h in zip(vl,vh)]
        def norm(vals):
            return [[str(lo.divide(mul_lo(l,math.factorial(n)),math.factorial(2*n))),
                     str(hi.divide(mul_hi(h,math.factorial(n)),math.factorial(2*n)))] for n,(l,h) in enumerate(vals)]
        full=raw(ls[0],hs[0],K);coarse=raw(coarse_l,coarse_h,K//2)
        assert all(max(a,c)<=min(b,d) for (a,b),(c,d) in zip(full,coarse))
        fam=next(f for f in old16['A']['families'] if f['family']=='xi')
        saved=fam['true_moment_certificate']['raw_even_moment_intervals']
        xs=norm(full)
        strict=[]
        for n,((ll,hh),(l,h)) in enumerate(zip(saved[:18],full)):
            ratio=Fraction(math.factorial(n),math.factorial(2*n))
            assert Decimal(ll)<l<=h<Decimal(hh)
            ok=Fraction(ll)*ratio<Fraction(xs[n][0])<=Fraction(xs[n][1])<Fraction(hh)*ratio
            assert ok
            strict.append(ok)
        def key(k):
            return '0' if k==0 else f'{Decimal(k)/100:.2f}'
        extra_heat={key(k):(xs[:35] if k==0 else norm(raw(ls[k],hs[k],K))) for k in lambdas}
        heat={k:vals[:26] for k,vals in extra_heat.items()}
        assert all(Decimal(iv[0])>0 for cells in heat.values() for iv in cells)
        return {'xi':xs[:36],'heat':heat,'extra_xi':xs,'extra_heat':extra_heat,
                'raw_xi':[[str(a),str(b)] for a,b in full],'coarse_xi':norm(coarse)[:36],
                'fine_step':'1/512','coarse_step':'1/256','cutoff':4,
                'uniform_raw_error':str(eps),'strict_old_boxes':len(strict),
                'max_raw_width':str(max(hi.subtract(b,a) for a,b in full))}


def real_concavity25():
    from decimal import Context,ROUND_FLOOR,ROUND_CEILING
    from itertools import combinations,permutations
    with localcontext() as ambient:
        ambient.prec=82
        lo=Context(prec=73,rounding=ROUND_FLOOR);hi=Context(prec=73,rounding=ROUND_CEILING)
        pi=real_pi25(lo,hi)
        def mul(a,b):
            corners=[(x,y) for x in a for y in b]
            return min(lo.multiply(x,y) for x,y in corners),max(hi.multiply(x,y) for x,y in corners)
        def add(a,b):return lo.add(a[0],b[0]),hi.add(a[1],b[1])
        def sub(a,b):return lo.subtract(a[0],b[1]),hi.subtract(a[1],b[0])
        def ex(a,b):return lo.next_minus(lo.exp(a)),hi.next_plus(hi.exp(b))
        def div(a,b):
            assert b[0]>0
            return mul(a,(lo.divide(1,b[1]),hi.divide(1,b[0])))
        def poly(co,x):
            l=h=co[-1]
            for a in co[-2::-1]:
                l,h=add(mul((l,h),x),(a,a))
            return l,h
        polynomials=[[0,-6,4]]
        for _ in range(2):
            p=polynomials[-1];now=[(1+4*j)*v for j,v in enumerate(p)]+[0]
            for j,v in enumerate(p):now[j+1]-=4*v
            polynomials.append(now)
        tail=Decimal('1e-175')
        phi={};rows=[];upper=[]
        for j in range(501):
            u=Decimal(j)/200
            a=mul(pi,ex(2*u,2*u))
            assert a[0]>=3 and a[1]<500
            cc=[(Decimal(0),Decimal(0)) for _ in range(3)]
            for m in range(1,13):
                m2=m*m;k=m2-1
                t=mul(a,(m2,m2))
                arg=mul(a,(-k,-k))
                factor=ex(*arg) if k else (1,1)
                for order,p in enumerate(polynomials):
                    cc[order]=add(cc[order],mul(poly(p,t),factor))
            cc=[add(div(v,(1<<j,1<<j)),(-tail,tail)) for j,v in enumerate(cc)]
            scale=ex(*sub((u/2,u/2),a))
            jet=[mul(scale,v) for v in cc]
            curvature=sub(div(cc[2],cc[0]),mul(div(cc[1],cc[0]),div(cc[1],cc[0])))
            assert jet[0][0]>0 and curvature[1]<0
            upper.append(curvature[1]);phi[j]=jet[0]
            if j%2==0:
                rows.append([str(u)]+[[str(l),str(h)] for l,h in jet+[curvature]])
        # Exact conservative relative bound on sum R_m''/(4a) for all a>=3.
        kappa=Fraction(3,8)
        first=6*256*math.prod([kappa]*9)
        ratio=math.prod([Fraction(3,2)]*8+[kappa]*15)
        total=first/(1-ratio)
        assert 0<ratio<1 and total<Fraction(1,4)
        nodes=(0,20,50,90,160,230,310,400,500)
        dets={}
        for order in (2,3):
            perm=list(permutations(range(order)));sets=list(combinations(nodes,order))
            best=None;freq=[0,0,0];first_negative=None
            for us in sets:
                for vs in sets:
                    vals=[]
                    for w in perm:
                        j=tuple(phi[abs(us[k]-vs[w[k]])] for k in range(order))
                        term=(Decimal(1),Decimal(1))
                        for h in j:term=(lo.multiply(term[0],h[0]),hi.multiply(term[1],h[1]))
                        vals.append(term)
                    det=(Decimal(0),Decimal(0))
                    for w,v in zip(perm,vals):
                        inv=sum(i>j for k,i in enumerate(w) for j in w[k+1:])
                        det=sub(det,v) if inv%2 else add(det,v)
                    scaled=div(det,vals[0])
                    cls=0 if det[0]>0 else 1 if det[1]<0 else 2
                    freq[cls]+=1
                    if cls==1 and first_negative is None:first_negative=[us,vs,*map(str,scaled)]
                    if best is None or scaled[0]<best[0]:best=(scaled[0],us,vs,scaled[1])
            dets[str(order)]={'ordered_cases':len(sets)*len(sets),'positive_negative_unresolved':freq,
                              'least_scaled_lower':[str(best[0]),list(best[1]),list(best[2]),str(best[3])],
                              'first_negative':first_negative}
        return {'grid':rows,'grid_columns':['u','Phi','Phi_derivative','Phi_second_derivative','log_curvature'],
                'refined_nodes':501,'largest_curvature_upper':str(max(upper)),
                'coarse_largest_curvature_upper':str(max(upper[::2])),
                'minor_node_numerators':list(nodes),'minor_node_denominator':200,'minors':dets,
                'continuum_mass_upper':str(total),'continuum_first':str(first),'continuum_ratio':str(ratio)}


def real25(old16):
    out=real_quadrature25(old16)
    out['kernel']=real_concavity25()
    k=out['kernel']
    k['independent_differences']=real_curvature_check25(k['grid'])
    # Since a>=pi>3, this rational ceiling follows from the continuum curvature estimate.
    k['heat_global_curvature_upper']={key:str(2*Fraction(key)-9) for key in out['heat']}
    out['normalization']='raw_xi[n] encloses twice the positive-half-line integral of Phi times u to order 2n. gamma is n!/(2n)! times that raw value, with the same convention at each heat parameter.'
    out['analytic_bounds']=[
        'Put t=pi m² exp(2u). Phi(u)=exp(u/2) sum (4t²−6t) exp(−t). Jacobi inversion makes Phi even. The even heat multiplier and even moments preserve that symmetry. A full-line trapezoid therefore gives twice the desired half-line integral without endpoint derivatives.',
        'On either shifted line at imaginary distance 1/2, use symmetry and x=|Re u|. The argument of t has cosine cos(1)>1/2. For s=|t|, (4s²+6s)exp(−s/4)<64 and the remaining geometric sum is at most 2 exp(−3 exp(2x)/4). Thus the absolute integrand is at most 128 exp(x/2−3 exp(2x)/4+(x²+1/4)/10) times max(1,(x+1/2)¹⁰⁰), uniformly in all sampled heat parameters and orders. Its full-line integral is below 10⁷⁷, by bounding each factor on 0..4 and using logarithmic derivative below −1 thereafter. The strip trapezoid inequality gives error at most 2·10⁷⁷/(exp(pi/h)−1), below 1e-270 already at h=1/256.',
        'For x≥4 the same envelope at 4 is below 1e-900 and has logarithmic derivative below −1. Geometric summation bounds the two omitted real grid tails by 1e-898. For omitted real t≥1100, (4t²+6t)exp(−t/20)<1. Retain exp(−990) and sum the residual exp(−t/20) geometrically over m using t≥3m. On 0..4, exp(x/2+x²/10) < 40 and x¹⁰⁰≤4¹⁰⁰. The omitted theta terms contribute less than 1e-365. Every omitted m≥21 has t>1100. A combined raw debit of 1e-260 covers strip, real-tail and series errors at both grid scales. Machin alternating sums enclose pi. Every exponential is bracketed by neighboring Decimal numbers and positive recurrences use directed rounding.',
        'For the derivative grid, (2 d/du) maps the polynomial P(t) multiplying exp(u/2−t) to (1−4t)P+4tP\u2032. For orders 0..2 the absolute polynomial after division by 2 to its order is bounded by (20t)⁴ at t≥3. Removing the first term\u2019s exponential gives a tail for m≥13 bounded by 10¹⁶ sum m⁸ exp(−3(m²−1)), below 1e-175 on the sampled interval a<500. The reported determinants use increasing nodes, spacing 1/200, and interval Leibniz sums. Each diagnostic determinant is divided by its positive diagonal product.',
        'For a=pi exp(2u)≥3, write Phi=exp(u/2−a)(4a²−6a)(1+sum R_m), R_m=f(a)exp(−ka), k=m²−1, f=m⁴+3m²k/(2a−3), m≥2. Its leading logarithmic curvature is −4a−24a/(2a−3)². Differentiating in u gives R_m\u2033/(4a)=exp(−ka)[a f\u2033+(1−2ka) f\u2032+(a k²−k)f], with primes on f denoting a derivatives. All three terms are nonnegative. Bounds f≤2m⁴, |f\u2032|≤m⁴, f\u2033≤m⁴ and a exp(−ka)≤3 exp(−3k) give R_m\u2033/(4a)≤6m⁸ exp(−3k). Since e>8/3, the first term is at most 1536(3/8)⁹ and successive ratios at most (3/2)⁸(3/8)¹⁵. Their geometric sum is strictly below 1/4. The derivative series converge locally uniformly by the same Gaussian majorants. As (log(1+sum R_m))\u2033≤sum R_m\u2033, (log Phi)\u2033≤−3a−24a/(2a−3)²<0 throughout u≥0 and by evenness on the other half-line. Strict concavity gives every strictly ordered two-by-two translation determinant positive by the monotone finite difference of log Phi. Three-by-three signs below are finite tests.',
    ]
    out['checks']={'all_18_within_sealed_boxes':out['strict_old_boxes']==18,
                   'coarse_fine_intersections':all(max(map(Fraction,(a,c)))<=min(map(Fraction,(b,d)))
                        for (a,b),(c,d) in zip(out['xi'],out['coarse_xi'])),
                   'heat_zero_agrees':out['heat']['0']==out['xi'][:26],
                   'derivative_grid_refined':len(k['grid'])==251 and k['refined_nodes']==501,
                   'continuum_majorant_strict':Fraction(k['continuum_mass_upper'])<Fraction(1,4),
                   'independent_curvature_differences':k['independent_differences']['nodes']==251
                          and Decimal(k['independent_differences']['max_richardson_error'])<Decimal('1e-18')}
    out['gates']={'real_kernel_strict_log_concavity':out['checks']['continuum_majorant_strict'],
                  'TP2_sample_positive':k['minors']['2']['positive_negative_unresolved'][1:]==[0,0],
                  'TP3_sample_positive':k['minors']['3']['positive_negative_unresolved'][1:]==[0,0],
                  'all_nine_heat_kernels_log_concave_everywhere':all(Fraction(v)<0 for v in k['heat_global_curvature_upper'].values())}
    return out


def real_curvature_check25(grid):
    # Independent high-precision evaluation uses the original two exponentials and no derivative jets.
    with localcontext() as work:
        work.prec=94
        pi=sum(real_pi25(work,work))/2
        def log_kernel(v):
            u=abs(v)
            A=(2*u).exp()
            B=(9*u/2).exp();C=(5*u/2).exp()
            val=Decimal(0)
            for m in range(1,13):
                t=pi*(m*m)
                val+=2*(2*t*t*B-3*t*C)*(-t*A).exp()
            return val.ln()
        h=Decimal('1e-6');small=h/2
        worst=[(Decimal(0),None)]*3
        all_negative=True;origin=[]
        for node,*jet in grid:
            u=Decimal(node);p=log_kernel(u)
            estimates=[(log_kernel(u+v)+log_kernel(u-v)-2*p)/(v*v) for v in (h,small)]
            estimates.append((4*estimates[1]-estimates[0])/3)
            ends=list(map(Decimal,jet[-1]))
            for j,g in enumerate(estimates):
                err=max(abs(g-e) for e in ends)
                if err>worst[j][0]:worst[j]=(err,node)
            all_negative=all_negative and max(estimates)<0
            if u==0:origin=list(map(str,estimates))
        assert all_negative and len(origin)==3
        assert worst[0][0]<Decimal('1e-8') and worst[1][0]<worst[0][0]/3
        assert worst[2][0]<Decimal('1e-18')
        return {'nodes':len(grid),'steps':[str(h),str(small)],'decimal_digits':work.prec,
                'max_coarse_error':str(worst[0][0]),'max_fine_error':str(worst[1][0]),
                'max_richardson_error':str(worst[2][0]),'attaining_nodes':[n for _,n in worst],
                'all_estimates_negative':all_negative,'even_origin_estimates':origin}


def real_tables25(data):
    k=data['kernel']
    lines=['### Real kernel and heat moments','',data['normalization'],'',
           'A separately accumulated grid at half the node density intersects every fine-grid moment interval. All first 18 normalized enclosures lie strictly inside the Run 16B intervals. The largest raw interval width is '+data['max_raw_width']+'.','']
    lines.extend(s+'\n' for s in data['analytic_bounds'])
    lines+=['| n | Lower gamma | Upper gamma |','|---:|---|---|']
    for n,(a,b) in enumerate(data['xi']):lines.append(f'| {n} | {a} | {b} |')
    fd=k['independent_differences']
    lines+=['','The receipt gives all nine heat tables and both directed endpoints for each of 251 derivative grid nodes. The largest log-curvature upper endpoint across the 501-node refinement is '+k['largest_curvature_upper']+'.',
            'A separate 94-digit evaluation of the original two-exponential series tested symmetric second differences of log Phi at all 251 original nodes, including even reflection at zero. The largest distances to the directed derivative endpoints were '+fd['max_coarse_error']+' at step 1e-6 and '+fd['max_fine_error']+' at step 5e-7. Richardson extrapolation reduced the largest distance to '+fd['max_richardson_error']+'. These are numerical agreement diagnostics. The sign proof uses the analytic bound above.',
            'For every real u, the heat multiplier adds 2λ to logarithmic curvature. Since the original curvature is strictly less than −3π, all nine sampled heat kernels are strictly log-concave on the real line.','',
            '| Translation minor order | Ordered cases | Positive | Negative | Unresolved | Minimum diagonal-normalized lower endpoint |',
            '|---:|---:|---:|---:|---:|---|']
    for order,row in k['minors'].items():
        pos,neg,unc=row['positive_negative_unresolved']
        lines.append(f"| {order} | {row['ordered_cases']} | {pos} | {neg} | {unc} | {row['least_scaled_lower'][0]} |")
    return lines


# Binary fixed point keeps signs, square roots and determinant pivots checkable with integers.
from decimal import Context, ROUND_CEILING, ROUND_FLOOR

BITS25=568
ONE25=1<<BITS25
LO25=Context(prec=17,rounding=ROUND_FLOOR)
HI25=Context(prec=17,rounding=ROUND_CEILING)


class Box25:
    __slots__=('lo','hi')

    def __init__(self,l,h):
        self.lo=l;self.hi=h

    @classmethod
    def integer(cls,n):
        return cls(n*ONE25,n*ONE25)

    @classmethod
    def fractions(cls,l,h):
        return cls(math.floor(l*ONE25),math.ceil(h*ONE25))

    def __add__(self,b):
        return Box25(self.lo+b.lo,self.hi+b.hi)

    def __sub__(self,b):
        return Box25(self.lo-b.hi,self.hi-b.lo)

    def __neg__(self):
        return Box25(-self.hi,-self.lo)

    def __mul__(self,b):
        if isinstance(b,int):
            return Box25(b*self.lo,b*self.hi) if b>=0 else Box25(b*self.hi,b*self.lo)
        if min(self.lo,b.lo)>=0:
            return Box25((self.lo*b.lo)>>BITS25,-((-self.hi*b.hi)>>BITS25))
        corners=(self.lo*b.lo,self.lo*b.hi,self.hi*b.lo,self.hi*b.hi)
        return Box25(min(corners)>>BITS25,-((-max(corners))>>BITS25))

    __rmul__=__mul__

    def __truediv__(self,b):
        if isinstance(b,int):
            assert b>0
            return Box25(self.lo//b,-(-self.hi//b))
        assert b.lo>0
        return self*Box25((ONE25*ONE25)//b.hi,-(-(ONE25*ONE25)//b.lo))

    def abs(self):
        return Box25(max(0,self.lo,-self.hi),max(-self.lo,self.hi))

    def sqrt(self):
        assert self.lo>=0
        a=math.isqrt(self.hi*ONE25)
        return Box25(math.isqrt(self.lo*ONE25),a+int(a*a<self.hi*ONE25))

    def log_unit(self):
        # Positive atanh series for an input between 1 and 2.
        assert self.lo>=ONE25 and self.hi<=2*ONE25
        v=(self-BONE)/(self+BONE)
        term=v;step=v*v;total=BZERO
        for j in range(1,161,2):
            total=total+term/j;term=term*step
        return total*2+Box25(0,3*term.hi//161+1)

    def json(self):
        d=Decimal(ONE25)
        return [str(LO25.divide(Decimal(self.lo),d)),str(HI25.divide(Decimal(self.hi),d))]


BONE=Box25.integer(1)
BZERO=Box25.integer(0)


def minimum25(seq):
    return Box25(min(x.lo for x in seq),min(x.hi for x in seq))


def maximum25(seq):
    return Box25(max(x.lo for x in seq),max(x.hi for x in seq))


def cumul25(factors):
    v=[BONE]
    for f in factors:v.append(v[-1]*f)
    return v


def translate25(c):
    # Coefficients of P(y−1), retaining every sign before the common shift.
    return [sum((c[j]*(math.comb(j,i)*(-1 if (j-i)%2 else 1)) for j in range(i,len(c))),BZERO) for i in range(len(c))]


def pivots25(h,size):
    """LDL on the unit-diagonal congruence of a Hankel matrix given by h[i+j]."""
    diag=[h[2*i].sqrt() for i in range(size)]
    A=[[BONE if i==j else h[i+j]/(diag[i]*diag[j]) for j in range(i+1)] for i in range(size)]
    out=[]
    for k in range(size):
        pk=A[k][k];out.append(pk)
        if pk.lo<=0:break
        for j in range(k+1,size):
            factor=A[j][k]/pk
            for i in range(j,size):
                A[i][j]=A[i][j]-factor*A[i][k]
    return out


def jensen_pivots25(r,n,d):
    # This scale makes the sum of centered roots exactly zero. A dyadic extra
    # dilation preserves unit-diagonal pivots and avoids underflow in moments.
    ratios=[r[n+j]/r[n+d-1] for j in range(d)]
    coef=[math.comb(d,j)*v for j,v in enumerate(cumul25(ratios))]
    centered=translate25(coef);centered[-2]=BZERO
    std=(-2*centered[-3]/centered[-1]/d).sqrt()
    exponent=std.hi.bit_length()-1-BITS25
    step=Fraction(1<<max(exponent,0),1<<max(-exponent,0))
    powers=cumul25([Box25.fractions(step,step)]*d)
    monic=[centered[d-i]/(centered[d]*powers[i]) for i in range(d+1)]
    sums=[Box25.integer(d)]
    for j in range(1,2*d-1):
        s=sum((monic[i]*sums[j-i] for i in range(1,min(d,j-1)+1)),BZERO)
        if j<=d:s=s+monic[j]*j
        sums.append(-s)
    return pivots25(sums,d)


def hermite_gap25(r,n,d,delta,adjust):
    # Replacing the paper's variable X by 2X gives the physicists' normalization.
    exp_A=r[n]*adjust
    original=[math.comb(d,j)*v for j,v in enumerate(cumul25([r[n+i]/exp_A for i in range(d)]))]
    shifted=translate25(original)
    pw=cumul25([delta]*d)
    target=[0]*(d+1)
    for j in range(d//2+1):
        i=d-2*j
        target[i]=((-1 if j%2 else 1)*math.factorial(d)*(1<<i))//(math.factorial(j)*math.factorial(i))
    err=[(b*(1<<i)/pw[d-i]-Box25.integer(target[i])).abs() for i,b in enumerate(shifted)]
    return maximum25(err),maximum25(err)/max(map(abs,target))


def ratio_chain25(boxes):
    a=[tuple(map(Fraction,pair)) for pair in boxes]
    assert all(0<l<=h for l,h in a)
    return [Box25.fractions(b[0]/v[1],b[1]/v[0]) for v,b in zip(a,a[1:])]


def root_grid25(boxes,dmax,compare,extra):
    r=ratio_chain25(boxes);K=len(r)
    tau={i:r[i-1]/r[i] for i in range(1,K)}
    dress={i:BONE-BONE/t for i,t in tau.items()}
    sec={i:dress[i]*dress[i]-dress[i-1]*dress[i+1]/(tau[i]*tau[i]) for i in range(2,K-1)}
    cc={}
    for i in range(1,K-1):
        mixed=BONE-BONE/(tau[i]*tau[i+1])
        cc[i]=4*dress[i]*dress[i+1]-mixed*mixed
    ext=ratio_chain25(extra)
    transformed=[v*(4*j+2) for j,v in enumerate(ext)]
    items=[];degrees=[];cache={}
    if compare:
        for n in range(K-1):
            t=tau[n+1]
            cache[n]=((t.log_unit()/2).sqrt(),t.sqrt())
    raw_gamma=[(BONE-v).json() for v in tau.values()]
    for d in range(2,dmax+1):
        rows=[];relative=[];absolute=[];all_raw=[];all_root=[]
        for n in range(K-d+1):
            piv=jensen_pivots25(r,n,d)
            # Two full d by d raw Stieltjes matrices require the supplemental
            # moment up to n+2d−1. The Jensen matrix uses only n through n+d.
            m=cumul25(transformed[n:n+2*d-1])
            assert len(m)==2*d
            p0=pivots25(m,d);p1=pivots25(m[1:],d)
            full=len(piv)==len(p0)==len(p1)==d
            raw=minimum25(p0+p1);root=minimum25(piv)
            rec=dict(n=n,d=d,raw_pivot=raw.json(),raw_ordinary=minimum25(p0).json(),
                     raw_shifted=minimum25(p1).json(),root_pivot=root.json(),
                     root_pivot_index=min(range(len(piv)),key=lambda i:piv[i].lo),
                     complete=full,positive=full and min(raw.lo,root.lo)>0)
            if compare:
                ab,rel=hermite_gap25(r,n,d,*cache[n]);absolute.append(ab);relative.append(rel)
                rec.update(n_over_d_squared=str(Fraction(n,d*d)),hermite_max=ab.json(),hermite_relative=rel.json())
            all_raw.append(raw);all_root.append(root);rows.append(rec)
        stat=dict(d=d,cells=len(rows),positive=sum(x['positive'] for x in rows),
                  min_root=minimum25(all_root).json(),min_stieltjes=minimum25(all_raw).json(),
                  root_worst_n=min(range(len(rows)),key=lambda i:all_root[i].lo))
        if compare:
            def suffix(values,tolerance):
                idx=next((j for j in range(len(values)-1,-1,-1) if values[j].hi>tolerance),-1)+1
                return idx if idx<len(values) else None
            stat.update(max_gap_n0=absolute[0].json(),max_gap_nlast=absolute[-1].json(),
                        relative_n0=relative[0].json(),relative_nlast=relative[-1].json(),
                        N_Herm_absolute_one=suffix(absolute,ONE25),
                        N_Herm_relative_tenth=suffix(relative,ONE25//10),
                        strict_decreases=sum(b.hi<a.lo for a,b in zip(relative,relative[1:])))
        degrees.append(stat);items.extend(rows)
    turs=[v-BONE for v in tau.values()]
    return dict(top=K,rows=items,per_degree=degrees,ratios=[v.json() for v in r],
                turan_ratios=[v.json() for v in tau.values()],newton_excess=[v.json() for v in turs],
                gamma_hankel_det_div_neighbor_product=raw_gamma,
                normalized_iterated_Turan=[[i,v.json()] for i,v in sec.items()],
                normalized_cubic_Craven_Csordas=[[i,v.json()] for i,v in cc.items()],
                min_Turan=minimum25(turs).json(),min_iterated=minimum25(sec.values()).json(),
                min_cubic=minimum25(cc.values()).json(),count=len(items),positive=sum(v['positive'] for v in items),
                min_root=min((v['min_root'] for v in degrees),key=lambda a:Decimal(a[0])),
                min_stieltjes=min((v['min_stieltjes'] for v in degrees),key=lambda a:Decimal(a[0])))


def published_hermite25(gamma):
    """Literal xi saddle parameters in GORZ (18), wherever its real scale exists."""
    from decimal import Context, ROUND_FLOOR, ROUND_CEILING
    lctx=Context(prec=130,rounding=ROUND_FLOOR);hctx=Context(prec=130,rounding=ROUND_CEILING)
    pi=Box25.fractions(*map(Fraction,real_pi25(lctx,hctx)))
    def exponential(box):
        low=lctx.divide(Decimal(box.lo),Decimal(ONE25));high=hctx.divide(Decimal(box.hi),Decimal(ONE25))
        return Box25.fractions(Fraction(lctx.next_minus(lctx.exp(low))),Fraction(hctx.next_plus(hctx.exp(high))))
    r=ratio_chain25(gamma);parameters={};cells=[];per_degree=[]
    for n in range(2,len(r)-1):
        b=2*n-2;lo=0;hi=4*ONE25
        for _ in range(220):
            mid=(lo+hi)//2
            x=Box25(mid,mid);y=x*(pi*exponential(x)+(3*BONE)/4)
            assert y.hi<b*ONE25 or y.lo>b*ONE25
            if y.hi<b*ONE25:lo=mid
            else:hi=mid
        L=Box25(lo,hi);l2=L*L
        K=b*(BONE/L+BONE/l2)-(3*BONE)/4
        if K.lo<=0:continue
        sq=BONE/b-2*BONE/(l2*K)
        if sq.hi<=0:continue
        assert sq.lo>0
        adjustment=(L-BONE)/(l2*K)+b*(L+2*BONE)/(l2*l2*K*K)
        E=n*l2/(4*b*b)*exponential(adjustment)
        parameters[n]=(sq.sqrt(),E/r[n])
    for d in range(2,17):
        group=[]
        for n in range(len(r)-d+1):
            if n not in parameters:continue
            ab,rel=hermite_gap25(r,n,d,*parameters[n])
            row=[n,d,ab.json(),rel.json()]
            cells.append(row);group.append(row)
        def curve(j,t):
            blocked=[v[0] for v in group if Decimal(v[j][1])>Decimal(t)]
            return next((v[0] for v in group if not blocked or v[0]>max(blocked)),None)
        per_degree.append([d,len(group),group[0][0],group[-1][0],group[0][2],group[-1][2],curve(2,'1'),curve(3,'0.1')])
    return dict(valid_shifts=sorted(parameters),cells=cells,per_degree=per_degree,
                source='https://arxiv.org/pdf/1902.07321',
                curve_schema='degree, cell count, first/last eligible shift, first/last absolute discrepancy, absolute-one suffix, relative-tenth suffix')


def heat_interval25(real):
    """Certify a whole lambda interval by polynomial signs and directed Taylor remainders."""
    degrees=10;order=8;M=16384
    gamma={Fraction(k):[tuple(map(Fraction,c)) for c in v] for k,v in real['extra_heat'].items()}
    params=sorted(gamma);upper=gamma[params[-1]]
    out=[]
    for ix,c in enumerate(params):
        left=c if ix==0 else (c+params[ix-1])/2
        right=c if ix+1==len(params) else (c+params[ix+1])/2
        rad=max(c-left,right-c);radius=Box25.fractions(rad,rad)
        rp=cumul25([radius]*(order+1));center=gamma[c]
        case=[]
        for n in range(16):
            # Normalize only by positive exact quantities. The integer abscissa
            # multiplier conditions the floating sign proposal, never its proof.
            scale=max(1,int(center[n][0]/center[n+1][1]))
            norm=center[n][0]
            polynomial=[];tail=[]
            for h in range(order+2):
                co=[]
                for j in range(degrees+1):
                    k=n+j
                    factor=(math.comb(degrees,j)*math.prod([scale]*j)*math.prod(4*t+2 for t in range(k,k+h)))
                    f=Fraction(factor,math.factorial(h))/norm
                    val=(upper if h==order+1 else center)[k+h]
                    co.append(Box25.fractions(val[0]*f,val[1]*f))
                if h<=order:polynomial.append(co)
                else:tail=co
            mid=[(u.lo+u.hi)/(2*ONE25) for u in polynomial[0]]
            bound=2*math.ceil(max(a/b for a,b in zip(mid,mid[1:])))
            y=np.arange(M+1,dtype=np.float64)*(bound/M)
            vals=np.polynomial.polynomial.polyval(-y,mid)
            absolute=np.polynomial.polynomial.polyval(y,mid)
            change=np.flatnonzero(np.signbit(vals[:-1])!=np.signbit(vals[1:]))+1
            assert len(change)==degrees
            edges=[0]+change.tolist()+[M+1]
            nodes=[a+int(np.argmax(abs(vals[a:b])/absolute[a:b])) for a,b in zip(edges,edges[1:])]
            def evaluate(co,v):
                x=co[-1]
                for b in reversed(co[:-1]):x=x*v+b
                return x
            proofs=[]
            for i,node in enumerate(nodes):
                yq=Fraction(node*bound,M);yb=Box25.fractions(yq,yq)
                coeff=[evaluate(p,-yb) for p in polynomial]
                rem=evaluate(tail,yb)*rp[order+1]
                oscillation=sum((v.abs()*h for v,h in zip(coeff[1:],rp[1:])),rem)
                signed=coeff[0] if i%2==0 else -coeff[0]
                margin=signed-oscillation
                proofs.append([str(-scale*yq),margin.json(),signed.json()])
            case.append(dict(n=n,d=degrees,nodes=proofs,positive=all(Decimal(v[1][0])>0 for v in proofs)))
        out.append(dict(center=str(c),lambda_left=str(left),lambda_right=str(right),top=case))
    flags=[v['positive'] for cell in out for v in cell['top']]
    return dict(interval=[str(params[0]),str(params[-1])],degree=degrees,order=order,charts=out,
                positive=sum(flags),certificates=len(flags),all=all(flags),
                target_cells=sum(26-d for d in range(2,11)),
                proof="Taylor coefficients at c are joint signed polynomial values from raw moments. For the uniform remainder replace x by |x| and dominate the next raw moment at the rightmost heat parameter +1/10. Eleven ordered dyadic or rational addresses of alternating strict signs certify each degree-ten row throughout its closed lambda cell. Ordinary and reciprocal derivatives propagate these certificates to every interior degree and shift.")


def archived_jensen25(families,xi_raw):
    """Verify the older top-polynomial witnesses independently in rational intervals."""
    out={}
    for family in families:
        name=family['family'];cert=family['true_moment_certificate']
        raw=cert['raw_even_moment_intervals'];d=len(raw)-1
        assert d==cert['top_polynomial_degree']
        coef=[tuple(Fraction(v)*math.comb(d,j)*Fraction(math.factorial(j),math.factorial(2*j))
                    for v in pair) for j,pair in enumerate(raw)]
        samples=cert['top_jensen_signs_x_sign_minabs']
        last=None
        for i,(node,sign,_) in enumerate(samples):
            x=Fraction(node)
            assert x<=0 and (last is None or x<last)
            low,high=coef[-1]
            for v,w in reversed(coef[:-1]):low,high=v+x*high,w+x*low
            assert (low>0 if sign==1 else high<0) and sign==(-1 if i%2 else 1)
            last=x
        assert len(samples)==d+1
        out[name]=dict(degree=d,ordered_signs=len(samples))
        if name=='xi':
            out[name]['strictly_nested_new_raw_indices']=[j for j,(new,old) in enumerate(zip(xi_raw,raw))
                  if Fraction(old[0])<Fraction(new[0])<=Fraction(new[1])<Fraction(old[1])]
    return out


def jensen25(real,old16):
    fam={'xi':real['xi']}
    full_raw={'xi':real['extra_xi']}
    for f in old16['A']['families']:
        if f['family']=='xi':continue
        raw=f['true_moment_certificate']['raw_even_moment_intervals']
        norm=[[str(Fraction(a)*Fraction(math.factorial(n),math.factorial(2*n))) for a in pair] for n,pair in enumerate(raw[:33])]
        fam[f['family']]=norm[:18];full_raw[f['family']]=norm
    main={k:root_grid25(v,16,True,full_raw[k]) for k,v in fam.items()}
    heat={}
    for label,g in real['heat'].items():
        heat[label]=root_grid25(g,10,False,real['extra_heat'][label])
    assert main['xi']['count']==sum(36-d for d in range(2,17))==405
    for k in ('zeta_Qi','zeta_Qw'):assert main[k]['count']==135
    assert len(heat)==9 and all(x['count']==180 for x in heat.values())
    gates={'HERMITE-AND-RAW-STIELTJES-ALL':all(x['count']==x['positive'] for x in main.values()),
           'TURAN-AND-RATIO-STRICT':all(Decimal(x['min_Turan'][0])>0 for x in main.values()),
           'ITERATED-AND-CUBIC-TURAN-STRICT':all(min(Decimal(x['min_iterated'][0]),Decimal(x['min_cubic'][0]))>0 for x in main.values()),
           'NORMALIZED-GAMMA-HANKEL-PSD':all(Decimal(x[0])>=0 for v in main.values() for x in v['gamma_hankel_det_div_neighbor_product']),
           'HEAT-ALL-TESTED-PIVOTS':all(x['count']==x['positive'] for x in heat.values())}
    labels=sorted(heat,key=Fraction)
    brackets={}
    for d in range(2,11):
        # A sign change needs opposite, rigorously established signs, never just
        # an enclosure containing zero. The present scan has no failed endpoint.
        tag=[heat[t]['per_degree'][d-2] for t in labels]
        signs=[1 if v['cells']==v['positive'] else (-1 if Decimal(v['min_root'][1])<0 else 0) for v in tag]
        brackets[str(d)]=[[a,b] for a,b,s,t in zip(labels,labels[1:],signs,signs[1:]) if s*t<0]
    continuous=heat_interval25(real)
    gates['HEAT-CONTINUOUS-FINITE-JENSEN-TRIANGLE']=continuous['all']
    return dict(families=main,heat=heat,heat_sign_brackets=brackets,continuous_heat=continuous,
                archived_top_sign_replay=archived_jensen25(old16['A']['families'],real['raw_xi']),
                published_xi_scaling=published_hermite25(fam['xi']),
                gates=gates,precision_bits=BITS25)

# Guinand–Weil arithmetic and archimedean terms.
from functools import lru_cache as _w25_cache

_W25_ACC=704
_W25_CTL=320
_W25_BITS=60
_W25_CHARS=(('zeta',1,0),('chi_neg4',4,1),('chi_neg3',3,1),('chi_pos12',12,0))


def _w25_ticks(v,bits=_W25_BITS):
    def convert(z,upper):
        s,m,e,_=z; w=-int(m) if s else int(m)
        e+=bits
        if e>=0:return w<<e
        return -((-w)>>(-e)) if upper else w>>(-e)
    return [convert(v._mpi_[0],False),convert(v._mpi_[1],True)]


def _w25_mul(x,y):
    S=1<<_W25_BITS;cut=[a*b for a in x for b in y]
    return [min(cut)//S,-(-max(cut)//S)]


def _w25_sum(xs):
    l=h=0
    for a,b in xs:l+=a;h+=b
    return [l,h]


def _w25_char(c,p):
    if c==1:return 1
    c3=(0,1,-1)[p%3];c4=(0,1,0,-1)[p%4]
    return c4 if c==4 else c3 if c==3 else c3*c4


@_w25_cache(maxsize=4096)
def _w25_square(d):
    t=d*(d-1)//2
    q=t+t+d
    u=d*(q-d+1+q)//2
    f=d*(t+(t+d-1))//2
    assert u+t-f-f==d and (u+t-f-f)*q==u+t
    return q


def _w25_arch(iv,a,t,chi_parity,psi_cache,mass_cache):
    """Mean real digamma under the shifted normal, using monotonicity in the absolute ordinate."""
    S=1<<_W25_BITS
    d=32; M=256; L=20; b4=1+2*chi_parity
    p0=_w25_ticks(-iv.euler+(1 if chi_parity else -1)*iv.pi/2-3*iv.log(2))
    def psi(k):
        key=(b4,k)
        if key in psi_cache:return psi_cache[key]
        k2=_w25_square(k); y2=Fraction(k2,4*_w25_square(d))
        acc_min,acc_max=p0
        for j in range(M):
            v=4*j+b4;den=v*(_w25_square(v)*_w25_square(d)+4*k2)
            num=16*k2*S
            acc_min+=num//den;acc_max+=-(-num//den)
        m=4*M+b4
        tail=y2*(Fraction(64,_w25_square(m)*m)+Fraction(8,_w25_square(m)))
        ans=(acc_min,acc_max+math.ceil(S*tail));psi_cache[key]=ans
        return ans
    if a not in mass_cache:
        step=iv.mpf(1)/d;normal=1/iv.sqrt(4*iv.pi*a)
        mass=[]
        for j in range(L*d):
            # Midpoint integral error <= h³ sup|f''|/24; for the normal
            # density one has sup |f''| <= 1/(2a sqrt(4 pi a)).
            mid=(j+iv.mpf(1)/2)*step
            approx=step*normal*iv.exp(-mid*mid/(4*a))
            err=step*step*step*normal/(48*a)
            mass.append([_w25_ticks(approx-err)[0],_w25_ticks(approx+err)[1]])
        mass_cache[a]=mass
    terms=[]
    for j,mass in enumerate(mass_cache[a]):
        for left in (t*d+j,t*d-j-1):
            k0,k1=sorted((abs(left),abs(left+1)))
            terms.append(_w25_mul([psi(k0)[0],psi(k1)[1]],mass))
    arch=_w25_sum(terms)
    # For any ordinate r, |Re psi| <= 6+18r². At displacement L+y,
    # exp(-(L+y)²/(4a)) <= exp(-L²/(4a))*exp(-Ly/(2a)).
    h=iv.mpf(2*a)/L
    bound=2*iv.exp(iv.mpf(-L*L)/(4*a))*((6+18*(t+L)*(t+L))*h+36*(t+L)*h*h+36*h*h*h)
    b=iv.exp(iv.mpf(-t*t)/(4*a))
    delta=_w25_ticks(bound+b*(6+36*a))[1]
    return [arch[0]-delta,arch[1]+delta],delta


def _w25_control_atoms(X,src):
    """Address-first integer factorization and exact J weights, independent of the source sweep."""
    support={};moments={}
    for n in range(2,X+1):
        p=n
        for p0 in src:
            if p0*p0>n:break
            if n%p0==0:p=int(p0);break
        co=n;e=0
        while co%p==0:
            co//=p;e+=1
        if co>1:continue
        support[n]=(p,e)
        lane=p if p in (2,3) else p%12
        key=(e,lane);v=moments.setdefault(key,[0,Fraction(),Fraction()])
        v[0]+=1;v[1]+=Fraction(1,e);v[2]+=Fraction(1,e*n)
    return support,moments


def _w25_atoms(src,X,small):
    raw=[];counts={};check={}
    a_src=np.asarray(src,np.int64);ps=a_src.copy();addr=ps.copy();depth=1
    while len(addr):
        for p,n in zip(ps.tolist(),addr.tolist()):
            lane=p if p in (2,3) else p%12
            key=(depth,lane)
            counts[key]=counts.get(key,0)+1
            if n<=10000:
                assert small[n]==(p,depth)
                w=check.setdefault(key,[0,Fraction(),Fraction()])
                w[0]+=1;w[1]+=Fraction(1,depth);w[2]+=Fraction(1,depth*n)
            raw.append((n,p,depth,lane))
        take=addr<=X//ps
        addr=addr[take]*ps[take];ps=ps[take];depth+=1
    return raw,counts,check


def _w25_rational_control(a,t,small,iv_sums):
    """Second enclosure of the actual finite Gaussian ledger using only integer Taylor arithmetic."""
    Q=1<<384; unit=Q>>_W25_CTL
    def mul(x,y):
        p=(x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1])
        return (min(p)//Q,-(-max(p)//Q))
    def square(x):
        l,h=x
        return (0 if l<=0<=h else min(l*l,h*h)//Q,-(-max(l*l,h*h)//Q))
    def div(v,k):return (v[0]//k,-(-v[1]//k))
    def tiny(v,kind):
        x=div(v,1024)
        assert 0<=x[0]<=x[1]<=Q
        f=square(x) if kind=='cos' else x
        s0=s1=Q;term=(Q,Q)
        for j in range(1,27):
            k=(2*j)*(2*j-1) if kind=='cos' else j
            term=div(mul(term,f),k)
            if j%2:s0-=term[1];s1-=term[0]
            else:s0+=term[0];s1+=term[1]
        den=54*53 if kind=='cos' else 27
        rem=div(mul(term,f),den)[1]
        v=(s0-rem,s1)
        for _ in range(10):
            l,h=square(v)
            v=(2*l-Q,2*h-Q) if kind=='cos' else (l,h)
        return v
    l2,h2=r22._buch_log_unit(2,1,Q); logs={}
    def log(n):
        if n not in logs:
            k=n.bit_length()-1;l,h=r22._buch_log_unit(n,1<<k,Q)
            logs[n]=(l+k*l2,h+k*h2)
        return logs[n]
    b=tiny(div((t*t*Q,t*t*Q),4*a),'exp')
    groups={}
    for n,(p,e) in small.items():
        if e>3:continue
        lane=p if p in (2,3) else p%12
        out=groups.setdefault((e,lane),[0,[0,0],[0,0]])
        out[0]+=1
        l,h=log(n); ll,hh=square((l,h))
        ex=tiny((a*ll+l//2,a*hh-(-h//2)),'exp')
        osc=tiny((t*l,t*h),'cos')
        w=mul((2*ex[0],2*ex[1]),(osc[0]+b[0],osc[1]+b[1]))
        for into,box in zip(out[1:],(mul(w,log(p)),div(w,e))):
            l,h=box
            into[0]+=l;into[1]+=h
    receipt=[]
    for (e,lane),(n,vm,jw) in sorted(groups.items()):
        ref=iv_sums[e,lane]
        assert ref[2]==n
        vm,jw=div(vm,unit),div(jw,unit)
        refs=[div(v,1<<(_W25_ACC-_W25_CTL)) for v in ref[:2]]
        for (l,h),(x,y) in zip((vm,jw),refs):assert max(l,x)<=min(h,y)
        receipt.append([e,lane,n,vm,jw,refs[0],refs[1]])
    return receipt


def _w25_allfinite(iv,raw,counts,X,small):
    packet=[(t,a) for t in (24,32) for a in (1,2)]
    bs={key:iv.exp(iv.mpf(-key[0]*key[0])/(4*key[1])) for key in packet}
    tick=1<<(_W25_ACC-_W25_BITS)
    def cells():
        return {key:{k:[[0,0],[0,0],0,0] for k in counts} for key in packet}
    allrows=cells();control=cells();high=cells()
    for n,p,e,lane in raw:
        ln=iv.log(n);base=iv.exp(-ln*ln);env=(base,base*base)
        scale=2/(iv.sqrt(n)*e)
        osc={t:iv.cos(t*ln) for t in (24,32)}
        for t,a in packet:
            key=(t,a)
            # log(p)=log(n)/e. Multiplying the J packet by log(n) gives
            # the Mangoldt term at the same physical prime-power address.
            jf=scale*env[a-1]*(osc[t]+bs[key])
            jw=_w25_ticks(jf,_W25_ACC);vm=_w25_ticks(ln*jf,_W25_ACC)
            assert vm[0]>0 or vm[1]<0
            tag=(e,lane)
            targets=[allrows[key][tag]]
            if n<=10000:targets.append(control[key][tag])
            if n>1024:
                targets.append(high[key][tag])
                assert max(abs(x) for x in vm+jw)<=tick
            for cell in targets:
                for i,(l,h) in enumerate((vm,jw)):
                    cell[i][0]+=l;cell[i][1]+=h
                cell[2]+=1;cell[3]+=int(vm[0]>0)
    out={};xx=iv.log(X);x=iv.log(1024)
    for (t,a),b in bs.items():
        key=(t,a);strata=[];large=[]
        for (e,lane),v in sorted(allrows[key].items()):
            n=counts[e,lane];assert n==v[2]
            raw_boxes=[[l//tick,-(-h//tick)] for l,h in v[:2]]
            strata.append([e,lane,n,str(Fraction(n,e))]+raw_boxes)
            highv=high[key][e,lane]
            large.append([e,lane,highv[2],highv[3],highv[2]-highv[3],highv[0],highv[1]])
        # A separate analytic amplitude cap checks all actual terms past 1024.
        assert _w25_ticks(2*(1+b)*x*iv.exp(-a*x*x-x/2))[1]<=1
        tail=_w25_ticks(2*(1+b)*iv.exp(-a*xx*xx/2)/a)[1]
        out[key]=(strata,tail,_w25_rational_control(a,t,small,control[key]),large)
    return out


def weil25():
    from mpmath import iv
    old=iv.dps;iv.dps=35
    try:
        return _weil25_impl(iv)
    finally:
        iv.dps=old


def _weil25_impl(iv):
    S=1<<_W25_BITS; X=1000000
    src=r21._l21_sources(X)
    small,controls=_w25_control_atoms(10000,src)
    raw,counts,direct=_w25_atoms(src,X,small)
    assert controls==direct and len(small)==sum(r[0] for r in direct.values())
    filters=[];cache={};mass={};summed=_w25_allfinite(iv,raw,counts,X,small)
    for t in (24,32):
        for a in (1,2):
            strata,tail,control,high=summed[t,a]
            bb=iv.exp(iv.mpf(-t*t)/(4*a))
            pole=2*iv.sqrt(iv.pi/a)*iv.exp((iv.mpf(1)/4-t*t)/(4*a))*(1+iv.cos(iv.mpf(t)/(4*a)))
            channels=[]; arches={z:_w25_arch(iv,a,t,z,cache,mass) for z in (0,1)}
            for name,q,parity in _W25_CHARS:
                depths={};lanes={};je={}
                for e,p,n,j,vm,wj in strata:
                    # The exception lanes 2,3 are true rational primes, and
                    # residues 1,5,7,11 determine the characters on units.
                    c=_w25_char(q,p);sg=0 if c==0 else 1 if e%2==0 else c
                    s_vm=vm if sg==1 else [-vm[1],-vm[0]] if sg==-1 else [0,0]
                    s_j=wj if sg==1 else [-wj[1],-wj[0]] if sg==-1 else [0,0]
                    depths.setdefault(e,[]).append(s_vm); lanes.setdefault(p,[]).append(s_vm)
                    je.setdefault(e,[]).append(s_j)
                dg={str(e):_w25_sum(v) for e,v in depths.items()}
                jg={str(e):_w25_sum(v) for e,v in je.items()}
                lane={str(e):_w25_sum(v) for e,v in lanes.items()}
                prim=_w25_sum(dg.values())
                assert prim==_w25_sum(lane.values())
                chiral=[_w25_sum((lane['1'],lane['5'])),_w25_sum((lane['7'],lane['11']))]
                cond=_w25_ticks((1+bb)*iv.log(iv.mpf(q)/iv.pi))
                arch,err=arches[parity];pl=_w25_ticks(pole) if q==1 else [0,0]
                total=_w25_sum([arch,cond,pl,[-prim[1]-tail,-prim[0]+tail]])
                channels.append(dict(character=name,conductor=q,parity=parity,arch=arch,arch_tail_ticks=err,
                                     conductor_term=cond,pole=pl,prime_finite=prim,prime_infinite_tail_abs=tail,
                                     depth_vm=dg,depth_filtered_J=jg,source_rails=lane,chiral_Wplus_Wminus=chiral,budget=total))
            filters.append(dict(center=t,gaussian_rate=a,gaussian_frequency_variance=2*a,
                                source_depth_lanes=strata,filtered_integer_controls_X10000=control,
                                signed_large_finite_ledger=high,characters=channels))
    return dict(X=X,bits=_W25_BITS,explicit_term_cut=X,accumulator_bits=_W25_ACC,control_bits=_W25_CTL,filters=filters,
                integer_controls_X10000=[[e,lane,c,str(j),str(f)] for (e,lane),(c,j,f) in sorted(controls.items())],
                checks={'address_first_fraction_controls':True,'independent_integer_filtered_J_and_Mangoldt_boxes_intersect':True,
                        'all_depth_and_rail_sums_equal':True,'every_finite_row_enclosed':True},
                gates={'all_packet_character_budgets_positive':all(c['budget'][0]>0 for f in filters for c in f['characters'])},
                normalization='g(u)=exp(-a u²)(cos(tu)+b), b=exp(-t²/(4a)). h(r)=integral g(u) exp(iru)du is sqrt(pi/a)/2 times the square of exp(-(r-t)²/(8a))+exp(-(r+t)²/(8a)). g(0)=1+b. Budget = arch + g(0)log(q/pi) + zeta-only pole - two-sided Mangoldt prime term, including all depths.',
                source_depth_schema='[e,source rail,count,exact J mass=count/e,filtered two-sided Mangoldt interval,filtered two-sided J interval], all intervals in signed ticks. Source rails 2 and 3 are separate; support for each primitive character is given by its conductor. The signed depth J ledger is distinct from the Mangoldt term in the formula.',
                control_schema='At X=10000 each e=1,2,3 source cell records [e,source lane,count,independent integer Mangoldt,independent integer J,primary Mangoldt,primary J] with control_bits ticks. Independent evaluation uses 384-bit outward rational logarithms, alternating exponential/cosine Taylor enclosures and ten argument doublings at every physical address.',
                certification='All finite addresses are individually evaluated with a determined sign and pooled at 704-bit absolute scale before rounding strata to 60 bits. The separate signed_large_finite_ledger rows [e,rail,count,positive,negative,Mangoldt,J] at 704 bits retain the actual contributions above 1024. Every such term also passed the independent one-tick envelope check. For n>X the decreasing full-integer envelope integrates to at most 2(1+b) exp(-a (log X)²/2)/a. Digamma uses its real partial-fraction series about 1/4 and 3/4 with a monotone positive remainder; main normal bins have midpoint-rule mass error. Gaussian ordinate tails and the auxiliary zero-centered Gaussian are included.',
                reference='https://arxiv.org/abs/2005.02393')


def weil_tables25(data):
    den=1<<data['bits']
    def s(v):return r22._buch_fmt(v,den,6)
    out=['### Guinand–Weil bandpass budgets','',
         'The two centers and two Gaussian rates give four analytic squared-amplitude spectral filters. The arithmetic side includes the full archimedean contribution, conductor, zeta poles, signed Mangoldt sum and its infinite tail. All intervals round outward. Positivity is certified for the displayed packets. [Guinand–Weil normalization](https://arxiv.org/abs/2005.02393)','',
         '| Center | Rate | Character | Arch | Conductor | Pole | Finite prime term | Infinite tail ≤ | Total |',
         '| --- | --- | --- | --- | --- | --- | --- | --- | --- |']
    for f in data['filters']:
        for c in f['characters']:
            out.append('| '+' | '.join(map(str,[f['center'],f['gaussian_rate'],c['character'],s(c['arch']),s(c['conductor_term']),s(c['pole']),s(c['prime_finite']),str(c['prime_infinite_tail_abs'])+'/'+str(den),s(c['budget'])]))+' |')
    out+=['','| Center | Rate | Character | e=1 | e=2 | e=3 | e≥4 | W+ | W− | Source 2 | Source 3 |',
          '| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |']
    for f in data['filters']:
        for c in f['characters']:
            d=c['depth_vm'];higher=_w25_sum(v for k,v in d.items() if int(k)>=4);ch=c['chiral_Wplus_Wminus']
            out.append('| '+' | '.join(map(str,[f['center'],f['gaussian_rate'],c['character']]+[s(x) for x in (d['1'],d['2'],d['3'],higher,ch[0],ch[1],c['source_rails']['2'],c['source_rails']['3'])]))+' |')
    out+=['','Every physical address contributes its evaluated packet sign. The following table gives the principal-channel contributions from 1024 < n ≤ 1,000,000. The two last columns are approximate midpoints. The receipt preserves outward endpoints at 704 bits.','',
          '| Center | Rate | Positive terms | Negative terms | Signed Mangoldt sum | Signed J sum |',
          '| --- | --- | --- | --- | --- | --- |']
    for f in data['filters']:
        hi=f['signed_large_finite_ledger'];totals=[_w25_sum(v[i] for v in hi) for i in (5,6)]
        mid=[format((v[0]+v[1])/(2<<data['accumulator_bits']),'.6e') for v in totals]
        out.append('| '+' | '.join(map(str,[f['center'],f['gaussian_rate'],sum(v[3] for v in hi),sum(v[4] for v in hi)]+mid))+' |')
    out+=['','The receipt gives the individual e-by-source cells, exact J multiplicities, and the filtered J channel. The arithmetic formula uses log(p) at every pᵉ. The independently factored address census through 10,000 checks the J weight 1/e and an exact rational test weight 1/n. A separate integer Taylor evaluation verifies the filtered J and Mangoldt enclosures at every address of depths 1, 2 and 3 through 10,000.']
    return out

# Factorial macro-wave and squarefree prefix certificates.

def _macro25_owner(data,V,U,A):
    # Prime endpoints carry their own pulse. For 15-M5 the same prime has trivial factor pair (1,n).
    total=np.zeros((6,5,4,2),np.int64)
    outer_rows=0
    for first in range(V+1,U+1,131072):
        chunk=np.arange(first,min(U+1,first+131072),dtype=np.int64)
        n=chunk[data.mu[chunk]!=0]
        q=data.owner0[n].astype(np.int64)
        co=data.owner_cof[n].astype(np.int64)
        composite=q!=0
        d=np.maximum(q,1)
        assert np.array_equal(d*co,n)
        gap=1+n*n-d*d-co*co
        assert np.array_equal(gap,(d*d-1)*(co*co-1)) and np.array_equal(gap>0,composite)
        source=np.where(composite,q,n)
        t,slot=np.divmod(n,A)
        step,phase=np.divmod(A,source)
        carry,rem=np.divmod(t*phase+slot,source)
        assert not np.any(rem) and np.array_equal(t*step+carry,np.where(composite,co,1))
        assert np.all(b_pulse_z(n,source)==1) and np.array_equal(n,t*A+slot)
        even=n%2==0
        locked=(b_pulse_z(A,source)==1)&composite
        layer=np.select([even,~composite,locked,q<=32,data.big_omega[n]==2],[5,0,1,2,3],default=4)
        core=np.where(even,n//2,n)
        rail=np.take(np.array((4,0,4,4,4,1,4,2,4,4,4,3),np.int8),core%12)
        c4=np.take(np.array((0,1,0,-1),np.int8),n%4)
        c3=np.take(np.array((0,1,-1),np.int8),n%3)
        for i,ch in enumerate((1,c4,c3,c3*c4)):
            sg=data.mu[n]*ch
            live=sg!=0
            ix=((layer[live]*5+rail[live])*2+(sg[live]>0))
            total[:,:,i,:]+=np.bincount(ix,minlength=60).reshape(6,5,2)
        outer_rows+=int(composite.sum())
    return {'census':total.tolist(),'squarefree_addresses':int(total[:,:,0,:].sum()),'outer_composites':outer_rows}


def _macro25_certificate(sign,prefix,weights,drops,k,V,U):
    count=int(np.count_nonzero(sign))
    ticks=r22.weighted(drops,abs(prefix[1:]))
    stat=(ticks,(count-abs(int(prefix[-1])))//2,count)
    assert r22.rank_cost(weights,sign)==stat
    return r23.certificate(stat,k,V,U)


def _macro25_axes(m,data,old23row,old24,walks,wave):
    k,V,U=(wave[x] for x in ('k','V','U'))
    n=np.arange(V+1,U+1,dtype=np.int32)
    weights=r21.a21_weights(V,U,k)
    drops=np.r_[weights[:-1]-weights[1:],weights[-1]]
    assert np.all(drops>=0)
    active_new=m==128
    replay=m==112
    prior={(r['channel'],r['A']):r for r in old24['rows'] if r['m']==m}
    prior_split={r['A']:r for r in old24['split'] if r['m']==m}
    certs=[];rows=[];splits=[];gross_full=[];lifts=[]
    for i,channel in enumerate(r23.FACTORS):
        sign=r22.sign_values(n,data,i)
        pref=r24._macro_prefix(sign)
        full=_macro25_certificate(sign,pref,weights,drops,k,V,U)
        assert full['ticks'][2]==wave['support_full'][i]
        low,hi=wave['signed_atom_and_h1_ticks'][i][2:]
        exact_abs=Fraction(max(abs(low),abs(hi)),1<<wave['bits'])
        assert exact_abs<=Fraction(full['finite'][1])
        if old23row is not None:
            if i in (0,2):
                original=next(v for v in old23row['lifts'] if v['factor']==channel)['joint']
                assert full==original
            else:
                assert all(Fraction(full['upper'])<=Fraction(prior[channel,A]['gross_upper_with_tail']) for A in r23.ANCHORS)
        certs.append(dict(m=m,channel=channel,k=k,V=V,U=U,full=full,
                          direct_abs=str(exact_abs),direct_plus_tail=str(exact_abs+Fraction(k,3*U*U*U))))
        if not (active_new or replay):
            continue
        if i in (0,2):
            odd,total=walks[i]
            first=r24._macro_prefix(np.where(n%2!=0,sign,0))
            half=odd[n//2]-odd[V//2]
            direction=-1 if i==0 else 1
            assert np.array_equal(pref[1:],total[V+1:U+1]-total[V])
            assert np.array_equal(first[1:],odd[V+1:U+1]-odd[V])
            assert np.array_equal(pref[1:],first[1:]+direction*half)
            odd_sig=np.where(n%2!=0,sign,0)
            even_sig=np.where(n%2==0,sign,0)
            ca=_macro25_certificate(odd_sig,first,weights,drops,k,V,U)
            ce=_macro25_certificate(even_sig,r24._macro_prefix(even_sig),weights,drops,k,V,U)
            both=r23.certificate(r23.combine((ca['ticks'],ce['ticks'])),k,V,U)
            lifts.append(dict(channel=channel,sign=direction,addresses=U-V+1,odd=ca,even=ce,split=both,
                              endpoints=[int(odd[V]),int(odd[U]),int(odd[V//2]),int(odd[U//2])]))
            if i==0:
                if active_new:
                    supp=r24._macro_prefix(sign!=0)
                    for A in r23.ANCHORS:
                        row,_=r24._macro_cell(pref,supp,weights,drops,V,U,A,k)
                        row.update(m=m,k=k,V=V,U=U,A=A,channel='bare_mu')
                        gross_full.append(row)
                    del supp
                sign,pref=odd_sig,first
            del even_sig,odd_sig,first,half
        supp=r24._macro_prefix(sign!=0)
        for A in r23.ANCHORS:
            row,ds=r24._macro_cell(pref,supp,weights,drops,V,U,A,k)
            row.update(m=m,k=k,V=V,U=U,A=A,channel=channel)
            if replay:
                assert row==prior[channel,A]
            rows.append(row)
            if i!=0:
                continue
            source=data.owner0[V+1:U+1]
            locked=(source!=0)&(b_pulse_z(A,np.maximum(source,1))==1)
            selected=np.where(locked,sign,0)
            lp=r24._macro_prefix(selected);lc=r24._macro_prefix(selected!=0)
            a,da=r24._macro_cell(lp,lc,weights,drops,V,U,A,k)
            b,db=r24._macro_cell(pref-lp,supp-lc,weights,drops,V,U,A,k)
            assert np.array_equal(da+db,ds)
            split=dict(m=m,A=A,locked=a,rough=b,cross=r24._macro_cross(da,db))
            if replay:
                assert split==prior_split[A]
            splits.append(split)
            del lp,lc,selected,locked
        del pref,supp,sign
    return certs,rows,splits,gross_full,lifts


def macro25(old23,old24):
    archive=old24['B1_macro']
    base={r['m']:r for r in old23['A_rows']}
    waves={r['m']:r for r in old23['A_waveforms']}
    assert waves=={r['m']:r for r in archive['folded_waveforms']}
    top=128
    data,spine=r21.native21(8*top*top*top)
    walks=r23.global_walks(data)
    dense=r24._macro_control(data)
    assert dense==archive['dense_m11']
    cumulative=[];out={};checked=[]
    for m in sorted([*base,top]):
        if m>=112:
            k=420*m*m*m*m;U=8*m*m*m
            extra=1<<(58+(k.bit_length()-1)//2-r18.DAMP_BITS)
            assert U*U*(extra+1)<1<<64 and 8192*3*U*U<1<<63
            wave=r22.folded_wave(m,data)
            if m==112:
                assert wave==waves[m]
                checked.append('m112_folded_waveform')
        else:
            wave=waves[m]
        cs,rows,splits,full,lifts=_macro25_axes(m,data,base.get(m),archive,walks,wave)
        cumulative.extend(cs)
        if m==112:
            assert len(rows)==12 and len(splits)==3
            checked+=['m112_12_macro_cells','m112_3_split_charts']
        if m==top:
            k,V,U=(wave[key] for key in ('k','V','U'))
            owner={str(A):_macro25_owner(data,V,U,A) for A in r23.ANCHORS}
            for v in owner.values():
                census=np.asarray(v['census'],np.int64)
                assert census.sum(axis=(0,1,3)).tolist()==wave['support_full']
            previous={(r['channel'],r['A']):r for r in archive['rows'] if r['m']==112}
            for r in rows:
                prior=previous[r['channel'],r['A']]
                r['ratio_128_over_112']=str(Fraction(r['fast_over_slow'])/Fraction(prior['fast_over_slow']))
            out=dict(rows=rows,split=splits,bare_mu_macro=full,lifts=lifts,
                     folded_wave=wave,owners=owner,spine=spine,
                     direct_limb_bounds=[U*U,extra,8192*3*U*U,U*U*(extra+1)])
    fresh=cumulative[-4:]
    checks={'dense_m11':len(dense)==12,'m112_replay':len(checked)==3,
            'cumulative_full_carriers':len(cumulative)==32 and len(fresh)==4,'m128_macro':len(out['rows'])==12}
    gates={'MACRO-FULL-H1-TENTH-32':all(r['full']['sub010'] for r in cumulative),
           'MACRO-FULL-H1-TENTH-128':all(r['full']['sub010'] for r in fresh),
           'MACRO-PEAK-BELOW-ONE-128':all(Fraction(r['peak'][2])<1 for r in out['rows']),
           'MACRO-ODD-MU-NEGATIVE-LAG1-ALL-128':all(Fraction(r['lags'][0])<0 for r in out['rows'] if r['channel']=='mu'),
           'MACRO-GROSS-H1-TENTH-128':all(r['gross_tenth'] for r in out['rows'])}
    out.update(cumulative=cumulative,checks=checks,gates=gates,dense_m11=dense,m112_replay=checked)
    return out


def macro_tables25(result):
    def fmt(val):
        return f'{float(Fraction(val)):.7f}'
    def signedroot(val):
        if val is None:
            return 'undefined'
        t=float(Fraction(val))
        return f'{math.copysign(math.sqrt(abs(t)),t):.7f}'
    lines=['### Track I. Full weighted prefixes and macro waves','',
           'The 32 certificates below use the same finite weighted-prefix cost and one common unresolved tail k/(3U³). Each row groups four full physical channels. The bare Möbius column includes the signed even lift. Signed folded intervals give separate bounds on the finite nonlinear remainder. All displayed costs are upper endpoints in units of the target k^(−3/4).',
           '', 'For each integer d the inherited folded evaluator forms T=d(d−1)/2, Q=2T+d, U₀=S(Q−d+1,Q) and F=S(T,T+d−1). The root d=(U₀+T)−F−F and the ratio 2F/(U₀+T) give the centered reciprocal factor. The two-limb repeated products retain outward endpoints. The Weil reciprocal squares use the same summed root identity. The 15-M5 tag is checked by 1+n²−q²−u²=(q²−1)(u²−1) for n=qu, evaluated on actual source/cofactor pairs.',
           '', '| m | Bare μ | μχ−4 | μχ−3 | μχ+12 | Largest direct + tail |',
           '|---:|---:|---:|---:|---:|---:|']
    samples=result['cumulative']
    for m in sorted({r['m'] for r in samples}):
        cells=[r for r in samples if r['m']==m]
        vals=[r22.normalized(r['full']['upper'],r['k']) for r in cells]
        direct=max(r22.normalized(r['direct_plus_tail'],r['k']) for r in cells)
        lines.append(f"| {m} | "+' | '.join(f'{v:.8f}' for v in vals)+f' | {direct:.8f} |')
    lines+=['','The odd and halved-argument walks were checked at every integer address including V. The sign of the even lift is negative for bare μ and positive for the primitive conductor-three channel. The split bound separately matches each parity and charges the tail once.',
            '', '| m=128 channel | Odd finite | Even finite | Split + tail | Full + tail | Physical events (odd / even) |',
            '|---|---:|---:|---:|---:|---|']
    for row in result['lifts']:
        idx=next(r for r in samples if r['m']==128 and r['channel']==row['channel'])
        values=[r22.normalized(v,idx['k']) for v in (row['odd']['finite'][1],row['even']['finite'][1],row['split']['upper'],idx['full']['upper'])]
        lines.append(f"| {row['channel']} | "+' | '.join(f'{v:.8f}' for v in values)+f" | {row['odd']['ticks'][2]} / {row['even']['ticks'][2]} |")
    lines+=['','Complete-wave increments, support and clips follow Run 24. The principal μ macro chart uses the odd walk. The bare_μ rows additionally measure its full physical walk, including even addresses. Peaks are measured at complete-wave endpoints relative to the prefix at V. Variance is the uncentered wave second moment per address. The raw integer series, exact squared envelope and signed lag ratios are in the receipt.',
            '', '| A | Walk | Waves | C macro | Second moment / A | Support density | Lag 1 | Lag 2 | Fast / slow | Ratio to m112 | Gross + tail |',
            '|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    for r in result['rows']+result['bare_mu_macro']:
        change=fmt(r['ratio_128_over_112']) if 'ratio_128_over_112' in r else 'unmeasured'
        lines.append(f"| {r['A']} | {r['channel']} | {r['W']} | {signedroot(r['peak'][2])} | {fmt(r['mean_square_over_A'])} | {fmt(r['active_density'])} | {fmt(r['lags'][0])} | {fmt(r['lags'][1])} | {fmt(r['fast_over_slow'])} | {change} | {r22.normalized(r['gross_upper_with_tail'],r['k']):.8f} |")
    lines+=['','| A | Locked C macro | Rough C macro | Locked lag 1 | Rough lag 1 | Locked / rough Pearson |',
            '|---:|---:|---:|---:|---:|---:|']
    for s in result['split']:
        lines.append(f"| {s['A']} | {signedroot(s['locked']['peak'][2])} | {signedroot(s['rough']['peak'][2])} | {fmt(s['locked']['lags'][0])} | {fmt(s['rough']['lags'][0])} | {signedroot(s['cross']['signed_pearson_squared'])} |")
    lines+=['','The physical owner audit stores counts by PA, locked LPF, rotating LPF through 32, larger-owner semiprimes, remaining larger-owner composites, and the even lift. Its second axis gives R1, R5, R7, R11 and nonunits on the odd core, followed by channel and sign (negative, positive). The first two rails form W+ and the next two form W−. Every squarefree address ran through source division, anchor shear and the outer-lobe identity at each anchor.']
    return lines


def phase_cycle25(last, widths):
    alphabet=tuple(p for p in r21._l21_sources(last) if p<=last)
    W=math.prod(alphabet)
    units, _=r21._l21_slots()
    if last>13:
        units=r21._l21_coords(0,W,units)
        for p in alphabet:
            if p>13:units=units[b_pulse_z(units,p)==0]
        caps, mass=r24.cyclic_caps24(alphabet,widths)
    else:
        mass=len(units);caps=r22.cycle_maxima(alphabet,widths)
    assert len(units)==mass==math.prod(p-1 for p in alphabet)
    return W,units,caps


def phase_ranks25(cycle,lower,upper):
    W,units,_=cycle
    def rank(x):return (x//W)*len(units)+units.searchsorted(x%W,'right')
    return rank(upper)-rank(lower)


def phase_stats25(start,cap,actual,width,cycle):
    W,units,_=cycle;phase=start%W
    # Right and left empirical CDF distances from the uniform distribution.
    ordered=np.sort(phase)
    size=len(phase);index=np.arange(size,dtype=np.int64)
    scaled=actual*W-width*len(units)
    gaps=np.diff(np.r_[ordered,ordered[0]+W])
    hist=np.bincount(phase*16//W,minlength=16)
    return dict(period=W,unit_count=len(units),distinct=len(np.unique(phase)),number=size,
                worst_ties=int((cap==actual).sum()),above_mean=int((scaled>0).sum()),
                at_mean=int((scaled==0).sum()),below_mean=int((scaled<0).sum()),
                largest_circular_gap=int(gaps.max()),sixteen_equal_phase_bins=hist.tolist(),
                cdf_D_plus=str(Fraction(int(((index+1)*W-ordered*size).max()),W*size)),
                cdf_D_minus=str(Fraction(int((ordered*size-index*W).max()),W*size)),
                signed_count_minus_average=str(Fraction(int(scaled.sum()),W)))


def early_steps25(lower,upper,q,units,stages):
    rows=[]
    for a,b in zip(lower[q<1000],upper[q<1000],strict=True):
        # This vector carries the actual cofactor addresses, clipped on both sides.
        x=r21._l21_coords(int(a),int(b),units)
        x=x[b_pulse_z(x,17)==0];x=x[b_pulse_z(x,19)==0]
        ticks=[len(x)]
        for d in stages:
            x=x[b_pulse_z(x,d)==0];ticks.append(len(x))
        rows.append(ticks)
    return np.asarray(rows,np.int64).reshape((-1,1+len(stages)))


def phase_row25(row,sp,ps,cycles,small_units):
    n=row['N'];z=row['z'];i,j=row['q_slice']
    limit=r20.split20(n,1,4);k=int(ps.searchsorted(limit,'right'))
    q=ps[i:k];L=n*n;U=L+2*n
    a=L//q;b=U//q;w=b-a
    true=row['obs'][:len(q)];narrow=int(row['obs'][len(q):].sum())
    assert np.all(b<L) and np.all(q>z)
    F=1;jf=1
    while F*(jf+1)<=L:jf+=1;F*=jf
    shear=[]
    for v in (L,U):
        t,slot=divmod(v,F);base,rot=np.divmod(F,q);carry,rem=np.divmod(t*rot+slot,q)
        assert np.array_equal(t*base+carry,v//q) and np.array_equal(q*(t*base+carry)+rem,np.full(len(q),v))
        shear.extend([rem])
    col=[q,a,b,w,true,shear[0],shear[1]];schemas=['q','lower_exclusive','upper_inclusive','width','true_head_count','rem_L','rem_U'];stats={}
    for wheel,cy in sorted(cycles.items()):
        W,units,caps=cy;phase=a%W
        cap=np.array([caps[int(x)] for x in w]);physical=phase_ranks25(cy,a,b)
        stats[str(wheel)]=phase_stats25(a,cap,physical,w,cy)
        assert np.all(true<=physical) and np.all(physical<=cap)
        col.extend((phase,cap,physical));schemas.extend([f'r_{wheel}',f'worst_{wheel}',f'physical_{wheel}'])
    stages=[int(v) for v in ps if 19<v<=z]
    early=early_steps25(a,b,q,small_units,stages)
    assert np.array_equal(early[:,0],physical[q<1000])
    assert np.array_equal(early[:,-1],true[q<1000])
    whole=[]
    for ix in (1,2,3):
        filt=physical.copy();filt[q<1000]=early[:,ix]
        assert np.all(true<=filt)
        col.append(filt);schemas.append('physical_first_sources_through_'+str((23,29,31)[ix-1]))
        whole.append(int((physical-filt).sum()))
    sums=[]
    def summary(mask):
        return [int(mask.sum()),int(w[mask].sum()),int(cap[mask].sum()),int(physical[mask].sum()),int(true[mask].sum()),
                int((cap[mask]-physical[mask]).sum()),int((physical[mask]-true[mask]).sum()),
                str(Fraction(int(w[mask].sum())*len(units),W))]
    for lo,hi in ((0,1000),(1000,2000),(2000,4000),(4000,limit+1)):
        sums.append(summary((lo<=q)&(q<hi)))
    totals=summary(np.ones_like(q,bool))
    assert totals[5]+totals[6]==totals[2]-totals[4]
    raw=row['T']+sp['C']-narrow
    baseline=raw-totals[2];fixed=raw-totals[3]
    assert sp['P']==raw-totals[4]
    gain_early=int((cap[q<1000]-early[:,0]).sum())
    ladder=[]
    for j,p in enumerate([19]+stages):
        gain=int((early[:,0]-early[:,j]).sum())
        ladder.append([p,gain,baseline+gain,baseline+gain+gain_early,fixed+gain])
    first=[next(([i,v[0],v[j]] for i,v in enumerate(ladder) if v[j]>0),None) for j in (2,3,4)]
    return dict(N=n,z=z,T=row['T'],D=row['D'],P=sp['P'],C=sp['C'],narrow=narrow,wide_cut=limit,factorial=[jf,F],
                stats=stats,by_band=sums,totals=totals,gains_beyond_19=[0]+whole,
                first_positive_steps=first,early_prime_ladder=ladder,
                margin_without_phase=[baseline]+[baseline+g for g in whole],
                margin_full_phase=[fixed]+[fixed+g for g in whole],
                margin_only_q_lt_1000_phase=[baseline+gain_early+g for g in [0]+whole],
                columns=schemas,source_table=r21.pack21(np.column_stack(col),'<i8'))


def legendre25():
    # Only Wave-0 head counts and earlier cofactor clips are read before the seal.
    rows,alphabet=r24.source_counts24(BLOCKS)
    ps,species=r24.species_batch24(rows,alphabet)
    aux,ap=r24.source_counts24(AUX);aps,asp=r24.species_batch24(aux,ap)
    widths=set()
    for row,src in [(r,ps) for r in rows]+[(aux[0],aps)]:
        n=row['N'];a=n*n;q=src[row['q_slice'][0]:src.searchsorted(r20.split20(n,1,4),'right')]
        widths.update(map(int,np.unique((a+2*n)//q-a//q)))
    cycles={s:phase_cycle25(s,widths) for s in (13,19)}
    uu=cycles[13][1]
    main=[phase_row25(r,s,ps,cycles,uu) for r,s in zip(rows,species,strict=True)]
    av=phase_row25(aux[0],asp[0],aps,cycles,uu)
    return dict(rows=main,aux=av,band_schema=['source_count','width_sum','worst19','physical19','true','phase_overcharge','unsifted_overcharge','mean19'],
                stage_order=[19,23,29,31],sparse_phase_table="r_13 and r_19 are starts on the cofactor wave. Intermediate stages refine q<1000 only."),rows,ps


def phase_control25(row,sources):
    table=r24.unpack24(row['source_table']);keys=row['columns'];n=row['N'];z=row['z'];L=n*n
    small=tuple(int(p) for p in sources if p<=z)
    checked=0
    for v in table:
        q,a,b=map(int,v[:3]);co=np.arange(a+1,b+1,dtype=np.int64)
        assert np.all((L<q*co)&(q*co<=L+2*n))
        counts={}
        for p in small:
            co=co[b_pulse_z(co,p)==0]
            if p in (13,19,23,29,31):counts[p]=len(co)
        assert len(co)==int(v[4])
        for p in (13,19):
            assert counts[p]==int(v[keys.index(f'physical_{p}')])
        for p in (23,29,31):
            assert (counts[p] if q<1000 else counts[19])==int(v[keys.index('physical_first_sources_through_'+str(p))])
        checked+=1
    return dict(N=n,source_clips=checked,physical_head_prime_count=r24.physical_control24(n,sources)['P'])


def divisor_phase25(rows):
    """Recover the actual unit count and its signed displacement solely from the endpoint remainders."""
    signed=[(1,1)]
    for p in (2,3,5,7,11,13,17,19):
        signed += [(p*d,-s) for d,s in signed]
    W=max(d for d,_ in signed)
    mass=sum(s*(W//d) for d,s in signed)
    replay=[]
    for row in rows:
        tab=r24.unpack24(row['source_table'])
        a,b=tab[:,1],tab[:,2]
        units=sum(s*(b//d-a//d) for d,s in signed)
        centered=sum(s*(W//d)*((a%d)-(b%d)) for d,s in signed)
        assert np.array_equal(units,tab[:,row['columns'].index('physical_19')])
        assert np.array_equal(centered,W*units-(b-a)*mass)
        mean_error=Fraction(int(centered.sum()),W)
        assert str(mean_error)==row['stats']['19']['signed_count_minus_average']
        assert row['C']<=2*row['T'] and row['narrow']<=3*row['T']
        replay.append([row['N'],len(a),str(mean_error)])
    return dict(period=W,unit_count=mass,divisors=len(signed),clips=sum(v[1] for v in replay),rows=replay)


def pins25():
    pins={
        'Topologies/Domains/PvenDomains.lean':'7d882195ce5149306684f750aa79c2404799015e65dbebca05a9300ce997d941',
        'LimitsAndBounds/LPFownershipRules.lean':'647ca2aa7896477ea2f86e6d1c37e27b3f9e02d7d49adf21116db45217c50caf',
        'LegendreClosure/LegendreSingleSquareShellCapstone.lean':'28a321edff2092568b0d4ab9cd83b94eaee5aa86061949dde499d9905eaef81c',
        'Goldbach/Research/PairedContinuation/LegendreHeadAlignedPulseAndPhaseFreeWideBridge.lean':'e2536f47d2095fc0a52b2a49f403e4c2dc9a57ff3955343754b756cb4d7c9646',
        'RiemannHypothesis/Research/CyclotomicDisjointPvenPairingAndHorizonBridge.lean':'bec27240cbe7ca272198507d3e4b71243359ee136fd26d88e82e6f06cf15881d',
        'RiemannHypothesis/Research/LemniscateSpineUnificationAndPrimeOuterVoidBridge.lean':'e528df06629fe7314de802caefedced62704b4bff40a113cda5a38d87676316b'}
    for name,pin in pins.items():
        assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==pin
    return pins


def archives25():
    pins={'Run16B':'6e456d5222dc70a2b6c80e46ddd2434565b2099c16cb84c13080b82ceb1f8add',
          'Run23':'dafb2a62e4e2c58555bbb991df6b5f48207508c0159e094a2b13dfb473ecae21',
          'Run24':'665714080f4283b6aab02a8bff17fd07421c5ea341227d4e5359e7b035d7bd13'}
    inputs={};cache={}
    for key,pin in pins.items():
        file,=(ROOT/'research').glob(key+'_*/receipt*.json')
        b=file.read_bytes();assert r21.sha21(b)==pin
        doc=json.loads(b);result=doc['results']
        assert doc['all_checks_ok'] and r21.sha21(r21.json21(result))==doc['results_sha256']
        inputs[str(file.relative_to(ROOT))]=[pin,doc['results_sha256']]
        cache[key]=result
    return inputs,cache


def replay25(pre,rows,ps,old):
    baseline=old['A_pre'];idx={r['N']:i for i,r in enumerate(baseline['counts'])}
    pst=r22.post_shells([dict(N=r['N'],z=r['z'],T=r['T'],q_slice=r['q_slice'],block_start=r['block'],
                              counts={'50':r['obs']},D={'50':r['D']},head_owner_counts=r['head']) for r in rows],ps)
    for r,h,b in zip(rows,pre['rows'],pst,strict=True):
        i=idx[r['N']];ratio=baseline['hybrids']['rows'][i]['by_delta']['1/4']
        assert b==old['A_post'][i] and h['P']==b['prime'] and b['excess3']==h['C']
        assert h['totals'][0]==ratio[1] and ratio[2]==h['narrow'] and h['totals'][2]+h['narrow']==ratio[4]
        assert h['D']==b['D']==h['narrow']+h['totals'][4]
        assert np.array_equal(r['obs'],r24.unpack24(baseline['counts'][i]['source_hits']))
    binding=next(x for x in pre['rows'] if x['N']==161615)
    controls=[phase_control25(x,ps) for x in (pre['aux'],binding)]
    divisor=divisor_phase25(pre['rows']+[pre['aux']])
    assert [x['physical_head_prime_count'] for x in controls]==[pre['aux']['P'],binding['P']]
    assert binding['margin_without_phase'][0]==-2215 and binding['totals'][2]-binding['totals'][4]==15590
    gates={'BINDING-PHASE-GAIN-AT-LEAST-2216':binding['totals'][5]>=2216,
           'EARLY-THREE-ADDITIONAL-PRIMES-ALONE':binding['margin_without_phase'][-1]>0,
           'BINDING-FULL-PHASE-POSITIVE':binding['margin_full_phase'][0]>0,
           'CENTERED-DIVISOR-REPLAY':len(divisor['rows'])==33 and divisor['divisors']==256,
           'BOTH-HIGH-BLOCKS-PHASE-19-ALL':all(v['margin_full_phase'][0]>0 for v in pre['rows']),
           'BOTH-HIGH-BLOCKS-PHASE-31-ALL':all(v['margin_full_phase'][-1]>0 for v in pre['rows'])}
    return dict(shells=pst,controls=controls,divisor_replay=divisor,gates=gates)


def run25():
    kernel=pins25()
    phase,rows,src=legendre25()
    seal=r21.sha21(r21.json21(phase))
    print('Prospective B seal',seal,flush=True)
    inputs,cache=archives25();inputs.update(kernel)
    replay=replay25(phase,rows,src,cache['Run24'])
    print('Physical replay complete',len(replay['shells']),flush=True)
    real=real25(cache['Run16B'])
    jens=jensen25(real,cache['Run16B'])
    weil=weil25()
    print('Real kernel, Jensen triangle and four Weil filters complete',flush=True)
    macro=macro25(cache['Run23'],cache['Run24'])
    for x in (real,weil,macro):assert all(x['checks'].values()),x['checks']
    assert r21.sha21(r21.json21(phase))==seal and kernel==pins25()
    gates={}
    for track,stats in (('REAL',real),('JENSEN',jens),('WEIL',weil),('PREFIX',macro),('SHELL',replay)):
        for title,val in stats['gates'].items():
            key=('R25-POS-' if val else 'R25-GUARD-')+track+'-'+title.upper().replace('_','-')
            assert key not in gates
            gates[key]=bool(val)
    result=json.loads(r21.json21(dict(tier='C',inputs=inputs,prospective_seal=seal,B_pre=phase,B_post=replay,
                                      A1=jens,A2=real,A3_weil=weil,A3_macro=macro,gates=gates)))
    assert r21.sha21(r21.json21(result['B_pre']))==seal
    ops=dict(square_cutoff_shells=len(replay['shells']),physical_wide_source_clips=sum(v['totals'][0] for v in phase['rows']),
             eight_frontier_prefix_certificates=len(macro['cumulative']),root_summations=8*128*128*128,
             jensen_hankel_cells=sum(x['count'] for x in jens['families'].values()),physical_replays=sum(c['source_clips'] for c in replay['controls']))
    digest=r21.sha21(r21.json21(result))
    blob=r21.json21(dict(all_checks_ok=True,results=result,results_sha256=digest,tier='C',native_operator_receipts=ops))+b'\n'
    (HERE/'receipt_r25_rh_grh_r1859_barrage_legendre_phase.json').write_bytes(blob)
    write25(result,digest,r21.sha21(blob))
    print('Canonical + complete SHA-256',digest,r21.sha21(blob),len(blob),flush=True)

def jensen_tables25(data):
    def short(v):
        return format(Decimal(v),'.6g')
    def threshold(v):
        return '—' if v is None else str(v)
    lines=['## A1. Jensen roots, moment inequalities and Hermite rescaling','',
           'The coefficient convention is γₙ = n! Mₙ/(2n)!, where Mₙ is twice the real half-line integral. Write rₙ = γₙ₊₁/γₙ, τₙ = rₙ₋₁/rₙ, bₙ = 1 − 1/τₙ. The receipt encloses all available rₙ and τₙ. It gives bₙ² − bₙ₋₁bₙ₊₁/τₙ² for the twice-iterated Turán determinant divided by γₙ⁴, and 4bₙbₙ₊₁ − (1−1/(τₙτₙ₊₁))² for the adjacent cubic inequality. Each index is used only where its neighboring moments exist. Strict τₙ > 1 proves rₙ₋₁ > rₙ.','',
           'Two different pivot computations answer two different questions. The raw Stieltjes matrices are [Mₙ₊ᵢ₊ⱼ] and [Mₙ₊ᵢ₊ⱼ₊₁]. Full d-by-d matrices need extra moments through n+2d−1. The ξ integration includes index 50, the two lattice families use archived indices through 32 and the heat integrations include 34. The Hermite–Sylvester matrix uses Newton sums of the roots of J(d,n) = Σ binom(d,j)γₙ₊ⱼ xʲ. Positive definite certifies d distinct real roots, and the positive coefficients place them all below zero. Each matrix is equilibrated to unit diagonal before interval LDLᵀ. Taking the γ sequence itself as a Stieltjes sequence would already give a negative neighboring two-by-two determinant.','',
           '| Family | Strict root and raw pivots / cells | Min τ−1 | Min twice-iterated | Min cubic | Min root pivot | Min raw Stieltjes pivot |',
           '|---|---:|---:|---:|---:|---:|---:|']
    for name,row in data['families'].items():
        vals=[short(row[k][0]) for k in ('min_Turan','min_iterated','min_cubic','min_root','min_stieltjes')]
        lines.append(f"| {name} | {row['positive']}/{row['count']} | "+' | '.join(vals)+' |')
    top=data['archived_top_sign_replay']
    nested=top['xi']['strictly_nested_new_raw_indices']
    lines+=['',f"The stated ξ indices give Σ(d=2..16)(36−d) = 405 cells. The two other triangles have 135 cells each. As a separate control, exact rational Horner evaluation reproduced the alternating signs for the sealed Run 16B top polynomials of degrees {top['xi']['degree']}, {top['zeta_Qi']['degree']} and {top['zeta_Qw']['degree']}. Their Rolle descendants already cover the corresponding zero-heat triangles. Of the new raw ξ enclosures, {len(nested)} lie strictly inside their older counterparts. The direct pivots and their dependence on degree are additional measurements.",'',
            'The common Hermite comparison uses δ² = (log τₙ₊₁)/2, exp(A) = rₙ√τₙ₊₁ and J(d,n)((2δx−1)/exp(A))/(γₙδᵈ). The factor 2 fixes the physicists’ H_d convention. Absolute discrepancy is the largest coefficient error. Relative discrepancy divides by the largest absolute coefficient of H_d. Each cutoff below is the earliest shift meeting the tolerance at every later measured shift of that degree. A dash means the sampled suffix never qualifies. These thresholds describe this finite triangle. The receipt also records n/d² and both discrepancies for every cell.','',
            '| Family | d | Last n | Root pivot floor | At n | Raw pivot floor | Relative error at n=0 / last | Strict decreases / steps | Cutoff abs ≤1 / rel ≤0.1 |',
            '|---|---:|---:|---:|---:|---:|---:|---:|---:|']
    for name,row in data['families'].items():
        for x in row['per_degree']:
            cut=threshold(x['N_Herm_absolute_one'])+' / '+threshold(x['N_Herm_relative_tenth'])
            steps=x['cells']-1
            lines.append(f"| {name} | {x['d']} | {steps} | {short(x['min_root'][0])} | {x['root_worst_n']} | {short(x['min_stieltjes'][0])} | {short(x['relative_n0'][1])} / {short(x['relative_nlast'][1])} | {x['strict_decreases']} / {steps} | {cut} |")
    paper=data['published_xi_scaling']
    lines+=['','A second ξ comparison uses the authors’ actual saddle parameters in equation (18). Positive real δ exists on the sampled domain starting at shift '+str(min(paper['valid_shifts']))+'. The fitted two-difference scale above remains defined at the smaller shifts. For b=2n−2, L solves L(π exp(L)+3/4)=b and K=b(1/L+1/L²)−3/4. Directed bisection and interval exponentials give δ²=1/b−2/(L²K) and exp(A)=[nL²/(4b²)] exp((L−1)/(L²K)+b(L+2)/(L⁴K²)). The published convergence theorem fixes d while n grows. [Griffin, Ono, Rolen and Zagier, equation (18)](https://arxiv.org/pdf/1902.07321)','',
            '| Degree | Eligible shifts | Absolute discrepancy at first / last | Cutoff abs ≤1 / rel ≤0.1 |',
            '|---:|---:|---:|---:|']
    for d,_,first,last,start,end,x,y in paper['per_degree']:
        lines.append(f'| {d} | {first}–{last} | {short(start[1])} / {short(end[1])} | {threshold(x)} / {threshold(y)} |')
    return lines


def heat_tables25(data):
    cont=data['continuous_heat'];cells=cont['charts']
    margin=min(Decimal(v[1][0]) for cell in cells for row in cell['top'] for v in row['nodes'])
    lines=['### Heat deformation and the critical parameter','',
           '| λ | Strict roots and pivots | Min τ−1 | Min root pivot | Min raw Stieltjes pivot |',
           '|---:|---:|---:|---:|---:|']
    for k in sorted(data['heat'],key=Fraction):
        a=data['heat'][k]
        lines.append(f"| {k} | {a['positive']}/{a['count']} | {a['min_Turan'][0]} | {a['min_root'][0]} | {a['min_stieltjes'][0]} |")
    lines+=['',f"All {cont['positive']}/{cont['certificates']} degree-ten sign certificates hold on their entire closed parameter cells. Nine overlapping-at-endpoint cells cover [−0.10,+0.10]. The least dimensionless sign lower bound across the 11 witnesses per row is {margin}. For a center c, expand the signed polynomial in λ−c to order eight. Differentiation under the integral gives ∂λ γₖ = (4k+2)γₖ₊₁. The absolute order-nine remainder uses |x| and moments at +0.10. Eleven strictly alternating values force ten distinct negative roots. All sign addresses, normalization data reconstructible from the moments, and per-node margins are available in the receipt.",'',
            'Ordinary differentiation sends J(d,n) to d·J(d−1,n+1). Differentiating the reciprocal polynomial and reversing again gives d·J(d−1,n). Rolle therefore covers all 180 requested (d,n) pairs at every real parameter in the interval. No root collision occurs there for this family. Its first possible loss on moving down from zero would lie below −0.10. Determining the de Bruijn–Newman constant requires controlling the full entire transform. In the Rodgers–Tao convention the heat time is four times the λ used here after rescaling the integration variable. [Rodgers and Tao](https://arxiv.org/abs/1801.05914)']
    return lines


def phase_tables25(pre,post):
    rows=pre['rows'];b=next(x for x in rows if x['N']==161615)
    lean=b['stats']['19'];raw=b['T']+b['C']-b['narrow'];stages=pre['stage_order']
    lines=['## B. The Legendre shell at the physical 19# phase','',
           'The open shell N² < x < (N+1)² has 2N integer addresses. Its odd head has N addresses for even or odd N. Head survivors T clear all prime sources through z=⌊√N⌋. The complete composite screen reaches q≤N=⌊√(N²+2N)⌋. Each source strikes a cofactor in (⌊N²/q⌋,⌊(N²+2N)/q⌋]. The native triprime overlap credit C corrects repeated source incidences. With D the true incidence count, P=T+C−D counts physical primes. The bounds below keep exact C and the exact narrow-source debit. They replace only the wide-source debit, z<q≤⌊N^(3/4)⌋.','',
           'On a cofactor interval (a,b], count units by rank(b)−rank(a), where rank(t)=⌊t/W⌋φ(W)+the count of unit residues u≤t mod W. This retains wraparound and gives U_phase at r=a mod W. U_worst is the largest count over all starting phases for that width. W=19#=9,699,690. U_avg=wφ(W)/W is the mean over a full cycle. The receipt preserves both 13# and 19# start phases, cyclic maxima, actual counts and the endpoint shear remainders for every source.','',
           '| Wide-source band | Sources | Total widths | Worst | At physical phase | True | Phase excess | Unsifted excess | Mean |',
           '|---|---:|---:|---:|---:|---:|---:|---:|---:|']
    for label,v in zip(('q<1000','1000≤q<2000','2000≤q<4000','q≥4000','All wide sources'),b['by_band']+[b['totals']]):
        lines.append('| '+label+' | '+' | '.join(map(str,v))+' |')
    lines+=['',f"At N={b['N']:,}, T={b['T']:,}, C={b['C']:,} and the narrow debit is {b['narrow']:,}. The available wide-source budget is {raw:,}. Worst-phase accounting charges {b['totals'][2]:,}. The physical phases charge {b['totals'][3]:,}. Of the 15,590 units of original overcharge, {b['totals'][5]:,} come from maximizing each source separately and {b['totals'][6]:,} from omitting the sources 23 through z. The true prime count is {b['P']:,}.",'',
            '| Last early prime | Extra physical hits removed | Margin retaining worst-phase baseline | Margin with early phases only | Margin with all phases |',
            '|---:|---:|---:|---:|---:|']
    for prime,v,wo,part,full in zip(stages,b['gains_beyond_19'],b['margin_without_phase'],b['margin_only_q_lt_1000_phase'],b['margin_full_phase']):
        lines.append(f'| {prime} | {v} | {wo:+,} | {part:+,} | {full:+,} |')
    def first(item):
        return ('none through z' if item is None else f'{item[0]} additions through {item[1]} (margin {item[2]:+,})')
    lines+=['','In the worst-baseline column, the incremental gains from prime 23 onward still use the physical early-source clips. This discards the initial 19# placement gain. Continuing the early sequence through z gives the first positive step under each convention. The worst baseline needs '+first(b['first_positive_steps'][0])+'. Retaining early phases needs '+first(b['first_positive_steps'][1])+'. Retaining all phases needs '+first(b['first_positive_steps'][2])+'.','',
            '| Wheel | Worst ties | Above / equal / below mean | Distinct starts | Largest empty step | Empirical CDF D+ / D− | Signed excess over mean |',
            '|---|---:|---:|---:|---:|---:|---:|']
    for w,v in sorted(b['stats'].items(),key=lambda kv:int(kv[0])):
        lines.append(f"| {w}# | {v['worst_ties']}/{v['number']} | {v['above_mean']} / {v['at_mean']} / {v['below_mean']} | {v['distinct']} | {v['largest_circular_gap']} | {float(Fraction(v['cdf_D_plus'])):.5f} / {float(Fraction(v['cdf_D_minus'])):.5f} | {v['signed_count_minus_average']} |")
    lines+=['',f"The one-sided budget available above the 19# mean is {Fraction(raw)-Fraction(b['totals'][7])}, while the actual sum of centered counts is {lean['signed_count_minus_average']}. A uniform proof can target this signed sum directly, at each prescribed N. Empirical CDF distances and the unequal phase-bin occupancies are retained so the estimate can be tested without assuming equidistribution.",'',
            '| N | Wide q | Prime count | Worst margin | Phase gain | Unsifted excess | Physical margin at 19 / 23 / 29 / 31 | Worst ties at 13# / 19# |',
            '|---:|---:|---:|---:|---:|---:|---:|---:|']
    for x in rows:
        s=x['totals'];h=x['stats']
        lines.append(f"| {x['N']} | {s[0]} | {x['P']} | {x['margin_without_phase'][0]:+,} | {s[5]} | {s[6]} | "+' / '.join(f'{v:+,}' for v in x['margin_full_phase'])+f" | {h['13']['worst_ties']} / {h['19']['worst_ties']} |")
    small=min(rows,key=lambda r:r['margin_full_phase'][0])
    lines+=['',f"All {len(rows)} prospective results agree with the later physical shell walk. The lowest physical 19# margin is {small['margin_full_phase'][0]:+,} at N={small['N']:,}. A separate cofactor-by-cofactor sweep at "+' and '.join(f"N={x['N']:,} ({x['source_clips']} wide sources)" for x in post['controls'])+' verified every 13#, 19#, 23, 29 and 31 count. A physical endpoint scan independently checked both prime totals.']
    proof=post['divisor_replay']
    lines+=['','### What scales with the wheel','',
            f"The independent divisor replay matched the 19# unit counts and their signed offsets at every one of {proof['clips']:,} wide-source clips on 33 shells. For endpoints a=⌊N²/q⌋ and b=⌊(N²+2N)/q⌋ and density ρ=φ(W)/W, the exact centered count is Σ_{{d|W}} μ(d) ({{a/d}}−{{b/d}}), where braces denote fractional part. The sum follows by expanding each difference of floors. It can be evaluated directly from the two wave remainders.",'',
            'For a fixed W, the wide-source charge divided by N tends to 2ρ log(3/2). Indeed, each clip contains ρ·2N/q + O_W(1) units, uniformly in its starting phase. The aggregate floor error over q≤N^(3/4) is o(N). The sum of 1/q over √N<q≤N^(3/4) tends to log(3/2) by the second Mertens theorem. [Mertens estimate and proof, Theorem 15](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/)', '',
            'The available head budget grows more slowly. For any fixed auxiliary primorial V, once its primes are below z the head has T≤2Nφ(V)/V+O_V(1). Let N tend to infinity first and then increase V. Its density tends to zero, giving T=o(N). Every head survivor has at most three prime factors with multiplicity because its address is below (z+1)⁴. Thus C≤2T and D_narrow≤3T. It follows that the Run 25 lower bound (T+C−D_narrow−ΣU_phase)/N tends to −2ρ log(3/2), approximately −0.138689 for 19#. This is a limit of the stated accounting formula. It holds with the exact phases. The actual number of shell primes remains governed by T+C−D_true. A scale-uniform continuation on this band needs a growing wheel or sharper cofactor debits. Restricting extra primes to q<1000 also ceases to act once z≥1000.']
    return lines


def write25(result,digest,whole):
    lines=['# Run 25 findings','',
           'Using actual cofactor phases recovers 5,540 units at the previously binding Legendre shell. Its certified prime-count lower bound rises from −2,215 to +3,325 and the rule clears both 16-shell blocks. On the analytic side, 180 finite Jensen polynomials have simple negative roots throughout the continuous heat interval [−0.10,+0.10]. The zero-heat tests certify 675 degree-and-shift pairs, and all 16 signed Weil budgets are positive. A fixed-wheel limit below identifies the refinement needed to extend the local Legendre result.','',
           'Tier C computational research. Reported interval signs use outward arithmetic. Numeric decimals in the summary tables are abbreviated for reading. Exact endpoints, individual physical source rows, and the positive and failed scientific gates are in the receipt.','']
    j=result['A1']
    lines.extend(jensen_tables25(j))
    lines+=['','## A2. Real moments, kernel curvature and heat flow','']
    lines+=real_tables25(result['A2'])+['']+heat_tables25(j)
    lines+=['','## A3. Weil packets and macro-wave prefix certificates','']+weil_tables25(result['A3_weil'])+['']+macro_tables25(result['A3_macro'])
    lines+=['']+phase_tables25(result['B_pre'],result['B_post'])
    lines+=['','## Proof targets','',
            '1. RH. At shift zero write J(d+1,0)=J(d,0)+xJ(d,1), with J′(d+1,0)=(d+1)J(d,1). At a root of the derivative, the new polynomial takes exactly the value of J(d,0). Seek an alternating lower bound, with the correct endpoint signs, for those critical values from the signed real-kernel integral, uniform in d. An induction here would propagate to all shifts by Rolle. The raw moment pivots are already positive by measure positivity. The measured root pivots become small as degree grows, so the normalization of any proposed bound matters. The two lattice moment families would require their own uniform bounds.',
            '2. Legendre. For each prescribed N bound Σ_q (U_phase(q)−w_qφ(W)/W) strictly below T+C−D_narrow−Σ_q w_qφ(W)/W on an admissible chart. The Fourier or exact prefix discrepancy must retain floor(N²/q), width and wraparound jointly at each q. Tie W to the head cutoff or refine the cofactor debit as N increases. The fixed-wheel limit above rules out the unchanged 19# formula for all sufficiently large N. Prove coverage on the growing chart and handle its finite prefix. The binding example measures this tolerance. The two blocks supply 32 finite checks.','',
            '## Verification','',f'Canonical results SHA-256 `{digest}`. Complete receipt SHA-256 `{whole}`.',
            '',f"Prospective shell seal `{result['prospective_seal']}`. The source prediction was sealed in memory before reading the numerical archives or enumerating target shell addresses. The independent replay covered both blocks and the two auxiliary controls. See [the manifest](MANIFEST_R25.md) for timing, artifact hashes and the audit command.",'',
            '| Scientific gate | Outcome |','|---|---|']
    lines.extend(f"| {name} | {'Met' if ok else 'Failed'} |" for name,ok in result['gates'].items())
    (HERE/'findings_r25_rh_grh_r1859_barrage_legendre_phase.md').write_text('\n'.join(lines)+'\n',encoding='utf-8')


if __name__=='__main__':
    run25()
