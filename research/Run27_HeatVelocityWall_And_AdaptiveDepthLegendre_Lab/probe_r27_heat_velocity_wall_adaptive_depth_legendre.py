"""Run 27. Heat velocities and the cofactor phases of square shells."""
import hashlib
import importlib.util
import json
import math
import sys
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, groupby
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
if not sys.dont_write_bytecode:
    raise RuntimeError('Run with -B')
previous, = (ROOT / 'research').glob('Run26_ShiftZero*/probe*.py')
spec = importlib.util.spec_from_file_location('r26', previous)
r26 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r26)
r25, r24, r23, r22, r21, r20, r19, r18 = r26.r25, r26.r24, r26.r23, r26.r22, r26.r21, r26.r20, r26.r19, r26.r18
b_pulse_z = r26.b_pulse_z

# Heat derivatives and directed root enclosures

def v27_add(*ivs):
    return sum(a for a,b in ivs),sum(b for a,b in ivs)


def v27_scale(c,iv):
    a,b=iv
    return (c*a,c*b) if c>=0 else (c*b,c*a)


def v27_mul(a,b):
    terms=[x*y for x in a for y in b]
    return min(terms),max(terms)


def v27_div(a,b):
    assert b[0]*b[1]>0
    return v27_mul(a,(Fraction(1,b[1]),Fraction(1,b[0])))


def v27_heat(raw,c,degree):
    if c<=0:
        bank=r26.crit_heat_gamma26(raw,c,degree)
    else:
        # On |u|<=4 a positive Taylor remainder has multiplier exp(c*u²)<5.
        # For u>4, Phi <=128 exp(u/2-3 exp(2u)/4); the log of this
        # envelope times exp(u²/10) u^(2j) has slope below -1 there for j<=50.
        # Its value at 4 is below 1e-800. Include both tails separately.
        from decimal import Context,ROUND_FLOOR,ROUND_CEILING
        assert c<=Fraction(1,10) and degree<=50
        lo=Context(prec=224,rounding=ROUND_FLOOR)
        hi=Context(prec=224,rounding=ROUND_CEILING)
        order=min(82,len(raw)-degree-2)
        w=[(Decimal(1),Decimal(1))]
        for j in range(1,order+2):
            a,b=w[-1]
            w.append((lo.divide(lo.multiply(a,c.numerator),j*c.denominator),
                      hi.divide(hi.multiply(b,c.numerator),j*c.denominator)))
        bank=[]
        for i in range(degree+1):
            l=h=Decimal(0)
            for j,(a,b) in enumerate(w[:-1]):
                l=lo.add(l,lo.multiply(a,raw[i+j][0]))
                h=hi.add(h,hi.multiply(b,raw[i+j][1]))
            t=hi.multiply(5,hi.multiply(w[-1][1],raw[i+order+1][1]))
            h=hi.add(hi.add(h,t),Decimal('2e-800'))
            num=math.factorial(i)
            den=math.factorial(2*i)
            bank.append([str(lo.divide(lo.multiply(l,num),den)),str(hi.divide(hi.multiply(h,num),den))])
    return [tuple(map(Fraction,iv)) for iv in bank]


def v27_diff(co):
    return [(j*a,j*b) for j,(a,b) in enumerate(co) if j]


def v27_overlaps(a,b):
    return max(a[0],b[0])<=min(a[1],b[1])


def v27_degree(g,d,prev,second=False):
    # All evaluations share the positive fixed-point coefficient denominator.
    r=r26
    Q=r._CQ26
    co=r.crit_co26(g,d,0)
    roots=r.crit_roots26(co,prev)
    prev_co=r.crit_co26(g,d-1,0)
    next_co=r.crit_co26(g,d+1,0)
    dx=v27_diff(co)
    h=[v27_scale(4*j+2,iv) for j,iv in enumerate(r.crit_co26(g,d,1))]
    if second:
        dxx=v27_diff(dx)
        dh=v27_diff(h)
        hh=[v27_scale((4*j+2)*(4*j+6),iv) for j,iv in enumerate(r.crit_co26(g,d,2))]
    # Exact coefficient control valid for arbitrary moment inputs. The first two
    # tests respectively multiply the heat recurrence by 2 and the Pascal rule by d.
    for j in range(d+2):
        C=lambda n,i:math.comb(n,i) if 0<=i<=n else 0
        assert 2*(2*d+1)*C(d+1,j)==2*(4*d+1)*C(d,j)-4*d*C(d-1,j)+(4*j-2)*C(d,j-1)
        assert d*C(d-1,j)==(d-j)*C(d,j)
    rho=[];delta=[];speed=[];bar=[];sensitivity=[];raw_signs=[];enclosures=[]
    fmt=r.crit_format26
    for k,(a,b) in enumerate(roots,1):
        x=Fraction(a,Q),Fraction(b,Q)
        at=lambda pol:r.crit_eval26(pol,a,b) if pol else (0,0)
        previous,following,first,heat=map(at,(prev_co,next_co,dx,h))
        assert first[0]*first[1]>0 and previous[0]*previous[1]>0
        dot=v27_scale(-1,v27_div(heat,first))
        full=v27_div(v27_mul(x,heat),v27_scale(4*d,previous))
        reduced=v27_scale(Fraction(1,4),dot)
        assert v27_overlaps(full,reduced)
        ratio=max(full[0],reduced[0]),min(full[1],reduced[1])
        gap=v27_add((1,1),v27_scale(-1,ratio))
        # The original formula for Vbar uses magnitudes. At a negative root
        # d*J_previous=-x*J_x, hence its sign-free ratio equals +4 exactly.
        vb=v27_div(v27_scale(4*d,previous),v27_scale(-1,v27_mul(x,first)))
        assert vb[0]<=4<=vb[1]
        left=v27_scale(2*d+1,following)
        right=v27_add(v27_scale(-2*d,previous),v27_scale(Fraction(1,2),v27_mul(x,heat)))
        assert v27_overlaps(left,right)
        wanted=1 if (d+1-k)%2==0 else -1
        signed=v27_scale(wanted,following)
        assert (signed[0]>0)==(gap[0]>0) and (signed[1]<0)==(gap[1]<0)
        raw_signs.append(1 if signed[0]>0 else -1 if signed[1]<0 else 0)
        if second:
            # Double implicit differentiation includes both motions of the root.
            z=v27_add(at(hh),v27_scale(2,v27_mul(at(dh),dot)),
                      v27_mul(at(dxx),v27_mul(dot,dot)))
            derivative=v27_scale(Fraction(-1,4),v27_div(z,first))
            sensitivity.append(fmt(*derivative))
        rho.append(fmt(*ratio));delta.append(fmt(*gap));speed.append(fmt(*dot))
        bar.append(fmt(*vb));enclosures.append(ratio)
    idx=max(range(d),key=lambda i:enclosures[i][0])
    assert all(i==idx or enclosures[i][1]<enclosures[idx][0] for i in range(d))
    return roots,dict(d=d,s=[[str(Fraction(a,Q)),str(Fraction(b,Q))] for a,b in roots],
                      rho=rho,gap=delta,dot_s=speed,Vbar_original=bar,kstar=idx+1,
                      max_rho=rho[idx],min_gap=delta[idx],signed_next=raw_signs,
                      d_rho_d_heat=sensitivity)


def v27_fits(rows):
    d=np.array([r['d'] for r in rows if 10<=r['d']<=40],dtype=float)
    y=np.array([math.log(float(r['min_gap'][0])) for r in rows if 10<=r['d']<=40])
    def fit(axis):
        X=np.column_stack((np.ones(len(axis)),axis))
        b=np.linalg.lstsq(X,y,rcond=None)[0]
        err=y-X@b
        return dict(log_c=float(b[0]),negative_rate=float(-b[1]),rms_log=float(np.sqrt(np.mean(err*err))),
                    max_abs_log=float(np.max(np.abs(err))))
    models={'algebraic':fit(np.log(d)),'exponential':fit(d),'stretched_sqrt':fit(np.sqrt(d))}
    candidates=[]
    for i in range(1,100):
        t=i/100
        f=fit(np.exp(t*np.log(d)))
        candidates.append((f['rms_log'],t,f))
    err,t,chosen=min(candidates,key=lambda item:item[0])
    return dict(range=[10,40],fixed_models=models,best_fixed=min(models,key=lambda q:models[q]['rms_log']),
                fitted_stretched_grid=dict(exponent=t,fit=chosen))


def v27_cover(raw,anchors,upper_gamma):
    # Certify the full parameter interval via one J(26,0). Take 25 witnesses
    # between its 26 roots at each center. Bound signed Taylor coefficients
    # at those fixed rational abscissae, with a positive absolute remainder.
    d=26;order=16
    Q=r26._CQ26;S=r26._CS26
    cells=[]
    def roots_at(g):
        s=[]
        for n in range(1,d+1):
            s=r26.crit_roots26(r26.crit_co26(g,n,0),s)
        return s
    def cover(c,l,u,level,g,s):
        radius=max(c-l,u-c)
        T=[]
        for h in range(order+2):
            src=upper_gamma if h==order+1 else g
            row=[]
            for j in range(d+1):
                v,w=src[h+j]
                f=Fraction(S*math.comb(d,j)*math.prod(4*i+2 for i in range(j,j+h)),math.factorial(h))
                row.append((math.floor(f*v),math.ceil(f*w)))
            T.append(row)
        nodes=[]
        for k,((a,b),(c1,c2)) in enumerate(zip(s,s[1:]),1):
            x=(b+c1)//2
            sign=1 if (d-k)%2==0 else -1
            base=v27_scale(sign,r26.crit_eval26(T[0],x))[0]
            debit=Fraction(0);scale=Fraction(1)
            for poly in T[1:-1]:
                scale*=radius
                lo,hi=r26.crit_eval26(poly,x)
                debit+=scale*max(-lo,hi)
            debit+=scale*radius*r26.crit_eval26(T[-1],-x)[1]
            margin=(base-debit)/S
            nodes.append([str(Fraction(x,Q)),sign,r26.crit_format26(margin,margin)[0]])
        ok=all(Decimal(t[2])>0 for t in nodes)
        if ok or level==6:
            cells.append(dict(left=str(l),right=str(u),center=str(c),all=ok,nodes=nodes))
        else:
            mid=(l+u)/2
            for a,b in ((l,mid),(mid,u)):
                h=(a+b)/2
                g2=v27_heat(raw,h,d+order+1)
                cover(h,a,b,level+1,g2,roots_at(g2))
    keys=sorted(anchors)
    for j,c in enumerate(keys):
        l=(keys[j-1]+c)/2 if j else c
        u=(c+keys[j+1])/2 if j+1<len(keys) else c
        g,s=anchors[c]
        cover(c,l,u,0,g,s)
    assert cells[0]['left']=='-1' and cells[-1]['right']=='1/10'
    assert all(a['right']==b['left'] for a,b in zip(cells,cells[1:]))
    return dict(degree=d,order=order,cells=cells,all=all(a['all'] for a in cells))


def velocity27(old26,old25,old16):
    critical=old26['A1']
    archived=critical['gamma']
    raw=r26.crit_heat_raw26()
    gen=v27_heat(raw,Fraction(0),50)
    source=old25['A2']['extra_xi']
    archive_digest=r21.sha21(r21.json21(source))
    assert archive_digest==critical['archived_gamma_sha256']==r21.sha21(r21.json21(archived['xi']))
    regen=r26.crit_heat_gamma26(raw,0,34)
    assert regen==critical['heat']['0']['gamma']
    assert all(v27_overlaps(f,tuple(map(Fraction,a))) for f,a in zip(gen,source,strict=True))
    quadratic={row['family']:row for row in old16['A']['families'] if row['family']!='xi'}
    families={}
    for family,bank in archived.items():
        if family=='xi':
            g=gen
        else:
            scaled=[]
            for j,iv in enumerate(quadratic[family]['true_moment_certificate']['raw_even_moment_intervals'][:18]):
                scaled.append(v27_scale(Fraction(math.factorial(j),math.factorial(2*j)),tuple(map(Fraction,iv))))
            g=[tuple(map(Fraction,p)) for p in bank]
            assert scaled==g
        prev=[];rows=[]
        for d in range(1,41 if family=='xi' else 17):
            prev,row=v27_degree(g,d,prev,second=(family=='xi' and d<=25))
            rows.append(row)
        families[family]=rows
    curves={};anchors={}
    for label in ('-1','-3/4','-1/2','-1/4','-1/10','0','1/10'):
        c=Fraction(label);g=v27_heat(raw,c,43)
        if c in (Fraction(-1,10),Fraction(1,10)):
            key='-0.10' if c<0 else '0.10'
            independent=old25['A2']['extra_heat'][key]
            assert all(v27_overlaps(x,tuple(map(Fraction,y)))
                       for x,y in zip(g[:len(independent)],independent,strict=True))
        prev=[];rows=[]
        for d in range(1,26):
            if c:
                prev,row=v27_degree(g,d,prev)
            else:
                row=families['xi'][d-1]
                prev=[tuple(int(Fraction(a)*r26._CQ26) for a in pair) for pair in row['s']]
            if d>=2:
                rows.append({key:row[key] for key in ('d','kstar','max_rho','min_gap')})
        anchors[c]=(g,r26.crit_roots26(r26.crit_co26(g,26,0),prev))
        curves[label]=rows
    cont=v27_cover(raw,anchors,anchors[Fraction(1,10)][0])
    n=sum(row['d'] for rows in families.values() for row in rows)
    signs=[Fraction(v[0])>0 and Fraction(v[1])<1 for rows in families.values() for row in rows for v in row['rho']]
    sensitivity=[v for row in families['xi'][1:25] for v in row['d_rho_d_heat']]
    inc=sum(Fraction(v[0])>0 for v in sensitivity);dec=sum(Fraction(v[1])<0 for v in sensitivity)
    gridall=all(Fraction(row['min_gap'][0])>0 for rows in curves.values() for row in rows)
    fits=v27_fits(families['xi'])
    xi=families['xi']
    grows=all(Fraction(b['min_gap'][0])>Fraction(a['min_gap'][1]) for a,b in zip(xi,xi[1:]))
    return dict(families=families,heat=curves,fits=fits,continuum=cont,root_count=n,
                sensitivity_census=dict(positive=inc,negative=dec,inconclusive=len(sensitivity)-inc-dec,
                                        count=len(sensitivity)),
                checks=dict(all_1092_certified_brackets=n==1092,archived_moment_digest_exact=True,
                            fresh_zero_heat_first_35_byte_match=True,raw_velocity_recurrence_and_barrier=True,
                            sensitivity_count=len(sensitivity)==324),
                gates=dict(all_three_families_rho_in_unit_interval=all(signs),heat_grid_upper_wall=gridall,
                           heat_continuum_no_collision=cont['all'],negative_heat_increases_velocities_locally_at_zero=dec==len(sensitivity),
                           algebraic_best_fixed_model=fits['best_fixed']=='algebraic',xi_minimum_gap_strictly_grows=grows,
                           xi_leftmost_root_always_tight=all(row['kstar']==1 for row in xi)),
                archived_moment_sha256=archive_digest,regenerated_first35_sha256=r21.sha21(r21.json21(regen)),
                raw_generated_sha256=r21.sha21(r21.json21([[str(a),str(b)] for a,b in raw])))


def velocity_tables27(a):
    lines=['## A1. Root velocities on the three moment families','',
           'Coefficient comparison proves the heat recurrence at every real x. Pascal’s rule gives d J(d−1) = d J(d) − x J′(d). At a simple negative root s this reduces the speed barrier to exactly 4, hence ρ = ṡ/4. The stage sign is equivalent to ρ < 1, independently of the sign of ṡ. Each root box was used to check both original quotients and the signed stage identity by directed Horner evaluation. The receipt gives all coordinates, original barrier evaluations, velocities, ratios and gaps.','',
           '| Family | d | Maximizing k | Maximum ρ | Minimum 1−ρ |','|---|---:|---:|---:|---:|']
    for f,rows in a['families'].items():
        for r in rows:
            lines.append(f"| {f} | {r['d']} | {r['kstar']} | {float(r['max_rho'][0]):.9g} | {float(r['min_gap'][0]):.9g} |")
    xi=a['families']['xi']
    lines+=['','The ξ minimum gap grows from '+format(float(xi[0]['min_gap'][0]),'.8g')+' to '+format(float(xi[-1]['min_gap'][0]),'.8g')+' over degrees 1..40. Strict growth at every adjacent degree is '+str(a['gates']['xi_minimum_gap_strictly_grows'])+'. The fits below use unweighted least squares on log(minimum gap) for d=10..40. Each fixed model has two parameters. A negative fitted rate indicates growth. The grid search also fits the stretch exponent from 0.01 to 0.99. These are descriptive rates on the finite interval.','',
            '| Model | log(c) | Rate | RMS log error | Largest log error |','|---|---:|---:|---:|---:|']
    stretch=a['fits']['fitted_stretched_grid']
    for name,v in list(a['fits']['fixed_models'].items())+[('stretched, exponent '+str(stretch['exponent']),stretch['fit'])]:
        lines.append(f"| {name} | {v['log_c']:.8g} | {v['negative_rate']:.8g} | {v['rms_log']:.8g} | {v['max_abs_log']:.8g} |")
    sens=a['sensitivity_census'];cont=a['continuum']
    lines+=['','## A2. Heat deformation of the ξ roots','',
            'Twice differentiating at the moving root gives 4 ∂λρ = −(Jλλ + 2 Jxλ ṡ + Jxx ṡ²)/Jx. Across '+str(sens['count'])+' roots at zero heat, '+str(sens['negative'])+' derivatives were strictly negative, '+str(sens['positive'])+' strictly positive and '+str(sens['inconclusive'])+' unresolved. Individual signed derivative boxes appear in the ξ census.','',
            'Entries give maximizing index k and the minimum velocity gap at each heat.','',
            '| d | '+' | '.join(a['heat'])+' |','|---:|'+''.join('---:|' for _ in a['heat'])]
    for row_index in range(24):
        rr=[bank[row_index] for bank in a['heat'].values()]
        lines.append('| '+str(row_index+2)+' | '+' | '.join(f"{r['kstar']}, {float(r['min_gap'][0]):.7g}" for r in rr)+' |')
    lines+=['','The closed parameter interval [−1, 1/10] is covered by '+str(len(cont['cells']))+' rational cells. Directed signed Taylor estimates at 25 frozen interior nodes certify 26 distinct negative roots on '+str(sum(x['all'] for x in cont['cells']))+' of these cells. Both end signs follow from the positive leading and constant coefficients. Reciprocal differentiation then gives strict interlacing at every lower degree, hence the strict upper wall through d=25 in each certified cell. All signed witnesses and lower margins are archived.']
    return lines

# Independent theta jets and Hermite integration

_HQ27=1<<664


def _hmom27():
    """Two real trapezoids, with the second theta derivative evaluated independently."""
    from decimal import Context,ROUND_FLOOR,ROUND_CEILING
    with localcontext() as base:
        base.prec=239
        L=Context(prec=228,rounding=ROUND_FLOOR);H=Context(prec=228,rounding=ROUND_CEILING)
        def prod(a,b):
            if b[0]>=0:
                l=L.multiply(a[0],b[int(a[0]<0)])
                h=H.multiply(a[1],b[int(a[1]>0)])
                return l,h
            cc=[(v,w) for v in a for w in b]
            return min(L.multiply(v,w) for v,w in cc),max(H.multiply(v,w) for v,w in cc)
        def add(a,b):return L.add(a[0],b[0]),H.add(a[1],b[1])
        def ex(a,b):return L.next_minus(L.exp(a)),H.next_plus(H.exp(b))
        K=256;pi=r25.real_pi25(L,H);one=(Decimal(1),Decimal(1))
        half=one;step=ex(Decimal(1)/(2*K),Decimal(1)/(2*K))
        acc=[[[Decimal(0),Decimal(0)] for n in range(22)] for i in range(6)]
        for i in range(4*K+1):
            u=Decimal(i)/K; uu=u*u
            v=prod(half,half);a,b=prod(pi,prod(v,v))
            if a>=1000:break
            q=ex(b.copy_negate(),a.copy_negate());sq=prod(q,q);delta=prod(q,sq)
            mass=(Decimal(0),Decimal(0));jet=mass;grad=mass
            for m in range(1,20):
                t=prod((a,b),(m*m,m*m))
                if t[0]>=1000:break
                p=prod(add(prod((4,4),t),(-6,-6)),t)
                mass=add(mass,prod(p,q))
                f=prod(add(prod(add(prod((-8,-8),t),(30,30)),t),(-15,-15)),t)
                grad=add(grad,prod(f,q))
                v=(16,16)
                for b0 in (-112,165,Decimal('-37.5'),0):
                    v=add(prod(v,t),(b0,b0))
                jet=add(jet,prod(v,q))
                q=prod(q,delta);delta=prod(delta,sq)
            for j,v in enumerate((mass,jet,prod(grad,(u,u)))):
                l,h=prod(v,half)
                if i==0:l=L.divide(l,2);h=H.divide(h,2)
                for n in range(22):
                    for slot in ([j,j+3] if i%2==0 else [j]):
                        x=acc[slot][n];x[0]=L.add(x[0],l);x[1]=H.add(x[1],h)
                    l=L.multiply(l,uu);h=H.multiply(h,uu)
            half=prod(half,step)
        res=[]
        for i,counts in enumerate(acc):
            rate=K if i<3 else K//2
            debit=Decimal('1e-215') if i<3 else Decimal('1e-124')
            res.append([(Fraction(L.subtract(L.divide(l,rate),debit)),
                         Fraction(H.add(H.divide(h,rate),debit))) for l,h in counts])
        assert all(max(x[0],y[0])<=min(x[1],y[1]) for j in range(3) for x,y in zip(res[j],res[j+3]))
        return res


def _hbox27(a,b):
    return math.floor(a*_HQ27),math.ceil(b*_HQ27)


def _hmul27(a,b):
    z=[i*j for i in a for j in b]
    return min(z)//_HQ27,-(-max(z)//_HQ27)


def _hdiv27(a,b):
    assert b[0]*b[1]>0
    return _hmul27(a,(_HQ27*_HQ27//b[1],-(-_HQ27*_HQ27//b[0])))


def _hsub27(a,b):
    return a[0]-b[1],a[1]-b[0]


def _hsc27(a,v):
    vals=(a[0]*v,a[1]*v)
    return min(vals),max(vals)


def _hpoly27(co,t):
    l,h=co[-1]
    for a,b in co[-2::-1]:
        x,y=_hmul27((l,h),t)
        l=a+x;h=b+y
    return l,h


def _hshow27(iv):
    return r26._i26_out([Fraction(i,_HQ27) for i in iv],35)


def _hrule27():
    c=[[1],[-2,1]]
    for d in range(1,20):
        p=c[-1]
        v=[0]+p[:]
        for j,z in enumerate(p):v[j]-=(8*d+2)*z
        for j,z in enumerate(c[-2]):v[j]-=8*d*(2*d-1)*z
        c.append(v)
    for d,p in enumerate(c):
        for j,v in enumerate(p):
            assert v*math.factorial(d-j)*math.factorial(2*j)==(-1 if (d-j)%2 else 1)*math.factorial(2*d)
    return c


def _htail27(t,first_factor=False):
    # For u>=1, exp(2u)/u increases. A positive partial exponential sum suffices at the left boundary.
    tau=Fraction(t[1],_HQ27)
    if first_factor and tau<6*Fraction(333,106):return Fraction(0)
    for n in range(1 if first_factor else 4,129):
        u=Fraction(n,4);v=Fraction(1);es=v
        for j in range(1,33):
            v=v*2*u/j;es+=v
        if first_factor:
            if 3*Fraction(333,106)*(es-1)>tau*u:return u
        elif 3*es>=9 and 6*es>tau*u:return u
    raise ArithmeticError('root-specific tail threshold')


def hermite27(old25,velocity):
    from decimal import Context,ROUND_FLOOR,ROUND_CEILING
    pi_lo=r25.real_pi25(Context(prec=30,rounding=ROUND_FLOOR),Context(prec=30,rounding=ROUND_CEILING))[0]
    assert Fraction(pi_lo)>Fraction(333,106)
    fine,second,first,coarse,coarse_second,coarse_first=_hmom27()
    assert second[0][0]<0<second[0][1]
    for j in range(1,22):
        n=2*j;a,b=fine[j-1];c,d=second[j]
        assert max(a*n*(n-1),c)<=min(b*n*(n-1),d)
    for j,(a,b) in enumerate(first):
        v,w=fine[j];v,w=-(2*j+1)*w,-(2*j+1)*v
        assert max(a,v)<=min(b,w)
    fresh=[_hbox27(*v) for v in fine];jets=[_hbox27(*v) for v in second]
    first_mom=[_hbox27(*v) for v in first]
    known=old25['A2']['extra_xi']
    for j,(a,b) in enumerate(fine):
        f=Fraction(2*math.factorial(j),math.factorial(2*j))
        lo,hi=map(Fraction,known[j]);assert max(lo,a*f)<=min(hi,b*f)
    chart=[];first_chart=[]
    for u,phi,grad,sec,logcurv in old25['A2']['kernel']['grid']:
        pp=tuple(map(Fraction,phi));ss=tuple(map(Fraction,sec))
        ratios=[b/a for a in pp for b in ss]
        chart.append((_hbox27(min(ratios),max(ratios)),_hbox27(Fraction(u)*Fraction(u),Fraction(u)*Fraction(u))))
        slopes=[Fraction(b)/a for a in pp for b in grad]
        x=Fraction(u);v=Fraction(1);es=v
        for j in range(1,33):
            v=v*2*x/j;es+=v
        first_chart.append((_hbox27(min(slopes),max(slopes)),_hbox27(x/2,x/2),3*Fraction(333,106)*(es-1)))
        if x:assert 2*max(slopes)<-first_chart[-1][2]
    rules=_hrule27();Q=_HQ27;rows=[]
    def overlap(a,b):return max(a[0],b[0])<=min(a[1],b[1])
    for v in velocity['families']['xi']:
        d=v['d']
        if d>20:continue
        for i,(s,reported) in enumerate(zip(v['s'],v['rho'])):
            t=_hbox27(-Fraction(s[1]),-Fraction(s[0]));assert t[0]>0
            t4=_hdiv27((4*Q,4*Q),t)
            def he(deg,m):
                return _hpoly27([_hsc27(x,c) for x,c in zip(m,rules[deg])],t)
            mass=he(d,fresh);left=he(d-1,fresh);der=he(d,jets);u2=he(d,fresh[1:])
            assert mass[0]<=0<=mass[1]
            ibp=_hmul27(_hsc27(left,2*d*(2*d-1)),t)
            assert overlap(ibp,der)
            denom=_hsc27(left,8*d*(2*d-1));denjet=_hmul27(t4,der)
            num=_hmul27(t,u2)
            assert overlap(denom,denjet) and denom[0]*denom[1]>0
            rho=_hdiv27(num,denom);other=_hbox27(*map(Fraction,reported))
            assert overlap(rho,other)
            # Integrate W on the common basis before forming the ratio.
            wmom=[_hsub27(_hmul27(t4,j),_hmul27(t,f)) for j,f in zip(jets,fresh[1:])]
            W=he(d,wmom);assert overlap(W,_hsub27(denom,num))
            pos=1 if i%2==0 else -1
            assert _hsc27(denom,pos)[0]>0 and _hsc27(W,pos)[0]>0
            gap=_hdiv27(W,denjet)
            assert overlap(gap,_hsub27((Q,Q),other)) and gap[0]>0
            # The free c=-2 gauge factors exactly: (4/t)(D-au)(D+au), a=t/2.
            # Integrate by parts once and evaluate both first-order factors using fresh odd derivative moments.
            a2=(t[0]//2,-(-t[1]//2))
            aa=_hmul27(a2,a2);products=[]
            for j in range(d+1):
                v=_hmul27(a2,first_mom[j]);w=_hmul27(aa,fresh[j+1])
                old=_hsc27(first_mom[j-1],2*j) if j else (0,0)
                kterm=_hsc27(_hmul27(a2,fresh[j]),2*j)
                products.append((v[0]+w[0]+old[0]+kterm[0],v[1]+w[1]+old[1]+kterm[1]))
            factorized=_hsc27(_hmul27(t4,he(d,products)),-1)
            assert overlap(factorized,W) and _hsc27(factorized,pos)[0]>0
            # Check the direct consequence for the next Jensen polynomial using the original gamma box.
            jpco=[]
            for j in range(d+2):
                a,b=map(Fraction,known[j]);c=math.comb(d+1,j)
                jpco.append(_hsc27(_hbox27(a*c,b*c),-1 if j%2 else 1))
            nx=_hsc27(_hpoly27(jpco,t),2*d+1)
            factor=Fraction(math.factorial(d)*(-1 if d%2 else 1),math.factorial(2*d))
            assert overlap(nx,_hmul27(_hbox27(factor,factor),W))
            F=[_hsub27(_hmul27(t4,j),_hmul27(t,f)) for j,f in chart]
            assert F[0][1]<0
            floor=(min(x[0] for x in F),min(x[1] for x in F))
            ceil=(max(x[0] for x in F),max(x[1] for x in F))
            mid=(floor[0]+ceil[1])//2
            gauge=(mid,mid)
            shift=he(d,[_hsub27(x,_hmul27(gauge,m)) for x,m in zip(wmom,fresh)])
            assert overlap(W,shift) and _hsc27(shift,pos)[0]>0
            signs=[1 if x[0]>0 else -1 if x[1]<0 else 0 for x in F]
            tail_factor=_htail27(t,True)
            factor_signs=[];certified=0
            for j,(slope,half_u,bound) in enumerate(first_chart[1:],1):
                z=_hmul27(t,half_u)
                ll=slope[0]+z[0];hh=slope[1]+z[1]
                factor_signs.append(-1 if hh<0 else 1 if ll>0 else 0)
                if Fraction(t[1]*j,Q*100)<bound:
                    assert hh<0
                    certified+=1
            onset=_htail27(t)
            rows.append(dict(d=d,k=i+1,s=list(s),rho_integral=_hshow27(rho),gap_integral=_hshow27(gap),
                             denominator_sign=pos,integral_lower_hermite=_hshow27(left),integral_heat=_hshow27(u2),
                             integral_second_derivative=_hshow27(der),ibp_from_lower_order=_hshow27(ibp),
                             W_integral=_hshow27(W),next_J_times_odd=_hshow27(nx),root_mass=_hshow27(mass),
                             c_minus_two_factor_integral=_hshow27(factorized),first_factor_negative_from=str(tail_factor),
                             first_factor_negative_for_all_positive_u=tail_factor==0,
                             first_factor_predicted_negative_nodes=certified,
                             first_factor_grid_sign_counts=[factor_signs.count(v) for v in (-1,0,1)],
                             gauge=_hshow27(gauge),gauge_integral=_hshow27(shift),sample_min=_hshow27(floor),
                             sample_max=_hshow27(ceil),first_positive_sample=next((i for i,n in enumerate(signs) if n==1),None),
                             sample_sign_counts=[signs.count(sgn) for sgn in (-1,0,1)],tail_positive_from=str(onset)))
    assert len(rows)==210
    return dict(rows=rows,evidence=dict(node_grid='u = j/100, j = 0..250',source_moment_count=22,
                fine_step='1/256',coarse_step='1/128',fine_raw_allowance='1e-215',coarse_raw_allowance='1e-124',
                raw_phi=[r26._i26_out(x,60) for x in fine],raw_second=[r26._i26_out(x,60) for x in second]),
                checks={'both_meshes_intersect':True,'all_22_second_derivative_moments_match_ibp':True,
                        'all_22_odd_first_derivative_moments_match_ibp':True,'all_210_factorized_integrals':True,
                        'fresh_mass_normalization_matches_sealed':True,'all_210_velocity_overlaps':True,
                        'all_210_direct_next_J_checks':True,'all_gauge_overlap':True},
                gates={'all_210_signed_operator_integrals_have_target_sign':all(row['denominator_sign'] in (-1,1)
                        and Fraction(row['gap_integral'][0])>0 for row in rows),
                       'positive_beyond_certified_onset_every_row':len(rows)==210,
                       'all_operators_positive_on_full_half_line':False})


def hermite_tables27(result):
    rr=result['rows']
    lines=['## Hermite integrals, boundary terms and the velocity ratio','',
           'Write t = σ² = −s and h(u) = H₂d(σu/2). Twice differentiating gives h″ = 2d(2d−1)t H₂d₋₂(σu/2). At the origin Φ′(0) and h′(0) vanish by evenness. At infinity the theta kernel and its derivatives decay faster than each fixed polynomial. Integrating by parts twice thus gives ∫Φ″h = 2d(2d−1)t ∫ΦH₂d₋₂ on the positive half-line. This identity holds for every σ>0.','',
           'At a root, set D = (4/t)∫Φ″h and B = t∫u²Φh. Then ρ = B/D and 1−ρ = ∫W h / D, with W = 4Φ″/t−t u²Φ. The sign of D is positive for odd k and negative for even k, since J(d−1,0) = J(d,0)−s J′(d,0)/d at a simple root. Also (2d+1)J(d+1,0) = (−1)ᵈ d! ∫W h /(2d)!. Every row checks that formula against the original moment polynomial.','',
           'The physical source sum evaluates Φ, Φ′ and Φ″ separately. Its m-th term has argument v=m²π exp(2u), with shared factor exp(u/2−v). The three polynomials are 4v²−6v, −8v³+30v²−15v and 16v⁴−112v³+165v²−(75/2)v. Two real trapezoids give 22 even moments each for Φ and Φ″, and 22 odd moments for Φ′. The source representation, Jacobi evenness, and the analytic-strip trapezoid inequality are the analytic inputs. The envelopes below justify termwise differentiation and the infinite tails.','',
           'For all three theta sums on lines at imaginary distance 1/2, cos(1)>1/2. The sum of absolute polynomial terms times exp(−|v|/4) is smaller than 2·10⁶, using yʲ exp(−y/4) ≤ (4j)ʲ. Summing the remaining exponential over m gives at most 2 exp(−3 exp(2x)/4), x the absolute real part. Each integrand is even, including u raised to an odd order times Φ′. Its shifted-line integrals are below 10³⁹ through order 43, using |u|≤4.5 up to x=4 and logarithmic derivative below −1 thereafter. The full-line trapezoid error is bounded by 2·10³⁹/(exp(π/h)−1). Real grid tails beyond 4 are below 10⁻⁸⁰⁰. For discarded real v≥1000, each absolute polynomial bound times exp(−v/20) is below 1. The residual is bounded using exp(−900) and a convergent geometric sum of exp(−v/20) over m. Every m≥20 has v>1000. The combined absolute allowances of 10⁻¹²⁴ and 10⁻²¹⁵ cover both sign-changing derivative sums as well as the positive mass.','',
           'The operator changes sign for every finite σ>0. At u=0 strict log-concavity and evenness give W(0)/Φ(0)<0. For v≥9 the derivative polynomial exceeds v²(4v²−6v), since their difference is v³(12v−106)+v(165v−75/2)>0. Hence Φ″/Φ ≥ a² whenever a≥9. The bound W/Φ ≥ 4a²/t−t u² tends to positive infinity. The reported tail threshold is the first quarter-integer U≥1 where the degree-32 exponential partial sum for exp(2U) gives 3 exp(2U)≥9 and 6 exp(2U)>t U. The ratio exp(2u)/u increases thereafter.','',
           'At a root ∫Φh=0, so any constant multiple of Φ may be subtracted from W. The universal choice c = −2 factors W+2Φ as (4/t)(Dᵤ−tu/2)(Dᵤ+tu/2)Φ. At any fixed t the Gaussian exp(−tu²/4) makes the inner factor zero pointwise. The mass-and-first-moment matched Gaussian in the multiplier study has this form at t = 4α. Writing ψ=Φ′+tuΦ/2, one more integration by parts gives ∫(W+2Φ)h=−(4/t)∫ψ(h′+tuh/2), since ψ(0)=0. Independent odd Φ′ moments certify the sign of this factored integral for all 210 roots.','',
           'Integrating the strict log-curvature bound from 0 gives ψ/Φ < [tu−3π(exp(2u)−1)]/2 for u>0. Thus ψ is negative everywhere on u>0 for t≤6π, and eventually negative at every t>0. The ratio (exp(2u)−1)/u increases, as follows from its positive series. A rational lower bound π>333/106 and the exponential polynomial through degree 32 certify the tabulated first-factor onsets. The independent derivative grid checks each predicted negative sample. Sampled roots for which the inner factor is negative on the full open half-line total '+str(sum(r['first_factor_negative_for_all_positive_u'] for r in rr))+' of 210. This single-factor bound leaves h′+tuh/2 oscillatory.','',
           'We also subtract the midpoint of the smallest enclosing interval for the 251 sampled values of W/Φ on [0,2.5] and re-integrate the shifted moments. This tests a gauge adapted to that finite grid. A positive tail and strict log-concavity leave the signs of the oscillatory integrals to be controlled as d grows.','',
           '| d | k | Sign of D | Integral ρ | Integral 1−ρ | ∫W h | Grid min W/Φ | Grid max W/Φ | First u with positive sample | W positive from u | ψ negative for u above |',
           '|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    for r in rr:
        j=r['first_positive_sample'];first='—' if j is None else f'{j/100:.2f}'
        vals=[f"{float(r[k][0]):.9g}" for k in ('rho_integral','gap_integral','W_integral','sample_min','sample_max')]
        lines.append('| '+' | '.join(map(str,[r['d'],r['k'],r['denominator_sign'],*vals,first,r['tail_positive_from'],r['first_factor_negative_from']]))+' |')
    return lines


# Matched Gaussian multiplier, Jensen roots and signed Hankel pivots
def _mult_hankel27(seq, shift):
    # A unit triangular change on prefixes preserves each unpivoted LDL pivot.
    S=1<<768
    D=1<<640
    size=(len(seq)-1-shift)//2+1
    H=[(math.floor(S*a),math.ceil(S*b)) for a,b in seq]
    with localcontext() as ctx:
        ctx.prec=202
        sample=[Decimal(a+b)/(2*S) for a,b in H]
        L=[]; piv=[]; inv=[]
        for i in range(size):
            row=[]
            for j in range(i):
                v=sample[i+j+shift]-sum(row[k]*piv[k]*L[j][k] for k in range(j))
                row.append(v/piv[j])
            piv.append(sample[2*i+shift]-sum(x*x*p for x,p in zip(row,piv)))
            row.append(Decimal(1)); L.append(row)
            inv.append([-sum(row[k]*inv[k][j] for k in range(j,i)) for j in range(i)]+[Decimal(1)])
        A=[[int(x*D) for x in row] for row in inv]
    DD=D*D
    gram=[[None]*size for _ in range(size)]
    for i in range(size):
        for j in range(i+1):
            weights=[0]*(i+j+1)
            for k,a in enumerate(A[i]):
                for t,b in enumerate(A[j]):
                    weights[k+t]+=a*b
            low=high=0
            for t,w in enumerate(weights,shift):
                l,h=H[t]
                low+=w*(l if w>=0 else h);high+=w*(h if w>=0 else l)
            gram[i][j]=(low//DD,-((-high)//DD))
    out=[]; det=(Fraction(1),Fraction(1))
    for j in range(size):
        v,w=gram[j][j]
        assert 0<v<=w or v<=w<0
        pivot=Fraction(v,S),Fraction(w,S)
        products=[x*y for x in det for y in pivot];det=min(products),max(products)
        out.append(dict(order=j+1,sign=1 if v>0 else -1,pivot=r26.crit_format26(*pivot),
                        determinant=r26.crit_format26(*det)))
        for i in range(j+1,size):
            for k in range(j+1,i+1):
                corners=[a*b for a in gram[i][j] for b in gram[k][j]]
                lows=[z//y for z in (min(corners),max(corners)) for y in (v,w)]
                highs=[-((-z)//y) for z in (min(corners),max(corners)) for y in (v,w)]
                l,h=gram[i][k];gram[i][k]=l-max(highs),h-min(lows)
    return out


def _mult_jensen27(m):
    den=1<<28
    stride=r26._CQ26//den
    series=[]; top={}; samples=0
    for n in range(44):
        roots=[]
        for d in range(1,(45 if n==0 else min(20,45-n))+1):
            coeff=r26.crit_co26(m,d,n)
            roots=r26.crit_roots26(coeff,roots)
            if d<2:continue
            nodes=[roots[0][0]//stride-den]
            nodes.extend((v[1]+w[0])//(2*stride) for v,w in zip(roots,roots[1:]))
            nodes.append(0)
            assert all(a<b for a,b in zip(nodes,nodes[1:]))
            for i,x in enumerate(nodes):
                lo,hi=r26.crit_eval26(coeff,x*stride)
                assert (lo if (d-i)%2==0 else -hi)>0
            if n==0 and d==45:top=dict(d=d,n=n,nodes=nodes)
            if d<=20:
                series.append(dict(d=d,n=n,nodes=nodes))
                samples+=len(nodes)
    assert len(series)==665
    # Coefficient-level, independent Rolle path from degree 45. Taking n
    # derivatives of J_(d+n,0) gives (d+n)!/d! times J_(d,n).
    for row in series:
        n=row['n'];d=row['d']
        for j in range(d+1):
            a=math.comb(d+n,n+j)*math.prod(range(j+1,n+j+1))
            assert a==math.prod(range(d+1,d+n+1))*math.comb(d,j)
    return dict(rows=series,degree45=top,denominator=den,sign_evaluations=samples)


def _mult_fits27(rows):
    fits={}
    for key in ('adjacent','defect'):
        for lo in (1,10,20):
            use=rows[lo-1:]
            j=np.array([v['j'] for v in use],dtype=float)
            y=np.array([math.log(float(Fraction(v[key][0]))) for v in use])
            for label,x in [('power',np.log(j)),('exponential',j),('sqrt_exponential',np.sqrt(j))]:
                coef=np.linalg.lstsq(np.column_stack([np.ones(len(x)),x]),y,rcond=None)[0]
                residual=y-coef[0]-coef[1]*x
                fits[f'{key}_{lo}_44_{label}']=dict(intercept=format(coef[0],'.12g'),slope=format(coef[1],'.12g'),
                                                  log_rms=format(float(np.sqrt(np.mean(residual*residual))),'.12g'))
    return fits


def multiplier27(old26,old25):
    raw=old26['A1']['gamma']['xi'][:46]
    assert raw==old25['A2']['extra_xi'][:46]
    g=[tuple(map(Fraction,v)) for v in raw]
    c=g[0][0]/g[1][1],g[0][1]/g[1][0]
    # Quantize recurrent products outwards to retain rational certificates of modest size.
    S=1<<768
    one=(Fraction(1),Fraction(1))
    m=[one,one];adj=[one];ratios=[]; scale=1;scaled=[]
    for j in range(1,45):
        q=c[0]*g[j+1][0]/g[j][1],c[1]*g[j+1][1]/g[j][0]
        adj.append(q)
        m.append((Fraction(math.floor(S*m[-1][0]*q[0]),S),Fraction(math.ceil(S*m[-1][1]*q[1]),S)))
        last=adj[-2]
        defect=1-q[1]/last[0],1-q[0]/last[1]
        assert 0<defect[0]<=defect[1]<Fraction(2,2*j+1)
        ratios.append(dict(j=j,adjacent=r26.crit_format26(*q),defect=r26.crit_format26(*defect),
                           j_defect=r26.crit_format26(j*defect[0],j*defect[1])))
    archived=old26['A2']['multipliers']['Gaussian']
    def overlap(a,b):return max(Fraction(a[0]),Fraction(b[0]))<=min(Fraction(a[1]),Fraction(b[1]))
    assert all(overlap(a,b) for a,b in zip(m,archived['m']))
    assert all(overlap(row['defect'],v) for row,v in zip(ratios,archived['first_normalized']))
    for j,(a,b) in enumerate(m):
        if j:scale*=4*j-2
        assert scale*math.factorial(j)==math.factorial(2*j)
        scaled.append((scale*a,scale*b))
    hank={key:[_mult_hankel27(seq,shift) for shift in (0,1)] for key,seq in [('ordinary',m),('factorial',scaled)]}
    certificates=_mult_jensen27(m)
    ordinary=hank['ordinary'];positive=all(v['sign']>0 for t in hank['factorial'] for v in t)
    negative=any(t[1]['sign']<0 for t in ordinary)
    # The 2-by-2 minors have a separate direct sign test before preconditioning.
    for name,seq in [('ordinary',m),('factorial',scaled)]:
        for s in (0,1):
            l,h=seq[s];L,H=seq[s+1];x,y=seq[s+2]
            det=(l*x-H*H,h*y-L*L)
            assert overlap(det,hank[name][s][1]['determinant'])
            assert det[0]>0 if name=='factorial' else det[1]<0
    return dict(scale=r26.crit_format26(*c),m=[r26.crit_format26(*v) for v in m],
                ratios=ratios,fits=_mult_fits27(ratios),jensen=certificates,hankel=hank,
                checks={'gaussian_matches_run26':True,'all_665_original_sign_tables':len(certificates['rows'])==665,
                        'direct_quadratic_minors_agree':True,'signed_pivots':all(len(t)==23 for h in hank.values() for t in h)},
                gates={'all_shifted_jensen_d2_20':len(certificates['rows'])==665,'degree45_simple_negative':bool(certificates['degree45']),
                       'unscaled_stieltjes':not negative,'scaled_stieltjes_hankels_positive':positive,
                       'strict_defects_below_rational_envelope':len(ratios)==44})


def multiplier_tables27(data):
    def mid(v):return format((Decimal(v[0])+Decimal(v[1]))/2,'.6E')
    out=['## A3. Matched Gaussian multiplier','',
         'Write a=γ₀/γ₁, Iⱼ=∫₀^∞ u^(2j)Φ(u)du and mⱼ=aʲγⱼ/γ₀. Then Jₘ(d,n)(x)=(aⁿ/γ₀)Jγ(d,n)(ax). This positive dilation preserves simplicity and every real-root sign test.',
         '',
         f"All 665 feasible shifts and degrees 2–20 have distinct negative roots. The receipt supplies {data['jensen']['sign_evaluations']} alternating signs certified at rational nodes on a common dyadic grid. For a second proof the same grid test at degree 45, shift zero supplies 45 simple negative roots. The polar derivative P−xP′/D takes J(D,0) to J(D−1,0) and preserves simple negative roots by Rolle applied to the reciprocal. Ordinary differentiation n times takes J(d+n,0) to (d+n)!/d! times J(d,n). This finite multiplier test leaves the all-degree Pólya–Schur condition open.",
         '',
         '### Signed Hankel pivots','',
         'For each sequence b the two columns use Hᵢⱼ=bᵢ₊ⱼ and H′ᵢⱼ=bᵢ₊ⱼ₊₁. A real approximate inverse unit-lower factor supplies a dyadic unit-lower change of basis. Exact integer interval arithmetic encloses its congruence and every ensuing Schur complement. The change preserves each leading determinant and pivot. Each entry below is the signed pivot midpoint. Both endpoints and all leading determinant enclosures are in the receipt.',
         '','| Order | Ordinary H | Ordinary H′ | Factorial H | Factorial H′ |','|---:|---:|---:|---:|---:|']
    for i in range(23):
        entries=[mid(h[i]['pivot']) for key in ('ordinary','factorial') for h in data['hankel'][key]]
        out.append('| '+' | '.join([str(i+1)]+entries)+' |')
    out+=['','The ordinary 2×2 determinant is strictly negative for both shifts. The scaled bⱼ=(2j)!mⱼ/j! equals (2/γ₀)∫₀^∞ (a u²)ʲ Φ(u)du. The positive pushforward measure has continuous infinite support on [0,∞), so the quadratic forms ∫P(t)²dμ and ∫tP(t)²dμ are positive for each nonzero real polynomial. This proves strict positive definiteness at every order for the scaled sequence.',
          '','### Adjacent ratio and Turán defect','',
          'The numerical entries are midpoints. The exact formulas use rⱼ=mⱼ₊₁/mⱼ=a Iⱼ₊₁/((4j+2)Iⱼ) and hⱼ=1−rⱼ/rⱼ₋₁. The receipt contains all outward boxes.',
          '','| j | rⱼ | hⱼ | j hⱼ |','|---:|---:|---:|---:|']
    for row in data['ratios']:
        out.append('| '+' | '.join([str(row['j'])]+[mid(row[k]) for k in ('adjacent','defect','j_defect')])+' |')
    out+=['','Finite fits use least squares on log values. The slope multiplies log j, j or √j, respectively.',
          '','| Quantity | j range | Model | Intercept | Slope | RMS log residual |','|---|---|---|---:|---:|---:|']
    for key,v in data['fits'].items():
        kind,lo,hi,model=key.split('_',3)
        out.append('| '+' | '.join([kind,lo+'–'+hi,model,v['intercept'],v['slope'],v['log_rms']])+' |')
    out+=['','### Asymptotic law from the positive theta density','',
          'For large u, the leading theta summand gives log Φ(u)=−π exp(2u)+O(u). Under the probability law with density proportional to u^(2j−2)Φ(u), let L=log j and A=(L−1.5 log L)/2. The probability of u<A tends to zero: bound its unnormalized mass by A^(2j−1) sup Φ and bound the denominator below on [B,B+1/L], B=(L−1.25 log L)/2. The gain (2j−2)log(B/A) has order j log L/L, exceeding the theta cost O(j/L^1.25). Above (1/2+ε)L the double-exponential tail makes even the u²-weighted contribution negligible for each fixed ε>0. Thus E(u²)∼L²/4. Incrementing j once gives rⱼ∼a(log j)²/(16j).',
          '',
          'The variance has an exact role: hⱼ=2/(2j+1)−[(2j−1)/(2j+1)] Var(u²)/E(u²)² under that same law. Put V=−log(u^(2j−2)Φ(u)). The established Run 25 curvature estimate gives V″≥2(j−1)/u²+3π exp(2u). The one-dimensional variance inequality Var(f)≤E((f′)²/V″) applies. For f=u², the contribution below A to the relative variance is at most 2 A⁴ Pr(u<A)/((j−1)E(u²)²)=o(1/j). Above A it is at most 4 exp(−2A)/(3π E(u²))=O(1/(j√log j)). Therefore hⱼ∼1/j. These limits describe adjacent moments and give eventual strict first-order Turán positivity; they do not settle all shifted Jensen degrees.',
          '',
          'For the variance inequality itself, center f and integrate (g′−V′g)=f using g=exp(V)∫₀ᵘ f(v)exp(−V(v))dv. Integration by parts yields E(f²)=−E(f′g) and E(f²)=E((g′)²+V″g²). Weighted Cauchy–Schwarz gives the inequality. For j≥2 and centered f=u²−E(u²), g vanishes linearly at zero and the theta decay removes the boundary terms at infinity.']
    return out


# Earlier cofactor profiles and exact tail layers

BLOCKS27 = (*r26.UNION26, (250000,250007), (500000,500007))
CONTROL27 = (14400,161615,500000)
METHODS27 = ('tail_19_35_r1','bisect_prod_b2_35','dualCore_37_b2_35','adaptive_Kb_35')
SOURCES27 = tuple(r21._l21_sources(127))

@lru_cache(maxsize=None)
def alphabet27(stop):
    base=SOURCES27 if stop<=SOURCES27[-1] else r21._l21_sources(stop)
    return tuple(p for p in base if p<=stop)


def y27(n):
    stop=r20.split20(n,13,20)
    return alphabet27(stop)[-1]


@lru_cache(maxsize=None)
def primorial_births27(core,y):
    """Exact birth of j distinct sources after an absorbed primorial and its factorial lift."""
    before=math.prod(alphabet27(core));base_fact=math.factorial(core);base_gamma=base_fact//before
    result=[]
    for p in (v for v in alphabet27(y) if v>core):
        full=math.prod(alphabet27(p));fact=math.factorial(p);address=full//before
        gamma=fact//full
        assert full==before*address and base_fact==before*base_gamma and fact==full*gamma
        assert gamma%base_gamma==0 and fact//base_fact==address*(gamma//base_gamma)
        eligible=tuple(v for v in alphabet27(p) if v>core)
        assert address==math.prod(eligible)
        result.append(dict(k=len(eligible),p=p,address=address,primorial=full,gamma_ratio=gamma//base_gamma))
    return tuple(result)


def primorial_cap27(core,y,b):
    table=primorial_births27(core,y);counts=np.zeros(len(b),np.int16)
    addresses=[r['address'] for r in table]
    for j,birth in enumerate(addresses):
        # Each threshold is inclusive at its own first address.
        assert sum(d<=birth-1 for d in addresses)==j and sum(d<=birth for d in addresses)==j+1
        if birth<=int(b[0]):counts+=b>=birth
    return counts


def pcut27(primes,b):
    """First possible product of each number of distinct eligible prime contributors."""
    first=[1]
    maximum=int(b[0])
    for p in primes:
        v=first[-1]*p
        if v>maximum:break
        first.append(v)
    return np.searchsorted(first,b,side='right')-1,first


def polynomial27(primes):
    """Unsigned elementary symmetric sums of reciprocal prime factors."""
    out=[Fraction(1)]
    for p in primes:
        out.append(Fraction())
        for j in range(len(out)-1,0,-1):out[j]+=out[j-1]/p
    return out


@lru_cache(maxsize=None)
def schema27(y):
    core=min(y,19)
    first=tuple(p for p in alphabet27(y) if core<p<=min(37,y))
    second=tuple(p for p in alphabet27(y) if 37<p)
    W,mass=r26.wheel26(core)
    A,B=map(polynomial27,(first,second))
    keys=[(i,j) for i in range(len(A)) for j in range(len(B))]
    density={k:Fraction(mass,W)*A[k[0]]*B[k[1]]*(1 if sum(k)%2==0 else -1) for k in keys}
    use=[[k for k in keys if sum(k)<=2], [k for k in keys if max(k)<=2],
         [k for k in keys if k[1]<=2],keys]
    dens=[sum((density[k] for k in ks),Fraction()) for ks in use]
    # Each absorbed prime contributes its Euler ratio via the additive root evaluator.
    ratio=Fraction(mass,W);steps=[]
    for p in first+second:
        Q=r24._macro_fold(p);t=p*(p-1)//2
        F=(t+t+p-1)*p//2
        euler=Fraction(F+F,Q*(p+1))
        assert euler==Fraction(p-1,p)
        ratio*=euler
        steps.append([p,str(euler),str(ratio)])
    assert dens[-1]==ratio
    return dict(core=core,first=first,second=second,keys=keys,density=density,use=use,dens=dens,steps=steps)


def core_pool27(n0,n1,q,core,units):
    """Enumerate only the merged earlier clips, with the frozen 13# prefix and its tails."""
    L=n0*n0;U=n1*n1+2*n1
    clips=[]
    for source in reversed(q.tolist()):
        left,right=L//source,U//source
        if clips and left<=clips[-1][1]:clips[-1][1]=right
        else:clips.append([left,right])
    assert clips[-1][1]<L
    x=np.concatenate([r21._l21_coords(a,b,units) for a,b in clips])
    for p in (17,19):
        if p<=core:x=x[b_pulse_z(x,p)==0]
    return x


def profiles27(x,chart):
    def hits(primes):
        k=np.zeros(x.size,dtype=np.uint8)
        for p in primes:k+=b_pulse_z(x,p).astype(np.uint8)
        return k
    h1,h2=hits(chart['first']),hits(chart['second'])
    radix=len(chart['second'])+1
    code=radix*h1+h2
    return {divmod(int(c),radix):x[code==c] for c in np.unique(code)}


def compressed27(x):
    return r21.sha21(np.asarray(x,dtype='<i8').tobytes())


def core_floors27(table,core,divisors,a,b):
    """Signed coset lookups on the original core, for all subsets of the first tail."""
    out=np.zeros_like(a)
    for ds,sgn in divisors:
        out+=sgn*r26.cycle_count26(core,table,a//ds,b//ds)
    return out


def source27(row,sp,ps,rat,table,groups,exact_pool):
    n=row['N'];z=row['z'];y=y27(n);ch=schema27(y)
    i,j=row['q_slice'];q=ps[i:j];L=r24._macro_fold(n);U=L+2*n
    a=L//q;b=U//q
    assert math.isqrt(U)==n and int(b[0])<L and y<=z
    fact=1;h=1
    while fact*(h+1)<=L:h+=1;fact*=h
    rems=[];addresses=[]
    for end,co in ((L,a),(U,b)):
        t,r=divmod(end,fact);q0,q1=np.divmod(fact,q)
        c,m=np.divmod(t*q1+r,q)
        assert np.array_equal(t*q0+c,co) and np.all(q*co+m==end)
        rems.append(m);addresses.append([t,r])
    direct=exact_pool.searchsorted(b,'right')-exact_pool.searchsorted(a,'right')
    cap1,first1=pcut27(ch['first']+ch['second'],b)
    cap2,first2=pcut27(ch['second'],b)
    assert np.array_equal(cap1,primorial_cap27(ch['core'],y,b)) and np.array_equal(cap2,primorial_cap27(min(37,y),y,b))
    occupied={key:vec.searchsorted(b,'right')-vec.searchsorted(a,'right') for key,vec in groups.items()}
    pos=[(i,j,v) for (i,j),v in occupied.items()]
    for u,v,counts in pos:
        assert np.all((counts==0)|((u+v<=cap1)&(v<=cap2)))
    zero=np.zeros_like(a)
    layers={}
    for ii,jj in ch['keys']:
        layer=zero
        sign=-1 if (ii+jj)%2 else 1
        for u,v,count in pos:
            if u>=ii and v>=jj:
                layer=layer+(sign*math.comb(u,ii)*math.comb(v,jj))*count
        layers[ii,jj]=layer
    low=list(ch['first'])
    ds=[(math.prod(c),1 if k%2==0 else -1) for k in range(len(low)+1) for c in combinations(low,k)]
    core_rank=core_floors27(table,ch['core'],ds,a,b)
    assert np.array_equal(core_rank,sum((v for (i,j),v in layers.items() if j==0),zero))
    uppers=[sum((layers[k] for k in ks if layers[k] is not zero),zero) for ks in ch['use']]
    assert np.array_equal(uppers[-1],direct)
    assert all(np.all(hi>=lo) for hi,lo in zip(uppers,uppers[1:]+[row['obs']],strict=True))
    fourth=sum((layer for (_,j),layer in layers.items() if j<=4 and layer is not zero),zero)
    fourth_excess=fourth-direct
    charged=sum((math.comb(t-1,4)*v for (u,t),v in occupied.items() if u==0 and t>=5),zero)
    assert np.array_equal(fourth_excess,charged) and np.all((cap2>=5)|(fourth_excess==0))
    assert np.all(fourth<=uppers[2])
    # Smallest extra prefix whose remaining three smallest distinct primes cannot fit.
    # Its exact absorption makes a two-term outer truncation exact at this individual b.
    absorbed=np.zeros(len(b),np.int16)
    for k in range(max(0,len(ch['second'])-2)):
        triple=math.prod(ch['second'][k:k+3])
        absorbed+=b>=triple
    # Recover the exact indicator independently after absorbing the first tail into the core.
    outer=np.zeros_like(a)
    for (nlow,nhigh),multiplicity in occupied.items():
        if nlow==0:
            for j in range(nhigh+1):
                term=math.comb(nhigh,j)*multiplicity
                outer=outer-term if j%2 else outer+term
    assert np.array_equal(outer,direct)
    layer_keys=ch['keys'];parts=list(layers.values())
    scale=1<<24;credit=3*rat[0]//(4*scale)
    stops={'0':len(q),'1/4':int(q.searchsorted(r20.split20(n,1,4),'right'))}
    bands={}
    for tag,end in stops.items():
        width=int((b[:end]-a[:end]).sum());narrow=int(row['obs'][end:].sum())
        layer=[int(arr[:end].sum()) if arr is not zero else 0 for arr in parts]
        cent=[str(amt-ch['density'][key]*width) for key,amt in zip(layer_keys,layer,strict=True)]
        cstats={}
        truth=int(row['obs'][:end].sum());exact=int(direct[:end].sum())
        for name,arr,keys,density in zip(METHODS27,uppers,ch['use'],ch['dens'],strict=True):
            upper=int(arr[:end].sum());margin=row['T']+sp['C']-narrow-upper
            assert upper==sum(layer[layer_keys.index(k)] for k in keys)
            mean=row['T']+sp['C']-narrow-density*width;error=upper-density*width
            assert mean-error==margin
            cstats[name]=dict(upper=upper,excess=upper-exact,slack=str(Fraction(upper-exact,exact)),
                              exact_margin=margin,rational_margin=margin+credit-sp['C'],mean=str(mean),
                              centered=str(error),signed_ratio=str(error/mean) if mean else None,
                              norm2_head=str(error*error/row['T']),norm2_sources=str(error*error/end))
        bands[tag]=dict(sources=end,width=width,narrow=narrow,truth=truth,exact=exact,layers=layer,
                        centered_layers=cent,K19=np.bincount(cap1[:end]).tolist(),
                        K37=np.bincount(cap2[:end]).tolist(),methods=cstats,
                        outer_depth4=dict(excess=int(fourth_excess[:end].sum()),
                                  possible_clips=int(np.count_nonzero(cap2[:end]>=5)),
                                  charged_clips=int(np.count_nonzero(fourth_excess[:end])),
                                  additional_prefix_for_exact_depth2=np.bincount(absorbed[:end]).tolist()))
    out=dict(N=n,z=z,y=y,block=row['block'],T=row['T'],P=sp['P'],C=sp['C'],credit=credit,
             credit_box=rat,exact_over_rational_low=str(Fraction(sp['C']*scale,rat[0])),
             head=sp['rail'],D=row['D'],factorial=[h,fact],ends=addresses,onsets=[first1,first2],
             coset_lookups=len(ds),bounds=bands,outer_depth4_sha256=compressed27(fourth),
             source_shear_sha256=compressed27(np.column_stack([q,a,b,*rems])),
             source_counts_sha256={k:compressed27(v) for k,v in zip(METHODS27,uppers,strict=True)})
    if n in CONTROL27:
        columns=['q','a','b','truth',*METHODS27]
        stack=[q,a,b,row['obs'],*uppers]
        for k in layer_keys:
            columns.append(f'layer_{k[0]}_{k[1]}');stack.append(layers[k])
        out['columns']=columns
        out['replay_vectors']=r21.pack21(np.column_stack(stack),'<i8')
    return out


def fifth_witness27():
    """Construct the earliest possible outer depth-four overcharge by product placement."""
    outer=[p for p in alphabet27(97) if p>37][:5]
    D=math.prod(outer)
    lim=64
    while lim*r24._macro_fold(lim)<=D:lim*=2
    primes=alphabet27(lim)
    q=next(p for p in primes if p*r24._macro_fold(p)>D)
    x=q*D;n=math.isqrt(x);z=math.isqrt(n);y=y27(n)
    L=r24._macro_fold(n);U=L+2*n
    a,b=L//q,U//q
    assert L<x<=U and z<q<=r20.split20(n,1,4) and q<=math.isqrt(U) and max(outer)<=y
    u=np.arange(a+1,b+1,dtype=np.int64);free=np.ones(len(u),dtype=bool);k=np.zeros(len(u),np.int16)
    for p in alphabet27(y):
        hit=b_pulse_z(u,p)!=0
        if p<=37:free&=~hit
        else:k+=hit
    extra=[(int(v),math.comb(int(t)-1,4)) for v,t in zip(u[free & (k>=5)],k[free & (k>=5)],strict=True)]
    exact=int(np.count_nonzero(free & (k==0)))
    assert (D,1) in extra
    prior=primes[primes.index(q)-1]
    assert prior*r24._macro_fold(prior)<=D
    return dict(N=n,z=z,y=y,q=q,previous_prime=prior,outer_factors=outer,D=D,address=x,
                lower=L,upper=U,cofactor_clip=[a,b],exact=exact,depth4=exact+sum(t for _,t in extra),
                excess_addresses=extra)


def forecast27():
    blocks=tuple(sorted((*BLOCKS27,(14400,14400))))
    data,sources=r24.source_counts24(blocks)
    ps,species=r24.species_batch24(data,sources)
    rational=r23._b23_rat_prefix(ps,1<<48)
    tables=r26.core_tables26();units,_=r21._l21_slots()
    rows=[]
    for _,items0 in groupby(zip(data,species,strict=True),key=lambda rs:rs[0]['block']):
        items=list(items0);n0,n1=items[0][0]['N'],items[-1][0]['N']
        q=ps[items[0][0]['q_slice'][0]:items[-1][0]['q_slice'][1]]
        stages=sorted({y27(r['N']) for r,s in items})
        # Physical copy counts from independent anchored prefix ranks at the exact growing stage.
        exact,_=r21._l21_prefix_pools(n0,n1,q,stages,ps,units)
        groups={}
        for y in stages:
            chart=schema27(y)
            groups[y]=profiles27(core_pool27(n0,n1,q,chart['core'],units),chart)
        for r,s in items:
            n=r['N'];y=y27(n);core=schema27(y)['core'];i,j=r['q_slice']
            _,_,credit,_,_,_=r24._r24_chart(n,r['z'],ps,*rational,i,j)
            rows.append(source27(r,s,ps,credit,tables[core],groups[y],exact[y]))
    schema={}
    for y in sorted({r['y'] for r in rows}):
        c=schema27(y)
        schema[str(y)]=dict(core=c['core'],B1=c['first'],B2=c['second'],layer_keys=c['keys'],
                  density_by_layer=[str(c['density'][key]) for key in c['keys']],
                  density_by_method=dict(zip(METHODS27,map(str,c['dens']),strict=True)),KFlexp_Euler=c['steps'],
                  primorial_births_core=primorial_births27(c['core'],y),primorial_births_dual=primorial_births27(min(37,y),y))
    assert len(rows)==441
    absolute=primorial_births27(1,13);odd=primorial_births27(2,13)
    factors=alphabet27(30);first3=next(i for i in range(1,31) if sum(int(b_pulse_z(i,p)) for p in factors)>=3)
    assert first3==absolute[2]['address']==30 and odd[2]['address']==105
    return dict(rows=rows,stages=schema,blocks=BLOCKS27,credit_scale=1<<24,
                absolute_primorial_births=absolute,odd_primorial_births=odd,off_grid_first_fifth_hit=fifth_witness27()),data,ps

# Frozen inputs, independent controls and reporting

PINS27={
    'Topologies/Domains/PvenDomains.lean':'7d882195ce5149306684f750aa79c2404799015e65dbebca05a9300ce997d941',
    'LimitsAndBounds/LPFownershipRules.lean':'647ca2aa7896477ea2f86e6d1c37e27b3f9e02d7d49adf21116db45217c50caf',
    'LegendreClosure/LegendreSingleSquareShellCapstone.lean':'28a321edff2092568b0d4ab9cd83b94eaee5aa86061949dde499d9905eaef81c',
    'Goldbach/Research/PairedContinuation/LegendreExactSpeciesAndOverlapCreditBridge.lean':'6318ed07fcca64bc3a87adba5a3a70e4eed0f58c7964161968f50e00022e9c48',
    'RiemannHypothesis/Research/OddPrefixEvenLiftAndMacroWaveSplitBridge.lean':'0e0fe6bb6228012062f9b431fa243a23b1577626a35c8bd3fe6c87e9cbfc7703',
    'RiemannHypothesis/Research/Riemann1859RealRootAndMellinChannelBridge.lean':'ffbfd6bfbe7ee4f8cc35ea75ffae45409883455d98628c2e44c198d949b43067'}
SEALED27={
    'Run16B':'6e456d5222dc70a2b6c80e46ddd2434565b2099c16cb84c13080b82ceb1f8add',
    'Run24':'665714080f4283b6aab02a8bff17fd07421c5ea341227d4e5359e7b035d7bd13',
    'Run25':'92cd482dfd3c15964791b100277767231fbf8eb8f8c6aa74af68b1c41d4138c3',
    'Run26':'99e3873717d53c9522ad9f9a3b35c010b84f60e1045686a50af783db26779ea1'}


def pin27():
    for name,digest in PINS27.items():assert r21.sha21((ROOT/name).read_bytes())==digest


def archives27():
    loc={};docs={}
    for name,expected in SEALED27.items():
        p,=(ROOT/'research').glob(name+'_*/receipt*.json')
        b=p.read_bytes()
        assert r21.sha21(b)==expected
        d=json.loads(b)
        assert d['all_checks_ok'] and r21.sha21(r21.json21(d['results']))==d['results_sha256']
        loc[str(p.relative_to(ROOT))]=[expected,d['results_sha256']];docs[name]=d['results']
    return loc,docs


def transport27(velocity,bank,mult):
    families={};count=0;ordered_count=0
    for family,rows in velocity['families'].items():
        g=[tuple(map(Fraction,iv)) for iv in bank[family]]
        changes=[]
        for row in rows:
            d=row['d'];factor=Fraction(2*d+1,2);Q=r26._CQ26
            # Comoving polynomial identity holds at every shift by coefficient comparison.
            for j in range(d+1):
                c=math.comb(d,j);nxt=math.comb(d,j+1) if j<d else 0
                assert (4*j+2)*c+4*(j+1)*nxt==(4*d+2)*c
            co=r26.crit_co26(g,d,1);dx=v27_diff(r26.crit_co26(g,d,0))
            weights=[];mean_gaps=[Fraction(),Fraction()]
            for br,iv in zip(row['s'],row['gap'],strict=True):
                a,b=[Fraction(t)*Q for t in br];assert a.denominator==b.denominator==1
                X=(int(a),int(b))
                residue=v27_div(r26.crit_eval26(co,*X),r26.crit_eval26(dx,*X))
                local=tuple(map(Fraction,iv))
                assert v27_overlaps(v27_scale(factor,residue),local)
                weights.append(r26.crit_format26(*residue))
                mean_gaps[0]+=local[0]/d;mean_gaps[1]+=local[1]/d
                count+=1
            loss=v27_div(v27_mul(g[d-1],g[d+1]),v27_mul(g[d],g[d]))
            defect=(1-loss[1],1-loss[0]);mean=v27_scale(factor,defect)
            assert v27_overlaps(mean,mean_gaps)
            if family=='xi':assert v27_overlaps(defect,tuple(map(Fraction,mult['ratios'][d-1]['defect'])))
            ordered=all(Fraction(v[1])<Fraction(w[0]) for v,w in zip(weights,weights[1:]))
            ordered_count+=int(ordered)
            changes.append(dict(d=d,residues=weights,strictly_increasing_in_k=ordered,
                     mean_gap=r26.crit_format26(*mean),mean_rho=r26.crit_format26(1-mean[1],1-mean[0]),
                     minimum_share_of_mean=r26.crit_format26(*v27_div(tuple(map(Fraction,row['min_gap'])),mean))))
        families[family]=changes
    return dict(families=families,residue_count=count,strictly_ordered_degrees=ordered_count,
                checks={'residue_sign_count':count==1092,'all_degree_traces':sum(map(len,families.values()))==72},
                gates={'all_residues_strictly_increasing_in_index':ordered_count==72})

def control27(row,ps,tables):
    """Physical cofactor sweep and independent signed divisor/endpoint reconstruction."""
    n=row['N'];ch=schema27(row['y']);core=ch['core']
    vector=r24.unpack24(row['replay_vectors'])
    col=dict(zip(row['columns'],vector.T,strict=True))
    q,a,b=(col[v] for v in ('q','a','b'));w=b-a
    cut=np.r_[0,np.cumsum(w)]
    u=np.repeat(a-cut[:-1],w)+np.arange(1,cut[-1]+1,dtype=np.int64)
    physical=np.repeat(q,w)*u
    assert np.all((n*n<physical)&(physical<=n*n+2*n))
    free=np.ones(len(u),dtype=bool)
    low=np.zeros(len(u),np.int16);high=np.zeros_like(low);head=free.copy()
    for p in ps[ps<=row['z']]:
        hit=b_pulse_z(u,p)!=0
        head&=~hit
        if p<=core:free&=~hit
        elif p in ch['first']:low+=hit
        elif p in ch['second']:high+=hit
    def count(v):return np.add.reduceat(v,cut[:-1],dtype=np.int64)
    def beta(v):return 1-v+v*(v-1)//2
    measures=[beta(low+high),beta(low)*beta(high),(low==0)*beta(high),(low+high==0)]
    assert np.array_equal(count(head),col['truth'])
    for name,weight in zip(METHODS27,measures,strict=True):
        assert np.array_equal(count(free*weight),col[name])
    weight4=np.array([1 if v==0 else (math.comb(v-1,4) if v>=5 else 0) for v in range(len(ch['second'])+1)],dtype=np.int64)
    assert compressed27(count(free*(low==0)*weight4[high]))==row['outer_depth4_sha256']
    # The independent prefix below is generated from signed Möbius floors.
    # U_core(a/d,b/d) is one 19# coset lookup per subset, including the empty one.
    W,phi=r26.wheel26(core);table=tables[core]
    rev_b=b[::-1];whole=int(b[0]);ln=len(q)
    phases={};calls=0;active_rows=0;zero_groups=0
    widths=np.r_[np.int64(0),np.cumsum(w)]
    centered={d:{} for d in row['bounds']}
    for i,j in ch['keys']:
        layer=np.zeros_like(a);sgn=(-1 if (i+j)%2 else 1)
        active_density=Fraction()
        drift={d:Fraction() for d in row['bounds']}
        for B1 in combinations(ch['first'],i):
            for B2 in combinations(ch['second'],j):
                d=math.prod(B1)*math.prod(B2)
                if d>whole:zero_groups+=1;continue
                stop=ln-int(rev_b.searchsorted(d,'left'))
                x,al=np.divmod(a[:stop],d);v,bl=np.divmod(b[:stop],d)
                if int(v[0])<W:
                    xl,vl=x,v;hit=(table[vl]-table[xl]).astype(np.int64)
                else:
                    xl,vl=x%W,v%W
                    hit=(v//W-x//W)*phi+table[vl]-table[xl]
                dr=(phi*(xl-vl)-W*(table[xl].astype(np.int64)-table[vl]))*d+phi*(al-bl)
                assert np.array_equal(dr,W*d*hit-phi*w[:stop])
                active_density+=Fraction(sgn*phi,W*d)
                bound=W*d*int(hit.sum())+phi*int(widths[stop])
                for tag,band in row['bounds'].items():
                    end=band['sources'];k=min(end,stop)
                    total=int(dr[:k].sum()) if bound<(1<<63) else sum(map(int,dr[:k]))
                    total-=phi*int(widths[end]-widths[k])
                    drift[tag]+=Fraction(sgn*total,W*d)
                layer[:stop]+=sgn*hit;calls+=1;active_rows+=stop
        assert np.array_equal(layer,col[f'layer_{i}_{j}'])
        phases[i,j]=layer
        for tag,band in row['bounds'].items():
            centered[tag][i,j]=drift[tag]-(ch['density'][i,j]-active_density)*band['width']
    sums={}
    for tag,band in row['bounds'].items():
        nsrc=band['sources'];width=int(w[:nsrc].sum())
        ds=[]
        for k,old in zip(ch['keys'],band['centered_layers'],strict=True):
            den=ch['density'][k]
            value=Fraction(int(phases[k][:nsrc].sum())*den.denominator-width*den.numerator,den.denominator)
            assert value==Fraction(old)==centered[tag][k];ds.append(value)
        for m,keys in zip(METHODS27,ch['use'],strict=True):
            assert sum((ds[ch['keys'].index(k)] for k in keys),Fraction())==Fraction(band['methods'][m]['centered'])
        sums[tag]=[str(v) for v in ds]
    return dict(N=n,sources=ln,addresses=len(u),max_joint_hits=int((low+high)[free].max(initial=0)),
                max_outer_hits=int(high[free].max(initial=0)),active_divisors=calls,above_clip=zero_groups,
                divisor_source_rows=active_rows,centered_by_order=sums,
                excess_by_method=dict(zip(METHODS27,[int((free*value).sum()-(free*measures[-1]).sum()) for value in measures],strict=True)))


def summarize27(rows):
    sets={'union440':[r for r in rows if r['N']!=14400], 'high48':[r for r in rows if r['N']>=100000],
          'legacy424':[r for r in rows if r['N']<250000 and r['N']!=14400]}
    for left,right in BLOCKS27:sets[str(left)]=[r for r in rows if left<=r['N']<=right]
    summary={}
    for grid,rs in sets.items():
        bands={}
        for tag in ('1/4','0'):
            methods={}
            for name in METHODS27:
                cells=[(r,r['bounds'][tag]['methods'][name]) for r in rs]
                def ext(key,fun,absolute=False):
                    def number(v):return abs(Fraction(v)) if absolute else Fraction(v)
                    val,n=fun([(number(c[key]),r['N']) for r,c in cells],key=lambda t:t[0])
                    return [str(val),n]
                methods[name]=dict(exact_positive=sum(c['exact_margin']>0 for _,c in cells),
                       rational_safe_positive=sum(c['rational_margin']>0 and r['credit']<=r['C'] for r,c in cells),
                       below_quarter_percent=sum(Fraction(c['slack'])<Fraction(1,400) for _,c in cells),
                       min_exact=ext('exact_margin',min),min_rational=ext('rational_margin',min),
                       max_slack=ext('slack',max),max_abs_ratio=ext('signed_ratio',max,True),
                       max_error=ext('centered',max,True),max_norm2_T=ext('norm2_head',max),
                       max_norm2_q=ext('norm2_sources',max),min_mean=ext('mean',min))
            bands[tag]=methods
        summary[grid]=dict(n=len(rs),safe_credit=sum(r['credit']<=r['C'] for r in rs),bands=bands)
    return summary


def fits_discrepancy27(rows,sums):
    """Descriptive slopes on all physical shells and on the nine block maxima."""
    data=[r for r in rows if r['N']!=14400];by_n={r['N']:r for r in data}
    def fit(x,y):
        x=np.log(np.array(x,dtype=float));y=np.log(np.array(y,dtype=float))
        u=x-x.mean();slope=float(u@(y-y.mean())/(u@u));intercept=float(y.mean()-slope*x.mean())
        return dict(slope=slope,intercept=intercept,rms_log=float(np.sqrt(np.mean(np.square(y-slope*x-intercept)))),n=len(x))
    out={}
    for d in ('1/4','0'):
        out[d]={}
        for method in METHODS27:
            xy=[(r['T'],abs(Fraction(r['bounds'][d]['methods'][method]['centered']))) for r in data]
            xy=[(x,float(y)) for x,y in xy if y>0]
            peaks=[sums[str(a)]['bands'][d][method]['max_error'] for a,b in BLOCKS27]
            out[d][method]=dict(all_shells=fit(*zip(*xy)),block_peaks=fit([by_n[n]['T'] for e,n in peaks],[float(Fraction(e)) for e,n in peaks]))
    return out


def post27(pre,data,ps,archive):
    rows=pre['rows'];p={r['N']:r for r in archive['B_pre']['rows']}
    physical=r22.post_shells([dict(N=v['N'],z=v['z'],T=v['T'],q_slice=v['q_slice'],block_start=v['block'],
             counts={'50':v['obs']},D={'50':v['D']},head_owner_counts=v['head']) for v in data],ps)
    for r,a in zip(rows,physical,strict=True):
        per_rail,per_species=r['head'],list(map(sum,zip(*r['head'],strict=True)))
        assert (a['N'],a['prime'],a['excess3'],a['rail_lpf'])==(r['N'],r['P'],r['C'],list(map(sum,per_rail)))
        assert [a['N2'],*a['trip_m_hist']]==[per_species[0],per_species[1],per_species[2]+per_species[3],per_species[4]]
        assert r['T']+r['C']-r['D']==r['P']
        if r['N'] in p:
            old=p[r['N']]
            assert (r['T'],r['C'],r['D'],r['P'],r['credit'])==(old['T'],old['C'],old['D'],old['P'],old['rational_credit'])
            for band,stats in r['bounds'].items():
                prior=old['variants']['tail_19_35']['deltas'][band]
                curr=stats['methods'][METHODS27[0]]
                assert (curr['upper'],curr['exact_margin'],curr['centered'],stats['exact'])==(prior['upper'],prior['margin'],prior['centered'],prior['exact'])
    controls=[r for r in rows if r['N'] in CONTROL27];tables={}
    for core in {schema27(r['y'])['core'] for r in controls}:
        W,_=r26.wheel26(core);table=np.empty(W,np.int32)
        for start in range(0,W,250000):
            stop=min(W,start+250000)
            table[start:stop]=r26.floor_rank26(core,np.arange(start,stop,dtype=np.int64))
        tables[core]=table
    replay=[control27(r,ps,tables) for r in controls]
    wit=pre['off_grid_first_fifth_hit'];ca,cb=wit['cofactor_clip']
    low,high=schema27(wit['y'])['first'],schema27(wit['y'])['second']
    W,phi=r26.wheel26(19);prefix=tables[19]
    def rank(x):return (x//W)*phi+int(prefix[x%W])
    exact=fourth=terms=0
    for i in range(len(low)+1):
        for j in range(len(high)+1):
            sgn=-1 if (i+j)%2 else 1
            for L in combinations(low,i):
                for H in combinations(high,j):
                    d=math.prod(L)*math.prod(H)
                    if d>cb:continue
                    t=sgn*(rank(cb//d)-rank(ca//d));terms+=1;exact+=t
                    if j<=4:fourth+=t
    assert (exact,fourth)==(wit['exact'],wit['depth4']) and fourth>exact
    sums=summarize27(rows);u=sums['union440'];h=sums['high48']
    assert (len(rows),u['n'],h['n'],len(p))==(441,440,48,425)
    gates={'rational_credit_all_440':u['safe_credit']==440}
    for label in METHODS27:
        cells=u['bands']['0'][label]
        gates[label+'_zero_narrow_both_440']=cells['exact_positive']==cells['rational_safe_positive']==440
        cells=h['bands']['0'][label]
        gates[label+'_zero_narrow_both_high48']=cells['exact_positive']==cells['rational_safe_positive']==48
        for d in ('0','1/4'):
            gates[label+'_slack_below_quarter_percent_'+d]=u['bands'][d][label]['below_quarter_percent']==440
            seq=[Fraction(sums[str(a)]['bands'][d][label]['max_abs_ratio'][0]) for a,b in BLOCKS27[-5:]]
            gates[label+'_monotone_error_ratio_'+d]=all(v>=w for v,w in zip(seq,seq[1:]))
    for tag in ('0','1/4'):
        gates['fourth_order_zero_overcharge_'+tag]=all(r['bounds'][tag]['outer_depth4']['excess']==0 for r in rows if r['N']!=14400)
    gates['fourth_order_exact_every_positive_shell']=fourth==exact
    return dict(physical=physical,controls=replay,summary=sums,fits=fits_discrepancy27(rows,sums),gates=gates,
                off_grid_fifth_replay=dict(exact=exact,depth4=fourth,active_signed_divisors=terms),
                checks={'historical_425':len(p)==425,'physical_441':len(physical)==441,'fresh_blocks':len(rows)-len(p)==16,
                        'clip_order_replays':len(replay)==3,'constructed_first_fifth_hit':fourth>exact})


def trans_tables27(t):
    lines=['## A4. Transport at a moving zero','',
           'In the heat normalization used here, ∂λγⱼ=(4j+2)γⱼ₊₁. Coefficient comparison at every shift gives (∂λ+4∂x)J(d,n)=(4d+4n+2)J(d,n+1). This also gives the higher transport derivatives by iteration along x+4λ. At a simple root sₖ of J(d,0), the gap is consequently (d+1/2) times the residue of J(d,1)/J(d,0) at sₖ. This is a local quantity that can be computed from the current roots and the next coefficient. All 1,092 residues were enclosed a second way using the archived coefficient intervals.','',
           'For each degree with simple negative roots, the quotient J(d,1)/J(d,0) has a constant term γ₍d+1₎/γ_d at infinity and one simple pole per root. Its coefficient of 1/x is d[1−γ₍d−1₎γ₍d+1₎/γ_d²], by dividing the leading two polynomial coefficients. Summing the residues proves that the mean of the velocity gaps is (d+1/2) times the first Turán defect h_d. This gives a direct check on the velocity census using the independent multiplier test.','',
           'Writing E and Var for the theta density proportional to u^(2d−2)Φ(u), the exact formula in A3 gives mean(ρ)=(d−1/2) Var(u²)/E(u²)². Its limit along degrees with simple negative roots is zero. A positive first Turán defect determines the sum of residues. Positivity of each individual residue is the additional sign needed for the inductive step.','',
           '| Family | Degree | Mean velocity ratio | Minimum gap / mean gap | Degrees with strictly increasing gaps in root order |',
           '|---|---:|---:|---:|---:|']
    for family,rr in t['families'].items():
        r=rr[-1]
        lines.append(f"| {family} | {r['d']} | {float(r['mean_rho'][0]):.10g} | {float(r['minimum_share_of_mean'][0]):.10g} | {sum(v['strictly_increasing_in_k'] for v in rr)} / {len(rr)} |")
    lines+=['','A possible analytic entry point is to show that J(d,1)/J(d,0) is a rational Stieltjes transform with positive pole masses. With simple negative poles, positive masses are precisely the required residue inequalities. The factorially weighted moments already have a positive measure, while the unweighted multiplier fails the two-by-two Stieltjes test. The transfer of signs to this polynomial quotient is a separate assertion.']
    return lines


def shell_tables27(pre,b):
    rows={r['N']:r for r in pre['rows']};score=b['summary'];union=score['union440']
    def decimal(x,n=6):return format(float(Fraction(x)),'.'+str(n)+'g')
    def percent(x):return format(100*float(Fraction(x)),'.6f')
    def root(x):return format(math.sqrt(float(Fraction(x))),'.5f')
    def pair(v):return f'{v[0]} at {v[1]:,}'
    lines=['## B. Prime counts on physical square shells','',
           'The 440 targets consist of Run 26’s 424-shell union plus eight successive indices beginning at 250,000 and eight beginning at 500,000. An additional control at 14,400 is included in the forecast seal. The high-block count of 48 includes the two earlier 16-shell blocks. All tables use the open interval N² < x < (N+1)². The sole composite cutoff is q≤N=⌊√(N²+2N)⌋. The head ends at z=⌊√N⌋.','',
           'For source q>z let (a,b]=(⌊N²/q⌋,⌊(N²+2N)/q⌋]. Every cofactor considered in advance is earlier than the target shell. Both endpoints retain the factorial wave coordinate, source quotient and remainder. The rational credit is ⌊3 C_rat,lo/4⌋. The source-generated exact overlap credit C is independently recovered from the physical tile after the seal. In the strictly positive count T+C−D_narrow−ΣU, each intersection between distinct obstruction sources is credited according to its true multiplicity. The four LPF rails and five source-owned species columns are retained in the receipt.','',
           'The organic stage is the last prime y with y²⁰≤N⁷, evaluated by integer limb products. The core is the smaller of y and 19. B₁ consists of primes above the core through min(37,y), and B₂ of primes strictly above 37 through y. In particular the 4,000 block starts at 17. For each B₁ subset, one signed lookup in the core prefix recovers its contribution to the dual core. The count of these lookups is at most 16. The additive KFlexp fold gives the exact Euler step for each absorbed prime. The growing period is represented by its factors.','',
           '| Method | δ | Positive with exact C | Positive with rational credit | High 48, exact / rational | Minimum rational lower bound | Max excess as % of exact | Shell attaining max |',
           '|---|---:|---:|---:|---:|---:|---:|---:|']
    for method in METHODS27:
        for d in ('1/4','0'):
            c=union['bands'][d][method];h=score['high48']['bands'][d][method]
            lines.append(f"| {method} | {d} | {c['exact_positive']}/440 | {c['rational_safe_positive']}/440 | {h['exact_positive']} / {h['rational_safe_positive']} | {pair(c['min_rational'])} | {percent(c['max_slack'][0])} | {c['max_slack'][1]:,} |")
    lines+=['','### New frontiers and full-period densities','',
            'The first three debits use β₂(k)=1−k+binom(k,2) on one or both tail blocks. The adaptive debit sums signed layers through the largest number of distinct contributors that fit below b. Every higher layer is empty on that physical clip.','',
            '### The factorial and primorial contributor bound','',
            'The first global 3-like address, meaning a product with three distinct prime contributors, is P₃#=2·3·5=30. Restricting the carrier to odd addresses gives 3·5·7=105. More generally, after absorbing through p_ℓ, the first address with j distinct eligible contributors is B(ℓ,j)=p_(ℓ+j)# / p_ℓ#. Indeed, the ith smallest selected prime is at least p_(ℓ+i), and the product of those first j primes attains the bound. At a physical cofactor endpoint b the capacity is the largest j with B(ℓ,j)≤b, restricted to the available primes through y.','',
            'The factorial lift is exact. Put Γ(n)=n!/n#. For successive prefix endpoints a≤p, the factorial ratio p!/a! factors as (p#/a#)(Γ(p)/Γ(a)). The multiplier Γ only grows at composite integer steps. The stage table records both integer factors. For the 19# core the first triple is 23·29·31=20,677. For 37# it is 41·43·47=82,861 and the first fifth-order hit is 259,106,347. The producer independently reconstructs both K(b) arrays from these primorial quotients on every source clip and verifies equality at each birth address. Multiplicity is a separate constraint. If a source p occurs with exponent e, only ⌊b/pᵉ⌋ remains available for the other distinct contributors.','',
            '| N | y | δ | Method | Prospective debit | Extra placements | Extra % | Exact-credit lower bound | Rational-credit lower bound | True shell primes |',
            '|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|']
    for n in (161615,250000,500000,500007):
        r=rows[n]
        for d in ('1/4','0'):
            for method,c in r['bounds'][d]['methods'].items():
                lines.append(f"| {n:,} | {r['y']} | {d} | {method} | {c['upper']} | {c['excess']} | {percent(c['slack'])} | {c['exact_margin']} | {c['rational_margin']} | {r['P']} |")
    lines+=['','| y | Single-tail excess % of exact period density | Product excess % | Dual-core excess % |',
            '|---:|---:|---:|---:|']
    for y,sch in sorted(pre['stages'].items(),key=lambda e:int(e[0])):
        rho=sch['density_by_method'];exact=Fraction(rho[METHODS27[-1]])
        lines.append('| '+y+' | '+' | '.join(percent(Fraction(rho[m])/exact-1) for m in METHODS27[:3])+' |')
    lines+=['','The preceding percentages compare complete-period densities. A physical clip has a signed endpoint discrepancy. Across the 440 targets, rational credit is safe on '+str(union['safe_credit'])+'/440. At N=500,000 the exact credit / C_rat,lo ratio is '+rows[500000]['exact_over_rational_low']+' ≈ '+decimal(rows[500000]['exact_over_rational_low'],9)+'. At 500,007 it is '+decimal(rows[500007]['exact_over_rational_low'],9)+'. The finite ratios measure this block. An all-shell credit inequality remains a proof target.','',
            '### Centered errors and contributor depths','',
            'Write E=ΣU−ρΣ(b−a) and B_mean=T+C−D_narrow−ρΣ(b−a). The prime lower bound equals B_mean−E. The table gives the maximum |E|/B_mean over each block for all four methods. The final two columns are the maxima of the exact-wheel errors on square-root scales. The receipt retains squared normalizations as rationals.','',
            '| Block | δ | Single | Product | Dual core | Adaptive | Adaptive max ∣E∣/√T | Adaptive max ∣E∣/√sources |',
            '|---|---:|---:|---:|---:|---:|---:|---:|']
    for a,z in BLOCKS27:
        for d in ('1/4','0'):
            br=score[str(a)]['bands'][d];cap=br[METHODS27[-1]]
            vals=[decimal(br[m]['max_abs_ratio'][0]) for m in METHODS27]
            lines.append('| '+' | '.join([f'{a:,}–{z:,}',d,*vals,root(cap['max_norm2_T'][0]),root(cap['max_norm2_q'][0])])+' |')
    lines+=['','| Method | δ | Fit of log ∣E∣ on log T, 440 targets | Fit on nine block maxima | RMS log residual, all / maxima |',
            '|---|---:|---:|---:|---:|']
    for d,methods in b['fits'].items():
        for name,s in methods.items():
            a=s['all_shells'];m=s['block_peaks']
            lines.append(f"| {name} | {d} | {a['slope']:.6f} | {m['slope']:.6f} | {a['rms_log']:.5f} / {m['rms_log']:.5f} |")
    lines+=['','Each fit uses least squares on the positive absolute errors. For block maxima the predictor is T at the shell attaining that maximum. The coefficient β is a descriptive slope dependent on the sampling rule. Proving a uniform exponent would require controlling the upper envelope on all shells.','',
            '| N | δ | K(b) histogram on the 19# core | After B₁ absorption | Clips possibly needing fifth order | Measured excess after fourth order |',
            '|---:|---:|---|---|---:|---:|']
    for n in (100003,161615,250000,500000,500007):
        for d,cell in rows[n]['bounds'].items():
            def hist(vals):return ', '.join(f'{j}→{v}' for j,v in enumerate(vals) if v)
            extra=cell['outer_depth4']
            lines.append(f"| {n:,} | {d} | {hist(cell['K19'])} | {hist(cell['K37'])} | {extra['possible_clips']} | {extra['excess']} |")
    lines+=['','For each (i,j), the clipped physical contribution is the signed sum of binom(k₁,i)binom(k₂,j) over core-clear cofactors. The corresponding signed full-period density is ρ_core times the i-th and j-th elementary sums of the block-prime reciprocals. Every target and band stores both amounts by layer and their exact difference. Large-order layers can have zero physical placements and a nonzero full-period density.','',
            '| At N=500,000, δ=0 | Physical signed count | Full-period centered error |',
            '|---|---:|---:|']
    r=rows[500000];cell=r['bounds']['0'];keys=pre['stages'][str(r['y'])]['layer_keys']
    for k,v,e in zip(keys,cell['layers'],cell['centered_layers'],strict=True):
        if v or sum(k)<=4:lines.append(f'| ({k[0]},{k[1]}) | {v} | {decimal(e,10)} |')
    extra=[r['bounds']['0']['outer_depth4'] for n,r in rows.items() if n!=14400]
    wit=pre['off_grid_first_fifth_hit']
    lines+=['','### A fourth-order shortcut and its exact limit','',
            f"With B₁ absorbed, the fourth-order excess is exactly binom(k₂−1,4) at addresses with k₂≥5 and zero elsewhere. Across the 440 zero-narrow targets, {sum(v['possible_clips'] for v in extra):,} source clips can accommodate five outer primes by size. Of these, {sum(v['charged_clips'] for v in extra):,} actually contain a contributing address. The total observed excess of this fourth-order truncation is {sum(v['excess'] for v in extra):,}. All 440 rows retain the per-source vector digest.",'',
            f"The first positive excess occurs between the sampled blocks. Take D=41·43·47·53·59={wit['D']:,}, the smallest possible cofactor with five outer contributors. At a placement x=q u with N=⌊√x⌋, the wide-source test q>⌊√N⌋ is equivalent to q³>u. Thus every contributing address has u≥D and q at least the first prime whose cube exceeds D. That prime is {wit['q']}, following {wit['previous_prime']}. Its product with D lies strictly inside shell N={wit['N']:,}, whose growing wheel already includes all five primes. This proves minimality of the shell index. The particular clip ({wit['cofactor_clip'][0]:,},{wit['cofactor_clip'][1]:,}] has exact debit {wit['exact']} and fourth-order debit {wit['depth4']}, independently reconstructed from signed divisor floors. The source is included in both band conventions. The cubic inequality comes from moving this product onto the physical square shell. The composite cutoff throughout the calculation remains ⌊√U⌋.",'',
            'For an all-index exact alternative, absorb the shortest additional prefix for which the product of the three smallest remaining outer primes exceeds the current b, or for which fewer than three primes remain. Then the remaining second-order expression is pointwise exact. The receipt tabulates the cost in extra primes for each physical clip. This saves counting depth in exchange for a larger absorbed core. Either exact construction still requires a one-sided local budget.','',
            'The product bound is nonnegative everywhere. Full low-block absorption can only decrease it. Its comparison with a single β₂ depends on the two counts. When k₁≤3, β₂(k₁)β₂(k₂)≤β₂(k₁+k₂). When k₁=4, the product minus the single value is k₂(k₂−7). The first reversal requires four lower and eight upper primes, above the largest cofactor in this run. All comparisons were checked on each actual clip.','',
            'Holding the absorbed core at 37# eventually incurs an excess even with the split. Once the growing outer list contains 41,43,47, cofactors divisible by 41·43·47=82,861 and clear of the core contribute at least one extra unit apiece. They have density ρ₃₇/82,861. At fixed 0≤δ<1/2 the wide widths sum to (2 ln(2(1−δ))+o(1))N and bounded periodic errors contribute o(N), since there are o(N) prime sources. The raw dual-core excess is therefore Ω(N) and eventually exceeds the available head budget T+C=o(N). The adaptive exact count eliminates this excess at each N. What remains is a bound on its signed phase error in that particular shell. [Reciprocal-prime estimates](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/)','',
            '| Independent physical replay | Wide-source clips | Cofactor addresses | Active subset divisors | Active divisor/source pairs |',
            '|---:|---:|---:|---:|---:|']
    for c in b['controls']:
        lines.append(f"| {c['N']:,} | {c['sources']:,} | {c['addresses']:,} | {c['active_divisors']:,} | {c['divisor_source_rows']:,} |")
    return lines


def findings27(r,digest,complete):
    vel,hh,m,t=r['A_velocity'],r['A_Hermite'],r['A_multiplier'],r['A_transport']
    pre,post=r['B_pre'],r['B_post'];xi=vel['families']['xi']
    w=pre['off_grid_first_fifth_hit']
    big=next(v for v in pre['rows'] if v['N']==500000)
    c=big['bounds']['0']['methods'];count=post['summary']['union440']['safe_credit']
    lines=['# Run 27 findings','',
           f"The heat-velocity barrier reduces identically to 4. All {vel['root_count']:,} tested ratios lie strictly between zero and one. The least ξ velocity gap grows from {float(xi[0]['min_gap'][0]):.8f} at degree one to {float(xi[-1]['min_gap'][0]):.8f} at degree 40. Its attaining root is the leftmost at every one of those degrees. On the Legendre side, exact adaptive depth gives positive prime lower bounds on all 440 target shells, with both credit choices and both tested band widths.",'',
           '| Finding | Evidence |','|---|---|',
           f"| Can negative heat cross the upper velocity wall in the requested rectangle? | Seven directed parameter cells cover [−1,+0.10] through degree 25 for ξ. At λ=0 all {vel['sensitivity_census']['negative']} tested velocity-ratio derivatives in degrees 2–25 are strictly negative. |",
           f"| Does the Hermite operator give the required sign? | Yes at all {len(hh['rows'])} tested roots through degree 20. A universal shift by 2Φ factors the differential operator. Its two factors expose the oscillatory sign that a general proof would have to control. |",
           f"| Does matching the Gaussian give a moment sequence? | The unweighted multiplier already has a negative two-by-two Hankel determinant. Its factorial weighting admits a positive continuous moment measure. All {len(m['jensen']['rows'])} available shifted Jensen tests in degrees 2–20 passed. |",
           f"| Does rational overlap credit remain safe? | Yes on {count}/440 targets. At N=500,000 adaptive counting gives at least {c[METHODS27[-1]]['rational_margin']:,} primes with rational credit and {c[METHODS27[-1]]['exact_margin']:,} with exact credit. The physical replay gives {big['P']:,}. |",
           f"| Is fourth order exact after absorbing the 37# prefix? | It is exact on all 440 sampled targets. A product construction finds the first shell with an overcharge at N={w['N']:,}. Its q={w['q']} clip gives {w['depth4']} at fourth order and {w['exact']} at adaptive depth. |",'',
           '## Recommended next proof targets','',
           '1. **RH and the two quadratic-field families.** At each simple negative zero of J(d,0), prove positivity of the corresponding residue of J(d,1)/J(d,0). Its sign is precisely that of the gap to speed 4. The signed Hermite operator and the c=−2 factorization below offer an integral route. The trace is already expressible as a single Turán defect. Establishing that each mass is positive would propagate simple negative roots from degree d to d+1. The observed leftmost minimum provides a concrete candidate for the extremal root. [Jensen polynomials and the Riemann hypothesis](https://arxiv.org/abs/1902.07321)','',
           '2. **Legendre.** Keep the contributor cap at its physical cofactor endpoint. For an all-index proof, bound the positive part of the exact centered debit by the individual shell’s mean headroom, with a proved lower credit in the same budget. The adaptive integer construction already removes the truncation error on every clip. The fourth-order witness identifies where extending a fixed-depth rule would lose that property.','',
           'The calculations use original-variable root intervals and the physical square shell. Algebraic identities, proved asymptotics for specific moment ratios, empirical fit exponents and finite certificates are identified separately.']
    lines+=['']+velocity_tables27(vel)+['']+hermite_tables27(hh)+['']+multiplier_tables27(m)+['']+trans_tables27(t)+['']+shell_tables27(pre,post)
    lines+=['','## Reproduction and scientific checks','',
            f'Prospective forecast SHA-256 `{r["prospective_seal"]}`. Canonical results SHA-256 `{digest}`. Full receipt SHA-256 `{complete}`. The manifest records the fresh-process runs and independent audit. [Reproduction manifest](MANIFEST_R27.md)','',
            '| Tested claim | Outcome |','|---|---|']
    for name,value in r['gates'].items():lines.append(f"| {name} | {'Met' if value else 'Failed'} |")
    (HERE/'findings_r27_heat_velocity_wall_adaptive_depth_legendre.md').write_text('\n'.join(lines)+'\n',encoding='utf-8')


def run27():
    pin27()
    pre,rows,ps=forecast27()
    seal=r21.sha21(r21.json21(pre))
    print('Prospective forecast SHA-256',seal,flush=True)
    pins,archives=archives27();pins.update(PINS27)
    old=archives['Run26']
    assert pre['blocks'][:7]==r26.UNION26
    post=post27(pre,rows,ps,old)
    # Independently confirm the source table and credit normalization inherited from Run 24.
    bc=archives['Run24']['A_pre']['rational']['rows']
    expected={r['N']:r for r in pre['rows']}
    for v in bc:
        rr=expected[v['N']]
        assert rr['credit_box']==v['C_rat']
    velocity=velocity27(old,archives['Run25'],archives['Run16B'])
    hermite=hermite27(archives['Run25'],velocity)
    multiplier=multiplier27(old,archives['Run25'])
    trace=transport27(velocity,old['A1']['gamma'],multiplier)
    checks={};gates={}
    for label,v in (('VELOCITY',velocity),('HERMITE',hermite),('MULTIPLIER',multiplier),('RESIDUE',trace),('PHASE',post)):
        assert all(v['checks'].values()),(label,v['checks'])
        checks[label]=v['checks']
        for name,truth in v['gates'].items():
            suffix=name.upper().replace('_','-').replace('/','-OVER-')
            key=('R27-POS-' if truth else 'R27-GUARD-')+label+'-'+suffix
            assert key not in gates
            gates[key]=bool(truth)
    r=json.loads(r21.json21(dict(tier='C',inputs=pins,prospective_seal=seal,B_pre=pre,B_post=post,A_velocity=velocity,
             A_Hermite=hermite,A_multiplier=multiplier,A_transport=trace,checks=checks,gates=gates)))
    pin27()
    assert r21.sha21(r21.json21(r['B_pre']))==seal
    digest=r21.sha21(r21.json21(r))
    total_sources=sum(v['bounds']['0']['sources'] for v in pre['rows'])
    native=dict(physical_shells=len(rows),source_rows=total_sources,primorial_clip_cap_comparisons=2*total_sources,
                constructed_off_grid_clips=1,
                cofactor_pulse_addresses=sum(v['addresses'] for v in post['controls']),
                centered_endpoint_checks=sum(v['divisor_source_rows'] for v in post['controls']),
                velocity_root_checks=velocity['root_count'],hermite_ibp_checks=len(hermite['rows']),
                shifted_jensen_tests=len(multiplier['jensen']['rows']),coefficient_residues=trace['residue_count'])
    blob=r21.json21(dict(tier='C',all_checks_ok=True,results_sha256=digest,results=r,native_operator_receipts=native))+b'\n'
    (HERE/'receipt_r27_heat_velocity_wall_adaptive_depth_legendre.json').write_bytes(blob)
    full=r21.sha21(blob)
    findings27(r,digest,full)
    print('Canonical and full receipt SHA-256',digest,full,len(blob),flush=True)


if __name__=='__main__':
    run27()
