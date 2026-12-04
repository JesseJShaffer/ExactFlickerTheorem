"""Run 26. Shift-zero Jensen signs and growing-primorial physical shell counts."""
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
previous, = (ROOT / 'research').glob('Run25_RH_GRH*/probe*.py')
spec = importlib.util.spec_from_file_location('run25', previous)
r25 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r25)
r24, r23, r22, r21, r20, r19, r18 = r25.r24, r25.r23, r25.r22, r25.r21, r25.r20, r25.r19, r25.r18
b_pulse_z = r25.b_pulse_z
GRID = r24.GRID

_CB26=244
_CQ26=1<<_CB26
_CS26=1<<858


def crit_heat_raw26(count=124):
    """Earlier theta expansion with a positive real full-line trapezoid at zero heat."""
    from decimal import Context,ROUND_FLOOR,ROUND_CEILING
    with localcontext() as context:
        context.prec=246
        lo=Context(prec=238,rounding=ROUND_FLOOR);hi=Context(prec=238,rounding=ROUND_CEILING)
        K=384
        def prod(a,b):return lo.multiply(a[0],b[0]),hi.multiply(a[1],b[1])
        def exp(a,b):return lo.next_minus(lo.exp(a)),hi.next_plus(hi.exp(b))
        pi=r25.real_pi25(lo,hi)
        # The step 1/(2K) is not a terminating decimal; bracket it before taking exp.
        step=exp(lo.divide(1,2*K),hi.divide(1,2*K));unit=(Decimal(1),Decimal(1))
        ll=[Decimal(0)]*(count+1);hh=ll.copy()
        for t in range(4*K+1):
            eu=prod(unit,unit)
            a,b=prod(pi,prod(eu,eu))
            if a>=1100:break
            term=exp(b.copy_negate(),a.copy_negate())
            t2=prod(term,term);step_m=prod(t2,term)
            left=right=Decimal(0)
            for m in range(1,21):
                v=lo.multiply(a,m*m);w=hi.multiply(b,m*m)
                if v>=1100:break
                left=lo.add(left,lo.multiply(term[0],lo.multiply(v,lo.subtract(lo.multiply(4,v),6))))
                right=hi.add(right,hi.multiply(term[1],hi.multiply(w,hi.subtract(hi.multiply(4,w),6))))
                term=prod(term,step_m);step_m=prod(step_m,t2)
            left,right=prod(unit,(left,right))
            if t:left,right=prod((left,right),(2,2))
            uu=(lo.divide(t*t,K*K),hi.divide(t*t,K*K))
            for j in range(count+1):
                ll[j]=lo.add(ll[j],left);hh[j]=hi.add(hh[j],right)
                left,right=prod((left,right),uu)
            unit=prod(unit,step)
        tol=Decimal('1e-225')
        return [(lo.subtract(lo.divide(a,K),tol),hi.add(hi.divide(b,K),tol)) for a,b in zip(ll,hh)]


def crit_heat_gamma26(raw,c,degree):
    """Signed Taylor integration; the next zero-heat term bounds the negative-heat remainder."""
    from decimal import Context,ROUND_FLOOR,ROUND_CEILING
    assert c<=0
    c=abs(Fraction(c));lo=Context(prec=224,rounding=ROUND_FLOOR);hi=Context(prec=224,rounding=ROUND_CEILING)
    tlo=lo.divide(c.numerator,c.denominator);thi=hi.divide(c.numerator,c.denominator)
    order=min(82,len(raw)-degree-2)
    ws=[(Decimal(1),Decimal(1))]
    for j in range(1,order+2):
        a,b=ws[-1]
        ws.append((lo.divide(lo.multiply(a,tlo),j),hi.divide(hi.multiply(b,thi),j)))
    out=[]
    for i in range(degree+1):
        l=h=Decimal(0)
        for j,(a,b) in enumerate(ws[:-1]):
            v,w=raw[i+j]
            if j%2:
                l=lo.subtract(l,hi.multiply(b,w));h=hi.subtract(h,lo.multiply(a,v))
            else:
                l=lo.add(l,lo.multiply(a,v));h=hi.add(h,hi.multiply(b,w))
        rem=hi.multiply(ws[-1][1],raw[i+order+1][1])
        if (order+1)%2:l=lo.subtract(l,rem)
        else:h=hi.add(h,rem)
        num=math.factorial(i);den=math.factorial(2*i)
        assert l>0
        out.append([str(lo.divide(lo.multiply(l,num),den)),str(hi.divide(hi.multiply(h,num),den))])
    return out


def crit_format26(l,h):
    from decimal import Context,ROUND_FLOOR,ROUND_CEILING
    lo=Context(prec=47,rounding=ROUND_FLOOR);hi=Context(prec=47,rounding=ROUND_CEILING)
    return [str(lo.divide(l.numerator,l.denominator)),str(hi.divide(h.numerator,h.denominator))]


def crit_co26(gamma,d,shift):
    out=[]
    for j in range(d+1):
        f=math.comb(d,j)*_CS26
        a,b=gamma[j+shift];out.append((math.floor(a*f),math.ceil(b*f)))
    assert all(a>0 for a,b in out)
    return out


def crit_eval26(co,x,h=None):
    if h is None:h=x
    l,u=co[-1]
    for a,b in co[-2::-1]:
        if x==h:
            v,w=(u*x,l*x) if x<0 else (l*x,u*x)
        else:
            t=(l*x,l*h,u*x,u*h);v=min(t);w=max(t)
        l=a+(v>>_CB26);u=b-((-w)>>_CB26)
    return l,u


def crit_roots26(co,previous):
    Q=_CQ26;B=_CB26;d=len(co)-1
    mid=[(a+b)//2 for a,b in co];der=[j*c for j,c in enumerate(mid) if j]
    def val(c,x):
        f=c[-1]
        for v in c[-2::-1]:f=v+((f*x)>>B)
        return f
    left=-Q*(2+max((a+b-1)//b for a,b in zip(mid,mid[1:])))
    edges=[left]+[(a+b)//2 for a,b in previous]+[0]
    signs=[val(mid,x)>0 for x in edges]
    assert len(edges)==d+1 and all(a!=b for a,b in zip(signs,signs[1:]))
    roots=[]
    for l,h,sg in zip(edges,edges[1:],signs):
        x=(l+h)//2
        for step in range(420):
            v=val(mid,x)
            if (v>0)==sg:l=x
            else:h=x
            slope=val(der,x)
            y=x-v*Q//slope if slope else (l+h)//2
            if (abs(y-x)<=2 and step>=3) or h-l<=4:
                center=x if h-l>4 else (l+h)//2
                pad=8
                while pad<(1<<60):
                    vl=crit_eval26(co,center-pad);vr=crit_eval26(co,center+pad)
                    if (vl[0]>0 and vr[1]<0) or (vr[0]>0 and vl[1]<0):break
                    pad+=pad
                else:raise ArithmeticError('inconclusive root sign')
                roots.append((center-pad,center+pad));break
            x=y if step>3 and l<y<h else (l+h)//2
        else:raise ArithmeticError('root contraction')
    assert all(a<b<0 for a,b in roots) and all(v[1]<w[0] for v,w in zip(roots,roots[1:]))
    return roots


def critical_degree26(g,d,old_s,old_r):
    Q=_CQ26;S=_CS26
    co=crit_co26(g,d,0)
    s=crit_roots26(co,old_s);r=crit_roots26(crit_co26(g,d,1),old_r)
    der=[(j*a,j*b) for j,(a,b) in enumerate(co) if j]
    vals=[];term=[];slope=[];eta=[];vv=[];mm=[];shift1=None
    for i,((a,b),(u,w)) in enumerate(zip(r,s)):
        assert b<u and (i==0 or s[i-1][1]<a)
        l,h=crit_eval26(co,a,b)
        if (d-i)%2:l,h=-h,-l
        assert 0<l<=h
        vv.append((l,h));vals.append(crit_format26(Fraction(l,S),Fraction(h,S)))
        pl=ph=Q;maxl=maxh=0
        for c1,c2 in co:
            maxl=max(maxl,(c1*pl)>>_CB26);maxh=max(maxh,-((-c2*ph)>>_CB26))
            pl=(pl*(-b))>>_CB26;ph=-((ph*a)>>_CB26)
        M=(Fraction(l,maxh),Fraction(h,maxl));mm.append(M);term.append(crit_format26(*M))
        dl,dh=crit_eval26(der,a,b);assert dl*dh>0
        al=min(abs(dl),abs(dh));ah=max(abs(dl),abs(dh))
        gl=u-b;gh=w-a
        if i:
            p,t=s[i-1]
            gl=min(gl,a-t);gh=min(gh,b-p)
            q1=Fraction(a-t,w-p);q2=Fraction(b-p,u-t)
            assert 0<q1<=q2<1
            eta.append(crit_format26(q1,q2))
        else:
            eta.append(None)
            if d>1:
                shift1=crit_format26(Fraction(u-b,s[1][1]-u),Fraction(w-a,s[1][0]-w))
        slope.append(crit_format26(Fraction(l*Q,ah*gh),Fraction(h*Q,al*gl)))
    idx=min(range(d),key=lambda i:mm[i][1]);vi=min(range(d),key=lambda i:vv[i][1])
    assert all(i==idx or mm[idx][1]<mm[i][0] for i in range(d))
    assert all(i==vi or vv[vi][1]<vv[i][0] for i in range(d))
    def txt(v):return [[str(Fraction(a,Q)),str(Fraction(b,Q))] for a,b in v]
    row=dict(d=d,kstar=idx+1,min_v_k=vi+1,min_mu=term[idx],min_v=vals[vi],
             r=txt(r),s=txt(s),values=vals,muterm=term,muslope=slope,eta=eta,leftmost_shift_ratio=shift1)
    return s,r,row


def critical_ladder26(data,top):
    gamma=[tuple(map(Fraction,v)) for v in data];s=[];r=[];out=[]
    for d in range(1,top+1):
        s,r,row=critical_degree26(gamma,d,s,r);out.append(row)
    return out

def critical_continuum26(raw,bank,ladders):
    # Fixed sign witnesses for J(21,0), with signed Taylor expansions in lambda.
    top=21;order=12;out=[]
    param=sorted(bank);right=[tuple(map(Fraction,v)) for v in bank[max(param)]]
    def certificate(c,left_end,right_end,nodes,gam):
        radius=max(right_end-c,c-left_end);step=Fraction(1);T=[]
        for h in range(order+2):
            source=right if h==order+1 else gam
            co=[]
            for j in range(top+1):
                v,w=source[j+h]
                fac=Fraction(math.comb(top,j)*math.prod(4*i+2 for i in range(j,j+h)),math.factorial(h))
                co.append((math.floor(_CS26*fac*v),math.ceil(_CS26*fac*w)))
            T.append(co)
        proof=[]
        for i,(a,b) in enumerate(nodes):
            x=math.floor(_CQ26*(Fraction(a)+Fraction(b))/2)
            vl,vh=crit_eval26(T[0],x)
            sign=1 if i%2==0 else -1
            unit=vl if sign>0 else -vh
            debit=Fraction(0);step=Fraction(1)
            for h in range(1,order+1):
                step*=radius;l,u=crit_eval26(T[h],x)
                debit+=max(abs(l),abs(u))*step
            step*=radius
            debit+=crit_eval26(T[-1],-x)[1]*step
            margin=Fraction(unit,_CS26)-debit/_CS26
            proof.append([str(Fraction(x,_CQ26)),sign,crit_format26(margin,margin)[0]])
        return proof
    def cover(c,l,h,depth,rows,vals):
        proofs=certificate(c,l,h,rows[-1]['r'],[tuple(map(Fraction,y)) for y in vals])
        if all(Decimal(x[2])>0 for x in proofs) or depth==5:
            out.append(dict(center=str(c),left=str(l),right=str(h),nodes=proofs,
                            all_positive=all(Decimal(x[2])>0 for x in proofs)));return
        m=(l+h)/2
        for a,b in ((l,m),(m,h)):
            center=(a+b)/2
            if center<=0:
                vals2=crit_heat_gamma26(raw,center,34)
                rows2=critical_ladder26(vals2,20)
                cover(center,a,b,depth+1,rows2,vals2)
            else:
                # Positive side has the Run 25 endpoint polynomial and a smaller single-sided radius.
                center=h
                if center not in bank:
                    out.append(dict(center=str(c),left=str(a),right=str(b),nodes=proofs,all_positive=False));continue
                cover(center,a,b,depth+1,ladders[center],bank[center])
    for j,c in enumerate(param):
        l=c if j==0 else (param[j-1]+c)/2
        h=c if j==len(param)-1 else (c+param[j+1])/2
        cover(c,l,h,0,ladders[c],bank[c])
    out.sort(key=lambda v:Fraction(v['left']))
    assert all(x['right']==y['left'] for x,y in zip(out,out[1:]))
    return dict(top_degree=top,taylor_order=order,cells=out,all=all(v['all_positive'] for v in out),
                interval=[str(param[0]),str(param[-1])])


def crit_decay26(rows):
    d=np.array([r['d'] for r in rows if r['d']>=2],float)
    y=np.array([math.log(float(r['min_mu'][0])) for r in rows if r['d']>=2])
    fits={}
    for key,axis in [('algebraic',np.log(d)),('exponential',d),('stretched',np.sqrt(d))]:
        pts=np.column_stack((np.ones(len(d)),axis))
        co=np.linalg.lstsq(pts,y,rcond=None)[0];err=y-pts@co
        fits[key]=dict(intercept=float(co[0]),coefficient=float(co[1]),
                       rms=float(np.sqrt(np.mean(err*err))),max_abs=float(np.max(np.abs(err))))
    return dict(models=fits,best=min(fits,key=lambda k:fits[k]['rms']),degree_range=[2,int(d[-1])])


def crit_replay26(data,rows):
    from decimal import Context,ROUND_FLOOR,ROUND_CEILING
    lo=Context(prec=158,rounding=ROUND_FLOOR);hi=Context(prec=158,rounding=ROUND_CEILING)
    def decimal(ctx,value):
        return ctx.divide(value.numerator,value.denominator)
    moments=[tuple(map(Fraction,v)) for v in data]
    replays=0
    for row in rows:
        d=row['d']
        for shift,key in ((0,'s'),(1,'r')):
            co=[(decimal(lo,moments[j+shift][0]*math.comb(d,j)),
                 decimal(hi,moments[j+shift][1]*math.comb(d,j))) for j in range(d+1)]
            for a,b in row[key]:
                signs=[]
                for f in map(Fraction,(a,b)):
                    # Fixed rational point as a narrow decimal interval, using the sign of
                    # its successive monomials instead of the isolator's interval Horner.
                    yl=decimal(lo,-f);yh=decimal(hi,-f);ml=mh=Decimal(1)
                    l=h=Decimal(0)
                    for j,(cl,ch) in enumerate(co):
                        if j%2:l=lo.subtract(l,hi.multiply(ch,mh));h=hi.subtract(h,lo.multiply(cl,ml))
                        else:l=lo.add(l,lo.multiply(cl,ml));h=hi.add(h,hi.multiply(ch,mh))
                        ml=lo.multiply(ml,yl);mh=hi.multiply(mh,yh)
                    assert l>0 or h<0
                    signs.append(l>0)
                assert signs[0]!=signs[1]
                replays+=1
    return replays


def crit26(old16,old25):
    real=old25['A2']
    gamma={'xi':real['extra_xi']}
    digest=hashlib.sha256(r21.json21(gamma['xi'])).hexdigest()
    assert digest=='fe7517a03e78fb3ff5dbb045d34ac7c1950762ac7730b9e9e785a758c1b10b76'
    for f in old16['A']['families']:
        if f['family']=='xi':continue
        raw=f['true_moment_certificate']['raw_even_moment_intervals']
        gamma[f['family']]=[[str(Fraction(v)*Fraction(math.factorial(j),math.factorial(2*j))) for v in iv]
                              for j,iv in enumerate(raw[:18])]
    families={}
    for label,g in gamma.items():
        rows=critical_ladder26(g,30 if label=='xi' else 16)
        families[label]=dict(degrees=rows,critical_values=sum(r['d'] for r in rows),fits=crit_decay26(rows),
                             independent_monomial_bracket_replays=crit_replay26(g,rows))
    raw=crit_heat_raw26()
    fresh=crit_heat_gamma26(raw,0,50)
    def meets(a,b):return max(Fraction(a[0]),Fraction(b[0]))<=min(Fraction(a[1]),Fraction(b[1]))
    assert all(meets(v,w) for v,w in zip(fresh,gamma['xi']))
    source=real['extra_heat']
    params=[('-0.50',None),('-0.30',None),('-0.20',None),('-0.15',None),('-0.10','-0.10'),
            ('-0.05','-0.05'),('0','0'),('0.05','0.05')]
    bank={};ladders={};heat={}
    for label,prior in params:
        c=Fraction(label)
        g=crit_heat_gamma26(raw,c,34) if c<=0 else source[prior]
        if prior is not None:assert all(meets(u,v) for u,v in zip(g,source[prior]))
        bank[c]=g
        rows=families['xi']['degrees'][:20] if c==0 else critical_ladder26(g,20)
        ladders[c]=rows
        fields=('d','kstar','min_v_k','min_v','min_mu')
        measured=[]
        for row,ref in zip(rows[1:],families['xi']['degrees'][1:20],strict=True):
            cell={k:row[k] for k in fields}
            ratios=[]
            for v,base in zip(row['values'],ref['values'],strict=True):
                l,h=map(Fraction,v);a,b=map(Fraction,base)
                ratios.append(crit_format26(l/b,h/a) if c else ['1','1'])
            best=min(map(lambda pair:Fraction(pair[1]),ratios))
            cell['raw_values']=row['values']
            cell['relative_to_zero_by_k']=ratios
            cell['least_relative_k']=[i+1 for i,v in enumerate(ratios) if Fraction(v[0])<=best]
            measured.append(cell)
        heat[label]={'degrees':measured,'gamma':g,'strictly_positive':True}
    continuum=critical_continuum26(raw,bank,ladders)
    count=sum(f['critical_values'] for f in families.values())
    assert count==737
    return dict(gamma=gamma,families=families,heat=heat,continuum=continuum,
                root_denominator=_CQ26,coefficient_denominator=_CS26,archived_gamma_sha256=digest,
                checks={'all_737_critical_points':count==737,'bank_matches_sealed':True,'pointwise_signed_bounds':True,
                        'independent_root_replays':sum(f['independent_monomial_bracket_replays'] for f in families.values())==1474},
                gates={'all_737_strict':count==737,'all_sampled_heat_strict':all(v['strictly_positive'] for v in heat.values()),
                       'heat_degree_20_continuum':continuum['all']},
                method='Negative dyadic x endpoints are checked by outward integer Horner on the original coefficient boxes. Previous-degree roots seed the next search. Degree many disjoint sign brackets certify completeness and simplicity independently of the seeds. At r the critical value and derivative are interval Horner evaluations; term envelopes, nearest gaps and ratios are enclosed outwards. At k=1 the sole available gap is s1−r1. Eta begins at k=2; the leftmost spacing ratio needs d≥2. Exponential, stretched-exponential and algebraic fits describe the stated finite d range.',
                heat_method='A fresh zero-heat positive real theta sum at h=1/384 on [0,4] encloses raw even moments through index 124. The Run 25 strip argument at width 1/2 has integral below 1e175 after replacing the polynomial envelope by max(1,(x+1/2) to order 248). Beyond x=4 its logarithmic derivative is below −1. Omitted t≥1100 contribute below 1e-270 since x≤4. Combined quadrature allowance is 1e-225. For c≤0 Taylor expansion of exp(cu²) about zero has alternating signed remainder bounded by the next zero-heat monomial even when its first terms increase. Original moment normalization is applied after integration. At nonnegative comparison endpoints the sealed positive-heat table dominates all remainder derivatives. For each continuum cell the certificate holds at fixed x nodes. The degree-21 signs alternate there, with the exterior signs supplied by its leading and constant terms. Repeated ordinary differentiation and differentiation of the reciprocal polynomial give the lower-degree and shifted rows.')


def crit_tables26(a):
    lines=['## A1. Shift-zero critical values','',a['method'],'',a['heat_method'],'',
           '| Family | d | Bottleneck k | Minimum term amplitude | Minimum signed value at k | Leftmost spacing ratio |',
           '|---|---:|---:|---:|---|---:|']
    def fmt(iv):return '—' if iv is None else f'{float(iv[0]):.9g}'
    for name,f in a['families'].items():
        for r in f['degrees']:
            lines.append(f"| {name} | {r['d']} | {r['kstar']} | {fmt(r['min_mu'])} | {fmt(r['min_v'])} at {r['min_v_k']} | {fmt(r['leftmost_shift_ratio'])} |")
    lines+=['','| Family | Model | Fitted coefficient | RMS log error |','|---|---|---:|---:|']
    for name,f in a['families'].items():
        for key,x in f['fits']['models'].items():lines.append(f"| {name} | {key} | {x['coefficient']:.9g} | {x['rms']:.9g} |")
    lines+=['','The following table gives lower endpoints rounded for display. All exact dyadic root intervals and directed value bounds are in the receipt. The first critical point uses the right-hand gap alone for slope normalization.','',
            '| Family | d | k | r | s | Signed value | Term amplitude | Slope amplitude | Internal position |',
            '|---|---:|---:|---:|---:|---:|---:|---:|---:|']
    for name,f in a['families'].items():
        for row in f['degrees']:
            for i in range(row['d']):
                rv,sv=[float(Fraction(row[k][i][0])) for k in ('r','s')]
                lines.append(f"| {name} | {row['d']} | {i+1} | {rv:.9g} | {sv:.9g} | {fmt(row['values'][i])} | {fmt(row['muterm'][i])} | {fmt(row['muslope'][i])} | {fmt(row['eta'][i])} |")
    lines+=['','| λ | d | Minimum signed value | Attaining k | Minimum term amplitude | Attaining k |',
            '|---|---:|---:|---:|---:|---:|']
    for label,h in a['heat'].items():
        for r in h['degrees']:
            lines.append(f"| {label} | {r['d']} | {fmt(r['min_v'])} | {r['min_v_k']} | {fmt(r['min_mu'])} | {r['kstar']} |")
    lines+=['','The receipt retains both original-variable root intervals and the two amplitude normalizations for every critical point, the internal interlacing ratios, and the fixed-node sign certificates over the parameter cells. The complete-continuum result through degree 20 is '+str(a['continuum']['all'])+'.']
    return lines


# A2_INSERT
class _HermiteQuadrature26:
    """Real dyadic quadrature; moment defects certify the rule without trusting the generated nodes."""
    def __init__(self):
        from decimal import Context, ROUND_FLOOR, ROUND_CEILING
        import mpmath as mp
        Q=self.Q=1<<384
        self.lo=Context(prec=132,rounding=ROUND_FLOOR);self.hi=Context(prec=132,rounding=ROUND_CEILING)
        self.pi=[math.floor(Fraction(v)*Q) if i==0 else math.ceil(Fraction(v)*Q) for i,v in enumerate(r25.real_pi25(self.lo,self.hi))]
        self.cells={};self.order=40
        with mp.workdps(140):
            pts=[]
            for initial in np.polynomial.legendre.leggauss(self.order)[0]:
                x=mp.mpf(float(initial))
                for _ in range(5):
                    p,q=mp.mpf(1),x
                    for j in range(2,self.order+1):p,q=q,((2*j-1)*x*q-(j-1)*p)/j
                    deriv=self.order*(p-x*q)/(1-x*x)
                    x-=q/deriv
                w=2/((1-x*x)*deriv*deriv)
                pts.append((int(mp.nint(x*Q)),int(mp.nint(w*Q))))
        self.pts=pts
        nums=[1]*len(pts);den=Q;err=Fraction()
        for k in range(2*self.order):
            value=Fraction(sum(w*e for (x,w),e in zip(pts,nums)),den)
            err=max(err,abs(value-Fraction(1+(-1 if k%2 else 1),k+1)))
            nums=[e*x for e,(x,w) in zip(nums,pts)];den*=Q
        assert all(-Q<x<Q and w>0 for x,w in pts) and err<Fraction(1,1<<350)
        self.defect=math.ceil(err*(1<<384))

    def mul(self,v,w):
        Q=self.Q;a,b=v;c,d=w
        if a>=0 and c>=0:return a*c//Q,-(-b*d//Q)
        if c>=0:return (a*d if a<0 else a*c)//Q,-(-(b*d if b>0 else b*c)//Q)
        g=(a*c,a*d,b*c,b*d)
        return min(g)//Q,-(-max(g)//Q)

    def exp(self,v):
        Q=self.Q;lo=self.lo;hi=self.hi
        a=lo.divide(v[0],Q);b=hi.divide(v[1],Q)
        return math.floor(lo.multiply(lo.next_minus(lo.exp(a)),Q)),-math.floor(-Fraction(hi.multiply(hi.next_plus(hi.exp(b)),Q)))

    def density(self,u,tag):
        Q=self.Q
        if tag=='DE':
            ex=self.exp(u); reciprocal=(Q*Q//ex[1],-(-Q*Q//ex[0]))
            return self.exp((-(ex[1]+reciprocal[1]+1)//2,-(ex[0]+reciprocal[0])//2+1))
        half=self.exp((u[0]//2,-(-u[1]//2)))
        h2=self.mul(half,half);arg=self.mul(self.pi,self.mul(h2,h2));a,b=arg
        if a>=500*Q:return (0,1)
        el=self.exp((-b,-a));sq=self.mul(el,el);step=self.mul(el,sq);one=el;ll=hh=0;m=1
        while m*m*a<500*Q:
            z=(m*m*a,m*m*b)
            poly=self.mul(z,(4*z[0]-6*Q,4*z[1]-6*Q))
            l,h=self.mul(poly,one);ll+=l;hh+=h
            one=self.mul(one,step);step=self.mul(step,sq);m+=1
        l,h=self.mul(half,(ll,hh))
        return l,h+1

    def cell(self,a,b,tag='xi'):
        Q=self.Q;key=a,b,tag
        if key not in self.cells:
            result=[]
            for x,w in self.pts:
                num=2*Q*a+(b-a)*(Q+x)
                u=(num//(2*Q),-(-num//(2*Q)))
                mass=self.density(u,tag)
                wt=(w*(b-a)//(2*Q),-(-w*(b-a)//(2*Q)))
                result.append((u,self.mul(wt,mass)))
            self.cells[key]=result
        return self.cells[key]

    def panels(self,a,b):
        step=self.Q//32
        while a<b:
            t=min(b,(a//step+1)*step)
            yield a,t
            a=t

    def integral(self,d,s,a,b,odd=False):
        Q=self.Q;k=2*d+int(odd);slo,shi=s
        # On radius-1/4 disks about [0,3], |Phi|<10^6. The Hermite
        # recurrence with absolute coefficients majorizes the other factor.
        X=-(-13*shi//(4*Q));m0,m=1,X
        for j in range(1,k):m0,m=m,X*m+2*j*m0
        M=1000000*m*(4 if odd else 1);assert slo>=Q
        ll=hh=0
        for a0,b0 in self.panels(a,b):
            for u,wt in self.cell(a0,b0):
                v=self.mul(s,u);f=(Q,Q);h=v
                for j in range(1,k):
                    z=self.mul(v,h)
                    f,h=h,(z[0]-2*j*f[1],z[1]-2*j*f[0])
                if odd:h=self.mul(h,(u[0]*Q//shi,-(-u[1]*Q//slo)))
                l,r=self.mul(wt,h);ll+=l;hh+=r
        # Half-width/radius <= 1/16; the degree-79 Taylor polynomial
        # has certified quadrature defects < 2^-350. Positive weights
        # of mass <3 bound the remaining geometric series by 2^-317.
        err=-(-M*(b-a)//(1<<317))
        return [ll-err,hh+err],M

    def de_moments(self):
        Q=self.Q;N=46;tot=[[0,0] for _ in range(N)]
        for a,b in self.panels(0,7*Q):
            for u,wt in self.cell(a,b,'DE'):
                u2=self.mul(u,u)
                for z in tot:
                    z[0]+=wt[0];z[1]+=wt[1]
                    wt=self.mul(wt,u2)
        bound=tail=1
        for z in tot:
            err=-(-7*Q*bound//(1<<317));high=-(-Q*tail//(1<<710))
            z[0]-=err;z[1]+=err+high
            assert z[0]>0
            bound*=64;tail*=49
        return tot


def _i26_nodal_roots(d):
    bits=260;D=1<<bits
    def sign(x):
        a,b=1,2*x;d2=D*D
        for j in range(1,2*d):a,b=b,2*x*b-2*j*d2*a
        return (b>0)-(b<0)
    out=[]
    for v in np.polynomial.hermite.hermgauss(2*d)[0][d:]:
        mid=int(float(v)*D);rad=1<<(bits-38)
        l,h=mid-rad,mid+rad;sg=sign(l)
        assert sg*sign(h)<0
        while h-l>1:
            b=(l+h)//2;sn=sign(b)
            if sn==sg:l=b
            else:h=b
        out.append([l,h])
    assert all(x[1]<y[0] for x,y in zip(out,out[1:]))
    return out,D


def _i26_scale(v,f):
    a,b=Fraction(v[0])*f,Fraction(v[1])*f
    return min(a,b),max(a,b)


def _i26_out(v,precision=40):
    from decimal import Context,ROUND_FLOOR,ROUND_CEILING
    c=[Context(prec=precision,rounding=r) for r in (ROUND_FLOOR,ROUND_CEILING)]
    return [str(ct.divide(i.numerator,i.denominator)) for ct,i in zip(c,map(Fraction,v))]


def _i26_coeff_check(d):
    a=[1];h=[0,2]
    for j in range(1,2*d+1):
        hh=[0]+[2*v for v in h]
        for k,v in enumerate(a):hh[k]-=2*j*v
        a,h=h,hh
    for shift,coef in enumerate((a,h)):
        scale=Fraction(math.factorial(d)*(-1 if d%2 else 1)*(2 if not shift else 1),math.factorial(2*d+shift))
        for j in range(d+1):
            lhs=scale*Fraction(coef[2*j+shift],1<<(2*j+shift))
            rhs=Fraction(2*math.comb(d,j)*math.factorial(j+shift)*(-1 if j%2 else 1),math.factorial(2*j+2*shift))
            assert lhs==rhs


def _i26_polynomial(gamma,d,n,x):
    l=h=Fraction()
    for j in reversed(range(d+1)):
        va,vb=map(Fraction,gamma[j+n]);c=math.comb(d,j)
        l,h=h*x+c*va,l*x+c*vb
    return l,h


def _i26_lobes(quad,row,k,ys,D):
    Q=quad.Q;d=row['d'];rlo,rhi=map(Fraction,row['r'][k-1])
    slo=math.isqrt(math.floor(-rhi*Q*Q));shi=math.isqrt(math.floor(-rlo*Q*Q))+1
    assert slo>=Q and slo<=shi
    s=(slo,shi);cut=3*Q
    nodes=[[0,0]]+[[2*y0*Q*Q//(D*shi),-(-2*y1*Q*Q//(D*slo))] for y0,y1 in ys]
    clipped=[[min(l,cut),min(h,cut)] for l,h in nodes]+[[cut,cut]]
    allbands=[];numerator=2*math.factorial(d)*(-1 if d%2 else 1)
    norm=Fraction(numerator,math.factorial(2*d))
    for j,(X,Y) in enumerate(zip(clipped,clipped[1:])):
        a=sum(X)//2;b=sum(Y)//2
        val,M=quad.integral(d,s,a,b)
        # True internal endpoints are zeros, so moving a clipped root costs
        # at most sup|f'| times the squared address error. Cauchy gives 4M.
        # If a node box straddles 3, the local derivative bound also holds
        # in a neighborhood of that true root (use a disk of radius 1/8).
        # If a moving endpoint straddles the truncation, use its full original
        # bracket. The clipped width alone need not cover the distance to the zero.
        left_width=nodes[j][1]-nodes[j][0] if X[0]<cut else 0
        right_width=nodes[j+1][1]-nodes[j+1][0] if j<d and Y[0]<cut else 0
        E=-(-8*M*(left_width*left_width+right_width*right_width)//Q)
        if j==d or nodes[min(j+1,d)][1]>=cut:
            E+=-(-M*Q//(1<<846))
        val=[val[0]-E,val[1]+E]
        sign=-1 if (d+j)%2 else 1
        if sign>0:assert val[1]>=0; val[0]=max(0,val[0])
        else:assert val[0]<=0; val[1]=min(0,val[1])
        allbands.append(val)
    summed=[sum(v[i] for v in allbands) for i in (0,1)]
    out=_i26_scale(summed,norm/Q)
    vs=_i26_scale([Fraction(x) for x in row['values'][k-1]],-1 if (d+1-k)%2 else 1)
    assert max(out[0],vs[0])<=min(out[1],vs[1])
    absolute=[(min(abs(l),abs(h)),max(abs(l),abs(h))) for l,h in allbands]
    peak=[max(v[i] for v in absolute) for i in (0,1)];mass=[sum(v[i] for v in absolute) for i in (0,1)]
    expect_raw=-1 if (1-k)%2 else 1
    A=_i26_scale(summed,expect_raw)
    assert A[0]>0
    def ratio(den):return _i26_out([A[0]/den[1],A[1]/den[0]])
    dom=[j for j,v in enumerate(absolute) if v[1]>=peak[0]]
    alone=any(v[0]>mass[1]-v[1] for v in absolute)
    assert alone or all(v[1]<=mass[0]-v[0] for v in absolute)
    mono=next(j for j in range(d+1) if all(absolute[h][0]>absolute[h+1][1] for h in range(j,d)))
    lock=leib=None; left=[0,0]
    for j,v in enumerate(allbands):
        left=[left[i]+v[i] for i in (0,1)]
        margin=_i26_scale(left,expect_raw)[0]
        rem=sum(h for l,h in absolute[j+1:])
        if lock is None and margin>rem:lock=j+1
        if leib is None and j+1>=mono:
            next_upper=absolute[j+1][1] if j<d and ((-1 if (d+j+1)%2 else 1)!=expect_raw) else 0
            if margin>next_upper:leib=j+1
    assert lock is not None and leib is not None
    return dict(d=d,k=k,r=list(row['r'][k-1]),dominant_possible=dom,single_dominates=alone,
                monotone_suffix_from=mono,lock_absolute_lobes=lock,lock_Leibniz_lobes=leib,
                ratio_peak=ratio(peak),ratio_mass=ratio(mass),J_from_lobes=_i26_out(out),
                critical_J=_i26_out(vs),raw_lobes=[_i26_out([Fraction(x,Q) for x in v]) for v in allbands],
                node_u=[_i26_out([Fraction(x,Q) for x in v]) for v in nodes[1:]])


def _i26_multiplier(quad,gamma):
    from mpmath import iv
    old=iv.dps;iv.dps=74
    try:
        def q(v):
            f=Fraction(v);return iv.mpf(f.numerator)/f.denominator
        def box(pair):
            lo,hi=pair;return iv.mpf([q(lo).a,q(hi).b])
        def unpack(v):
            def f(z):
                s,m,e,_=z;a=-int(m) if s else int(m)
                return Fraction(a<<e) if e>=0 else Fraction(a,1<<(-e))
            return _i26_out([f(x) for x in v._mpi_],28)
        g=[box(v) for v in gamma[:46]];r=g[1]/g[0]
        physical=quad.de_moments()
        de=[box([Fraction(x,quad.Q) for x in v]) for v in physical]
        s4=[iv.gamma(iv.mpf(2*j+1)/4)/4 for j in range(46)]
        result={}
        for name,raw in [('Gaussian',None),('quartic',s4),('double_exponential',de)]:
            ratio=r if raw is None else 2*r*raw[0]/raw[1]
            gain=iv.mpf(1);scaled=[]
            for j in range(46):
                base=g[0]*gain
                if raw is not None:base*=raw[j]/raw[0]*math.factorial(j)/math.factorial(2*j)
                scaled.append(iv.mpf(1) if j<=1 else g[j]/base)
                gain*=ratio
            L=[None]+[scaled[j]*scaled[j]-scaled[j-1]*scaled[j+1] for j in range(1,45)]+[None]
            first=[];second=[]
            for j in range(1,45):
                first.append(unpack(L[j]/(scaled[j]*scaled[j])))
                if 1<j<44:
                    z=scaled[j]*scaled[j]
                    second.append(unpack((L[j]*L[j]-L[j-1]*L[j+1])/(z*z)))
            result[name]=dict(m=[unpack(x) for x in scaled],first_normalized=first,second_normalized=second,
                              first_positive=sum(Fraction(x[0])>0 for x in first),
                              second_positive=sum(Fraction(x[0])>0 for x in second),
                              first_negative_indices=[j for j,x in enumerate(first,1) if Fraction(x[1])<0],
                              second_negative_indices=[j for j,x in enumerate(second,2) if Fraction(x[1])<0],
                              scale_squared=unpack(4*r if raw is None else ratio))
        return result
    finally:iv.dps=old


def integral26(old25,critical):
    gamma=critical['gamma']['xi'];Qd=_HermiteQuadrature26();Q=Qd.Q
    direct=[];lobes=[];grids={}
    for d in range(1,21):
        _i26_coeff_check(d)
        for shift in (0,1):
            s=2
            val,M=Qd.integral(d,(s*Q,s*Q),0,3*Q,bool(shift))
            tail=-(-M*Q//(1<<846));v=[val[0]-tail,val[1]+tail]
            pref=Fraction(math.factorial(d)*(-1 if d%2 else 1)*(1 if shift else 2),Q*math.factorial(2*d+shift))
            direct_box=_i26_scale(v,pref);horner=_i26_polynomial(gamma,d,shift,-s*s)
            assert max(direct_box[0],horner[0])<=min(direct_box[1],horner[1])
            direct.append(dict(d=d,shift=shift,s=s,quadrature=_i26_out(direct_box),moment_Horner=_i26_out(horner)))
    rs={row['d']:row for row in critical['families']['xi']['degrees']}
    for d in (4,8,12,16,20):
        row=rs[d];ys,D=_i26_nodal_roots(d);grids[str(d)]=[[str(l)+'/'+str(D),str(h)+'/'+str(D)] for l,h in ys]
        for k in sorted({1,d//2,d,row['kstar']}):lobes.append(_i26_lobes(Qd,row,k,ys,D))
    mult=_i26_multiplier(Qd,gamma)
    gates={'one_lobe_dominates_all_sampled_extrema':all(r['single_dominates'] for r in lobes),
           'integral_lobe_sum_sign_certified_all_sampled':all(r['lock_absolute_lobes'] is not None for r in lobes)}
    for name,v in mult.items():
        gates[name+'_strict_Turan_j1_44']=v['first_positive']==44
        gates[name+'_strict_iterated_Turan_j2_43']=v['second_positive']==42
    return dict(direct=direct,lobes=lobes,multipliers=mult,positive_Hermite_nodes=grids,
                quadrature=dict(degree_verified=79,step='1/32',node_scale_bits=384,moment_defect_ticks=Qd.defect,cutoff=3),
                gates=gates,checks={'coefficient_identities_both_shifts_through_20':True,'independent_integrals_meet_Horner':True,
                                     'all_lobe_totals_meet_critical_boxes':True,'quadrature_moment_defects_certified':True},
                identities='Multiplying the coefficient of y^(2j) in H_(2d), or y^(2j+1) in H_(2d+1), by the stated prefactor gives binom(d,j)(-1)^j 2(j+n)!/(2j+2n)! after substitution and the u/s factor for n=1. The finite Hermite expansion proves both identities for all d.',
                rigorous_bounds='On disks of radius 1/4 along [0,3], A=pi m² exp(2 Re u) is >=1.8m² and cos(2 Im u)>1/2. Thus (4A²+6A)exp(-A/2)<=600 exp(-A/4), summed with exp(Re u/2), gives |Phi|<10^6. Positive dyadic quadrature has polynomial defects <2^-350 up to degree 79. Its remaining Taylor terms on each width<=1/32 contribute at most M*width*2^-317. Hermite growth uses the absolute recurrence. At u=3+w, Phi<=40 exp(-600) exp(-1199w); the degree-k polynomial grows by at most exp((k+1)w/3). Conditional on the proved theta expansion, these are quadrature and tail bounds independent of archived moments.',
                multiplier_definition='The matched Gaussian has alpha=gamma0/(4 gamma1), and moments gamma0*(gamma1/gamma0)^j. The other even shapes are exp(-u^4) and exp(-cosh u), scaled in amplitude and width to match gamma0 and gamma1. Base integrals Ij for the quartic are Gamma((2j+1)/4)/4. For the double exponential integrate to 7, where |exp(-cosh z)|<=1 on the quadrature disks and the positive tail is bounded by 7^(2j) exp(-500)/(500-2j/7). L_j=m_j²-m_(j-1)m_(j+1); first is L_j/m_j², second is (L_j²-L_(j-1)L_(j+1))/m_j⁴.')


def integral_tables26(A):
    def table(columns):return ['| '+' | '.join(columns)+' |','| '+' | '.join(['---']*len(columns))+' |']
    def line(xs):return '| '+' | '.join(map(str,xs))+' |'
    def brief(box):return format((Decimal(box[0])+Decimal(box[1]))/2,'.6E')
    out=['## Hermite integral sign separation','',
         r'For the physicists’ Hermite polynomials and $s>0$, the two identities are','',
         r'$$J^{d,0}(-s^2)=\frac{2d!(-1)^d}{(2d)!}\int_0^\infty\Phi(u) H_{2d}(su/2)\,du,$$','',
         r'$$J^{d,1}(-s^2)=\frac{d!(-1)^d}{(2d+1)!}\int_0^\infty\Phi(u)\frac{u}{s}H_{2d+1}(su/2)\,du.$$','',
         r'Expanding either finite Hermite polynomial, the coefficient of $s^{2j}u^{2j+2n}$ for shift $n=0,1$ is $(-1)^j\binom dj 2(j+n)!/(2j+2n)!$. Integration gives the coefficient of the corresponding Jensen polynomial for every degree. At s=2 an independent quadrature of the Hermite recurrence overlaps the archived-moment Horner enclosure in every listed case. The displayed values are interval midpoints. The receipt contains outward endpoints.','']
    direct=A['direct'];out+=table(['d','J(d,0)(−4) from the integral','J(d,1)(−4) from the integral'])
    for z,o in zip(direct[::2],direct[1::2]):out.append(line([z['d'],brief(z['quadrature']),brief(o['quadrature'])]))
    out+=['','### Cancellation at the selected critical points','',
          'Lobe 0 starts at u=0. The peak and total ratios are the absolute signed sum divided by the largest absolute lobe and by total absolute mass. The two lock counts are the earliest number of initial lobes whose sign survives every remaining lobe, using an absolute tail bound or an alternating monotone-tail bound. The suffix index is the first index from which all later magnitudes certify strict decrease. A final singleton suffix satisfies that test vacuously.','']
    out+=table(['d','k','Largest lobe index','Single lobe beats all others','Signed / peak','Signed / mass','Decreasing suffix index','Absolute lock','Leibniz lock'])
    for r in A['lobes']:
        out.append(line([r['d'],r['k'],','.join(map(str,r['dominant_possible'])),r['single_dominates'],
                         brief(r['ratio_peak']),brief(r['ratio_mass']),r['monotone_suffix_from'],r['lock_absolute_lobes'],r['lock_Leibniz_lobes']]))
    out+=['','### Multiplier comparisons','',
          'Each comparison kernel is matched in mass and in its first normalized even moment. The three base shapes below are exp(−u²), exp(−u⁴), and exp(−cosh u). A negative first Turán value excludes a classical multiplier sequence with these positive entries. Dividing by the matched Gaussian rescales the original Jensen polynomials by positive constants and a positive change of variable at each degree.','']
    out+=table(['Shape','Positive first differences / 44','Positive second differences / 42','First negative j','Second negative j'])
    for k,v in A['multipliers'].items():
        out.append(line([k,v['first_positive'],v['second_positive'],','.join(map(str,v['first_negative_indices'])) or 'none',
                         ','.join(map(str,v['second_negative_indices'])) or 'none']))
    out+=['','The first margin is L(j)/m(j)² for L(j)=m(j)²−m(j−1)m(j+1). The second margin is [L(j)²−L(j−1)L(j+1)]/m(j)⁴.','']
    out+=table(['j']+[n+' '+v for n in A['multipliers'] for v in ('m','first','second')])
    for j in range(46):
        cells=[j]
        for v in A['multipliers'].values():
            cells += [brief(v['m'][j]),brief(v['first_normalized'][j-1]) if 1<=j<=44 else '—',
                      brief(v['second_normalized'][j-2]) if 2<=j<=43 else '—']
        out.append(line(cells))
    out+=['','The receipt records every signed lobe interval and each corresponding integration boundary.']
    return out

def _macro26_endpoint(d,k,bits):
    q=r24._macro_fold(d)
    one=r18.DAMP_ONE
    lo,hi=one-(one+q-1)//q,one-one//q
    a=b=one
    n=k
    while n:
        if n%2:
            a=a*lo//one
            b=(b*hi+one-1)//one
        n//=2
        if n:
            lo=lo*lo//one
            hi=(hi*hi+one-1)//one
    extra=1<<(bits-r18.DAMP_BITS)
    return [d,q,a*extra//q,(b*extra+q-1)//q]


def _macro26_control(data):
    m=11
    k=420*m*m*m*m
    U=8*m*m*m
    V=math.isqrt(4*k-1)+1
    weights=r21.a21_weights(V,U,k)
    drops=np.r_[weights[:-1]-weights[1:],weights[-1]]
    signs=[]
    for n in range(V+1,U+1):
        d=n;factors=[]
        for p in range(2,math.isqrt(n)+1):
            while d%p==0:
                factors.append(p)
                d//=p
        if d>1:
            factors.append(d)
        signs.append(0 if len(set(factors))!=len(factors) else (1,-1)[len(factors)%2])
    signs=np.asarray(signs,np.int8)
    assert np.array_equal(signs,data.mu[V+1:U+1])
    pref=r24._macro_prefix(signs)
    support=r24._macro_prefix(signs!=0)
    out=[]
    for A in r23.ANCHORS:
        row,delta=r24._macro_cell(pref,support,weights,drops,V,U,A,k)
        balance=slow=active=0;previous=None;best=None
        increments=[];counts=[];slowcost=fastcost=0
        for n,v,d in zip(range(V+1,U+1),signs,drops):
            balance+=int(v);active+=int(v!=0)
            if n%A==0:
                if previous is not None:
                    increments.append(balance-previous[0]);counts.append(active-previous[1])
                    ratio=Fraction(balance*balance,n)
                    best=ratio if best is None else max(best,ratio)
                previous=(balance,active);slow=balance
            slowcost+=int(d)*abs(slow)
            fastcost+=int(d)*abs(balance-slow)
        assert increments==delta.tolist() and counts==r24.unpack24(row['support_counts']).tolist()
        assert row['gross_ticks']==[slowcost,fastcost]
        assert best==(Fraction(row['peak'][2]) if row['peak'] is not None else None)
        out.append(dict(A=A,delta=increments,support=counts,peak2=str(best) if best is not None else None,
                        gross_ticks=[slowcost,fastcost]))
    return out


def _macro26_density():
    from decimal import Context,ROUND_FLOOR,ROUND_CEILING
    l,h=r25.real_pi25(Context(prec=50,rounding=ROUND_FLOOR),Context(prec=50,rounding=ROUND_CEILING))
    return Fraction(6)/(Fraction(h)*Fraction(h)),Fraction(6)/(Fraction(l)*Fraction(l))


def macro26(old23,old24,old25):
    prev=old25['A3_macro'];prior24=old24['B1_macro']
    waves={v['m']:v for v in old23['A_waveforms']}
    assert waves=={v['m']:v for v in prior24['folded_waveforms']}
    waves[128]=prev['folded_wave']
    old={ (x['m'],x['channel'],x['A']):x for x in prior24['rows']+prev['rows']+prev['bare_mu_macro'] }
    oldsplit={s['A']:s for s in prev['split']}
    cumulative={(v['m'],v['channel']):v for v in prev['cumulative']}
    Anew=math.lcm(math.factorial(7),900)
    assert Anew==25200==math.lcm(*r23.ANCHORS)
    high=max(v['U'] for v in waves.values())
    data,spine=r21.native21(high)
    assert json.loads(r21.json21(spine))==prev['spine']
    support=np.flatnonzero(data.mu[1:])+1
    shear={str(A):r23.shear_count(support,data,A) for A in (*r23.ANCHORS,Anew)}
    del support
    dense=_macro26_control(data)
    walks=r23.global_walks(data)
    base={};standard={};split=[];folds=[];matching=0;matched_split=0
    large_m={64,96,112,128}
    # Reproduce every old cell at the final frontier before requesting its joint-anchor chart.
    for m in (128,*sorted(x for x in waves if x!=128)):
        saved=waves[m];k,V,U=(saved[a] for a in ('k','V','U'))
        assert k==420*m*m*m*m and U==8*m*m*m and V==math.isqrt(4*k-1)+1
        for item in saved['endpoints']:
            assert _macro26_endpoint(item[0],k,saved['bits'])==item
        n=np.arange(V+1,U+1,dtype=np.int32)
        w=r21.a21_weights(V,U,k)
        drops=np.r_[w[:-1]-w[1:],w[-1]]
        boundaries=range(((V+Anew)//Anew)*Anew,U+1,Anew)
        for n0 in boundaries:
            q=r24._macro_fold(n0)
            assert w[n0-V-1]==(1<<55)*V*V*V//(q*q)
        folds.append([m,len(boundaries),len(saved['endpoints']),saved['root_checks']])
        labels=('bare_mu','mu','chi_neg4','chi_neg3','chi_pos12') if m in large_m else ('bare_mu',)
        def evaluate(channel,anchors):
            i=0 if channel in ('mu','bare_mu') else r23.FACTORS.index(channel)
            sign=r22.sign_values(n,data,i)
            if channel=='mu':
                sign=np.where(n%2!=0,sign,0)
            p=r24._macro_prefix(sign)
            counts=r24._macro_prefix(sign!=0)
            if channel in ('bare_mu','chi_neg3'):
                odd,total=walks[i]
                assert np.array_equal(p[1:],total[V+1:U+1]-total[V])
                assert np.array_equal(p[1:],odd[V+1:U+1]-odd[V]+(-1 if i==0 else 1)*(odd[n//2]-odd[V//2]))
            if channel=='bare_mu':
                assert r25._macro25_certificate(sign,p,w,drops,k,V,U)==cumulative[m,'mu']['full']
            cells=[];ss=[]
            for A in anchors:
                row,ds=r24._macro_cell(p,counts,w,drops,V,U,A,k)
                row.update(m=m,k=k,V=V,U=U,A=A,channel=channel)
                cells.append(row)
                if channel=='mu':
                    source=data.owner0[V+1:U+1]
                    locked=(source!=0)&(b_pulse_z(A,np.maximum(source,1))!=0)
                    lsig=np.where(locked,sign,0)
                    lp=r24._macro_prefix(lsig);lc=r24._macro_prefix(lsig!=0)
                    l,dl=r24._macro_cell(lp,lc,w,drops,V,U,A,k)
                    r,dr=r24._macro_cell(p-lp,counts-lc,w,drops,V,U,A,k)
                    assert np.array_equal(ds,dl+dr)
                    ss.append(dict(m=m,A=A,locked=l,rough=r,cross=r24._macro_cross(dl,dr)))
            return cells,ss
        for channel in (labels if m==128 else ('bare_mu',)):
            cells,ss=evaluate(channel,r23.ANCHORS)
            for row in cells:
                A=row['A']
                if m==128:
                    original=old[m,channel,A]
                    assert row=={key:v for key,v in original.items() if key!='ratio_128_over_112'}
                    matching+=1
                if channel=='bare_mu':
                    base[m,A]=row
                if A==5040:
                    standard[m,channel]=row
            for s in ss:
                assert s==oldsplit[s['A']]
                matched_split+=1
        assert m!=128 or (matching==15 and matched_split==3)
        for channel in labels:
            cells,ss=evaluate(channel,(Anew,))
            row=cells[0]
            prevrow=standard.get((m,channel),old.get((m,channel,5040)))
            assert prevrow is not None
            row['lag1_change_from_5040']=str(Fraction(row['lags'][0])-Fraction(prevrow['lags'][0]))
            row['lag1_at_5040']=prevrow['lags'][0]
            if channel=='bare_mu':
                base[m,Anew]=row
            if m in large_m:
                standard[m,channel,Anew]=row
            split.extend(ss)
        del n,w,drops
    density=_macro26_density()
    ordered=sorted(waves)
    bare=[]
    for j,m in enumerate(ordered):
        for A in (*r23.ANCHORS,Anew):
            row=base[m,A]
            prev_ratio=base[ordered[j-1],A]['fast_over_slow'] if j else None
            ratio=Fraction(row['fast_over_slow'])
            row['fast_ratio_to_previous']=str(ratio/Fraction(prev_ratio)) if prev_ratio is not None else None
            variance=Fraction(row['mean_square_over_A'])
            row['variance_minus_global_density']=[str(variance-density[1]),str(variance-density[0])]
            bare.append(row)
    joint=[standard[m,c,Anew] for m in sorted(large_m) for c in ('bare_mu','mu','chi_neg4','chi_neg3','chi_pos12')]
    lag_count=sum(Fraction(r['lags'][0])<0 for r in bare)
    deficit=sum(Fraction(r['mean_square_over_A'])<Fraction(r['active_density']) for r in joint)
    down=sum(Fraction(r['lag1_change_from_5040'])<0 for r in joint)
    return dict(bare=bare,joint=joint,split=sorted(split,key=lambda s:s['m']),dense_bare_m11=dense,
                source_shear_counts=shear,folded_replay=sorted(folds),global_density=list(map(str,density)),
                source_spine_match=True,record_counts=[len(bare),len(joint),matching,matched_split,lag_count,deficit,down],
                gates={'MACRO-BARE-NEGATIVE-LAG1-ALL-32':lag_count==len(bare),
                       'MACRO-JOINT-VARIANCE-BELOW-SUPPORT-ALL-20':deficit==len(joint),
                       'MACRO-JOINT-STRICTLY-DEEPER-LAG1-ALL-20':down==len(joint),
                       'MACRO-BARE-GROSS-TENTH-ALL-32':all(r['gross_tenth'] for r in bare)},
                checks={'m128_source':matching==15 and matched_split==3,'dense_m11':len(dense)==3,
                        'new_anchor':len(joint)==20 and len(split)==4,'all_bare':len(bare)==32,
                        'spine':all(v==shear['900'] for v in shear.values()),'folded_eight_frontiers':len(folds)==8})


def macro_tables26(result):
    def fmt(s):
        return 'baseline' if s is None else f'{float(Fraction(s)):.7f}'
    def root(s):
        if s is None:
            return 'undefined'
        v=float(Fraction(s))
        return f'{math.copysign(math.sqrt(abs(v)),v):.7f}'
    def main(r):
        return [root(r['peak'][2]),fmt(r['mean_square_over_A']),fmt(r['active_density']),
                fmt(r['lags'][0]),fmt(r['lags'][1]),fmt(r['fast_over_slow'])]
    lines=['### A3. Full Möbius macro waves','',
           'Bare μ includes the even lift. The odd μ walk appears separately in the five-walk chart. Every full prefix was checked against the odd prefix at the same address minus the odd prefix at half the address. All three legacy anchors reproduce the complete Run 25 physical records at m=128. Each variance is the mean squared increment per address on complete waves. The global squarefree density is 6/π² ≈ 0.60792710. The support column measures squarefree addresses in these specific waves.',
           '', '| m | A | Complete waves | C macro | Second moment / A | Support | Lag 1 | Lag 2 | Fast / slow | Ratio to previous m | Gross + tail (h=1 units) |',
           '|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    for r in result['bare']:
        lines.append(f"| {r['m']} | {r['A']} | {r['W']} | "+' | '.join(main(r))+' | '+fmt(r['fast_ratio_to_previous'])+f" | {r22.normalized(r['gross_upper_with_tail'],r['k']):.8f} |")
    lines+=['','### Five walks at the joint anchor of 25,200','',
            'This period is divisible by 900, 3,600 and 5,040. Its distinct source primes are 2, 3, 5 and 7, with exponents 4, 2, 2 and 1 respectively. The lag change subtracts the measured lag at 5,040 using the same walk and frontier. A negative value is a downward change. The exact variance difference from the observed support is also shown.',
            '', '| m | Walk | Complete waves | C macro | Second moment / A | Support | Lag 1 | Lag 2 | Fast / slow | Lag 1 change | Variance minus support |',
            '|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    for r in result['joint']:
        deficit=Fraction(r['mean_square_over_A'])-Fraction(r['active_density'])
        lines.append(f"| {r['m']} | {r['channel']} | {r['W']} | "+' | '.join(main(r))+' | '+fmt(r['lag1_change_from_5040'])+' | '+fmt(deficit)+' |')
    lines+=['','| m | Joint anchor | Locked second / A | Rough second / A | Locked lag 1 | Rough lag 1 | Signed split Pearson |',
            '|---:|---:|---:|---:|---:|---:|---:|']
    for p in result['split']:
        l,r=p['locked'],p['rough']
        lines.append(f"| {p['m']} | {p['A']} | {fmt(l['mean_square_over_A'])} | {fmt(r['mean_square_over_A'])} | {fmt(l['lags'][0])} | {fmt(r['lags'][0])} | {root(p['cross']['signed_pearson_squared'])} |")
    lines+=['','Signed and gross costs use additive KFlexp derivative ticks with one common tail. The archived nonlinear folded-wave receipts were checked across seven shared frontiers. At all eight frontiers their two physical endpoint enclosures were independently rebuilt with integer products, and the derivative ticks at every new-anchor boundary were checked against the extracted square coordinate.']
    return lines


from functools import lru_cache
from itertools import combinations, groupby

WRITTEN26 = ((4000,4099),(10000,10099),(32768,32831),(50000,50063),(65536,65567),
             (100000,100015),(161604,161619))
UNION26 = tuple((a,max(b,d)) for (a,b),(c,d) in zip(GRID,WRITTEN26,strict=True) if a==c)
CONTROL26 = (14400,100003,161615)
DELTA26 = (('0',0,1),('1/8',1,8),('1/5',1,5),('1/4',1,4))
SMALL26 = tuple(r21._l21_sources(83))


def grid26(n,blocks):
    return any(a<=n<=b for a,b in blocks)


@lru_cache(maxsize=None)
def wheel26(y):
    primes=[p for p in SMALL26 if p<=y]
    return math.prod(primes), math.prod(p-1 for p in primes)


def thresholds26(n):
    def bracket(a,b):
        floor=r20.split20(n,b-a,b)
        exact=r20.mul_int20(floor,b)==r20.mul_int20(n,a)
        return (max(p for p in SMALL26 if p<=floor),
                next(p for p in SMALL26 if p>=floor+int(not exact)))
    low,high=bracket(1,4)
    early,late=bracket(3,10)
    return dict(quarter_floor=low,quarter_ceil=high,three_tenths_floor=early,
                three_tenths_ceil=late,seven_twentieths_floor=bracket(7,20)[0])


def core_tables26():
    out={};units,_=r21._l21_slots()
    for last in (7,11,13,17,19):
        W,mass=wheel26(last)
        if last<13:
            x=np.arange(1,W,2,dtype=np.int64)
            for p in SMALL26:
                if 2<p<=last:x=x[b_pulse_z(x,p)==0]
        else:
            x=r21._l21_coords(0,W,units)
            for p in (17,19):
                if p<=last:x=x[b_pulse_z(x,p)==0]
        assert len(x)==mass and int(x[-1])==W-1
        prefix=np.zeros(W,np.int32)
        prefix[x]=1
        np.cumsum(prefix,out=prefix)
        out[last]=prefix
    return out


def cycle_count26(core,table,a,b):
    W,mass=wheel26(core)
    return ((b//W-a//W)*mass+table[b%W])-table[a%W]


def tail_terms26(core,y):
    tail=[p for p in SMALL26 if core<p<=y]
    return ((1,),tuple(tail),tuple(p*q for p,q in combinations(tail,2)))


@lru_cache(maxsize=None)
def depth_density26(core,y):
    W,mass=wheel26(core)
    return tuple(Fraction(mass,W)*sum((Fraction((-1 if i==1 else 1),d) for d in ds),Fraction())
                 for i,ds in enumerate(tail_terms26(core,y)))


def layers26(core,cutoffs,table,a,b):
    """Share already placed singles and pairs across the organic cutoffs of a shell."""
    placed=[]
    zero=cycle_count26(core,table,a,b)
    singles=np.zeros_like(zero);pairs=np.zeros_like(zero)
    out={}
    for y in sorted(set(cutoffs)):
        for p in SMALL26:
            if not (core<p<=y) or p in placed:continue
            singles-=cycle_count26(core,table,a//p,b//p)
            for v in placed:
                d=p*v
                pairs+=cycle_count26(core,table,a//d,b//d)
            placed.append(p)
        out[y]=(zero,singles.copy(),pairs.copy())
    return out


def summaries26(T,C,credit,truth,exact,cap,parts,dens,a,b,stops):
    density=sum(dens)
    assert np.all(exact<=cap) and np.all(truth<=exact)
    out={}
    for label,i in stops.items():
        narrow=int(truth[i:].sum())
        width=int((b[:i]-a[:i]).sum())
        budget=T+C-narrow
        cheap=T+credit-narrow
        e=int(exact[:i].sum());u=int(cap[:i].sum())
        mean=budget-density*width;rem=u-density*width
        layer=[int(v[:i].sum()) for v in parts]
        errors=[value-den*width for value,den in zip(layer,dens,strict=True)]
        assert sum(errors)==rem and sum(layer)==u and mean-rem==budget-u
        out[label]=dict(q=i,width=width,narrow=narrow,exact=e,upper=u,true=int(truth[:i].sum()),
                        slack=u-e,margin=budget-u,rational_margin=cheap-u,
                        B_mean=str(mean),B_mean_over_T=str(mean/T),rational_B_mean=str(cheap-density*width),
                        centered=str(rem),safety_ratio=str(rem/mean) if mean else None,
                        normalized_squared=[str(rem*rem/i),str(rem*rem/T)],
                        layer_physical=layer,layer_centered=list(map(str,errors)))
    return out


def source_row26(row,sp,ps,tables,pools,rat):
    n=row['N'];T=row['T'];z=row['z'];start,stop=row['q_slice'];q=ps[start:stop]
    L=n*n;U=L+2*n;a=L//q;b=U//q
    assert np.all(b<L) and math.isqrt(U)==n
    fact=1;j=1
    while fact*(j+1)<=L:j+=1;fact*=j
    shear=[]
    for v,target in ((L,a),(U,b)):
        t,r=divmod(v,fact);d0,d1=np.divmod(fact,q)
        carry,remainder=np.divmod(t*d1+r,q)
        assert np.array_equal(t*d0+carry,target) and np.array_equal(target*q+remainder,np.full(len(q),v))
        shear.append(remainder)
    stages=thresholds26(n);cutoffs=set(stages.values())|{13,19}
    if n>=161604:cutoffs.update((23,37))
    exact={}
    for y in cutoffs:
        if y in tables:exact[y]=cycle_count26(y,tables[y],a,b)
        else:
            v=pools[y];exact[y]=v.searchsorted(b,'right')-v.searchsorted(a,'right')
        assert np.all(row['obs']<=exact[y]) and y<=z
    stops={lab:int(q.searchsorted(r20.split20(n,numer,den),'right')) for lab,numer,den in DELTA26}
    assert stops['0']==len(q)
    cl=int(3*rat[0]//(4*(1<<24)))
    base=[q,a,b,row['obs'],*shear]
    keys=['q','a','b','true','rem_L','rem_U']
    variants={};proof={}
    def save(key,core,y,parts,dens):
        upper=sum(parts[1:],parts[0]);target=exact[y]
        variants[key]=dict(core=core,y=y,density=list(map(str,dens)),
                            deltas=summaries26(T,sp['C'],cl,row['obs'],target,upper,parts,dens,a,b,stops))
        if core is not None:
            first_product=1;onsets=[1]
            for p in SMALL26:
                if core<p<=y:
                    first_product*=p
                    if first_product>int(b.max()):break
                    onsets.append(first_product)
            caps=np.searchsorted(onsets,b,'right')-1
            variants[key]['distinct_tail_cap']={'onsets':onsets,'clip_hist':np.bincount(caps).tolist()}
        proof[key]=r21.sha21(np.asarray(upper,dtype='<i4').tobytes())
        if n in CONTROL26:
            keys.extend([key+'_exact']+[key+'_layer'+str(j) for j in range(len(parts))])
            base.extend([target,*parts])
    for name,y in stages.items():
        W,phi=wheel26(y);save(name,None,y,(exact[y],),(Fraction(phi,W),))
    if n>=161604:
        for y in (23,37):
            W,phi=wheel26(y);save('fixed_'+str(y),None,y,(exact[y],),(Fraction(phi,W),))
    jobs={}
    for requested in (13,19):
        for name,stage in (('30',stages['three_tenths_floor']),('35',stages['seven_twentieths_floor'])):
            key=f'tail_{requested}_{name}'
            core=min(requested,stage)
            jobs.setdefault(core,[]).append((stage,key))
            if stage<requested:jobs.setdefault(requested,[]).append((requested,'literal_'+key))
    for core,settings in jobs.items():
        bands=layers26(core,[y for y,_ in settings],tables[core],a,b)
        for y,key in settings:save(key,core,y,bands[y],depth_density26(core,y))
    for key,v in variants.items():
        if key.startswith('literal_'):
            original=variants[key.removeprefix('literal_')]['y']
            delta=exact[original]-exact[v['y']]
            assert np.all(delta>=0)
            v['nominal_y']=original
            v['counts_below_nominal_exact']={lab:int(np.count_nonzero(delta[:i])) for lab,i in stops.items()}
    phase=r21.sha21(np.asarray(np.column_stack([q,a,b,*shear]),dtype='<i8').tobytes())
    out=dict(N=n,z=z,block=row['block'],T=T,C=sp['C'],P=sp['P'],D=row['D'],rational_credit=cl,
             credit_box=rat,rational_credit_verified=cl<=sp['C'],factorial=[j,fact],stages=stages,
             variants=variants,source_forecast_hash=proof,quotient_shear_hash=phase,
             species_by_lpf_rail=sp['rail'],source_range=[int(q[0]),int(q[-1])])
    if n in CONTROL26:
        out['control_columns']=keys
        out['source_control']=r21.pack21(np.column_stack(base),'<i8')
    return out


def forecast26():
    blocks=tuple(sorted(UNION26+((14400,14400),)))
    raw,sources=r24.source_counts24(blocks)
    ps,species=r24.species_batch24(raw,sources)
    prefix=r23._b23_rat_prefix(ps,1<<48)
    tables=core_tables26();units,_=r21._l21_slots()
    forecasts=[]
    for block,group in groupby(zip(raw,species,strict=True),key=lambda pair:pair[0]['block']):
        items=list(group);n0=items[0][0]['N'];n1=items[-1][0]['N']
        wanted={y for r,_ in items for y in thresholds26(r['N']).values() if y>19}
        if n1>=161604:wanted.update((23,37))
        if wanted:
            q=ps[items[0][0]['q_slice'][0]:int(ps.searchsorted(n1,'right'))]
            pools,_=r21._l21_prefix_pools(n0,n1,q,sorted(wanted),ps,units)
        else:pools={}
        for row,s in items:
            n=row['N'];z=row['z'];i,j=row['q_slice']
            _,_,rat,_,_,_=r24._r24_chart(n,z,ps,*prefix,i,j)
            forecasts.append(source_row26(row,s,ps,tables,pools,rat))
    assert len(raw)==425
    return dict(rows=forecasts,archived_grid=GRID,literal_grid=WRITTEN26,union_grid=UNION26,
                delta=list(x[0] for x in DELTA26),normalized_squared_schema=['centered squared / wide q','centered squared / T'],
                physical_schema='base five exact-wheel charts and clipped-core tail_13/19_30/35. A literal_ row retains the full requested core when y was smaller.',
                credit_scale=1<<24),raw,ps


@lru_cache(maxsize=None)
def mobius_base26(core):
    """Evaluate an entire small period directly from signed divisor floors."""
    primes=[p for p in SMALL26 if p<=core]
    W,mass=wheel26(core);res=np.arange(W,dtype=np.int64)
    divisors=[(1,1)]
    for p in primes:divisors.extend([(p*d,-s) for d,s in divisors])
    table=sum(s*(res//d) for d,s in divisors)
    assert table[0]==0 and table[-1]==mass and np.all((np.diff(table)>=0)&(np.diff(table)<=1))
    return table


def floor_rank26(core,x):
    root=min(13,core);W,mass=wheel26(root);table=mobius_base26(root)
    divisors=[(1,1)]
    for p in SMALL26:
        if root<p<=core:divisors.extend([(p*d,-s) for d,s in divisors])
    total=np.zeros_like(x)
    for d,s in divisors:
        v=x//d;total+=s*((v//W)*mass+table[v%W])
    return total


def control26(row,ps):
    """Directly fire each source at every physical cofactor on three prescribed shells."""
    data=r24.unpack24(row['source_control'])
    col=dict(zip(row['control_columns'],data.T,strict=True))
    n=row['N'];q,a,b=(col[k] for k in ('q','a','b'))
    w=b-a;off=np.r_[0,np.cumsum(w)]
    x=np.repeat(a-off[:-1],w)+np.arange(1,off[-1]+1,dtype=np.int64)
    physical=x*np.repeat(q,w)
    assert np.all((n*n<physical)&(physical<=n*n+2*n))
    targets={v['y'] for v in row['variants'].values()}
    targets.update(v['core'] for v in row['variants'].values() if v['core'] is not None)
    targets.add(row['z'])
    hits={};multi=np.zeros(len(x),np.int16)
    for p in ps[ps<=row['z']]:
        multi+=b_pulse_z(x,p).astype(np.int16)
        if int(p) in targets:hits[int(p)]=multi.copy()
    hits[row['z']]=multi
    def bins(v):return np.add.reduceat(v,off[:-1],dtype=np.int64)
    assert np.array_equal(bins(multi==0),col['true'])
    direct={y:bins(v==0) for y,v in hits.items()}
    divisor_rows={};physical_checks=0;largest_tail_depth=0;excess_census={}
    for name,chart in row['variants'].items():
        core=chart['core'];y=chart['y']
        assert np.array_equal(direct[y],col[name+'_exact'])
        if core is None:
            assert np.array_equal(direct[y],col[name+'_layer0'])
            continue
        hit=hits[y]-hits[core];free=hits[core]==0
        assert np.all(hit>=0)
        census=np.bincount(hit[free]);largest_tail_depth=max(largest_tail_depth,len(census)-1)
        onsets=chart['distinct_tail_cap']['onsets']
        assert np.all(np.maximum.reduceat(np.where(free,hit,0),off[:-1])<=np.searchsorted(onsets,b,'right')-1)
        by_depth=[int(v)*max(0,(k-1)*(k-2)//2) if k>=3 else 0 for k,v in enumerate(census)]
        placed=[bins(free),-bins(free*hit),bins(free*(hit*(hit-1)//2))]
        assert sum(by_depth)==int((sum(placed)-direct[y]).sum())
        excess_census[name]=dict(tail_hit_histogram=census.tolist(),overcharge_contribution=by_depth)
        assert np.all(sum(placed)>=direct[y]) and np.all(direct[y]>=col['true'])
        W,mass=wheel26(core);summed=[]
        for order,ds in enumerate(tail_terms26(core,y)):
            s=-1 if order==1 else 1
            recovered=np.zeros_like(a)
            layer=Fraction()
            for d in ds:
                l,al=np.divmod(a,d);h,bl=np.divmod(b,d)
                low=floor_rank26(core,l);high=floor_rank26(core,h)
                recovered+=s*(high-low)
                # W·d times the sum of the endpoint fractional-part differences
                # over every signed core divisor. Quotient and remainder stay separate.
                drift_l=mass*l-W*low;drift_h=mass*h-W*high
                numer=d*(drift_l-drift_h)+mass*(al-bl)
                assert np.array_equal(numer,W*d*(high-low)-mass*w)
                assert len(numer)*int(np.max(abs(numer)))<(1<<63)
                layer+=s*Fraction(int(numer.sum()),W*d)
            assert np.array_equal(placed[order],recovered)
            assert np.array_equal(recovered,col[name+'_layer'+str(order)])
            assert layer==Fraction(chart['deltas']['0']['layer_centered'][order])
            summed.append(str(layer))
        divisor_rows[name]=summed;physical_checks+=len(q)
    pc=r24.physical_control24(n,ps)
    assert pc['P']==row['P'] and pc['rail']==row['species_by_lpf_rail']
    return dict(N=n,q=len(q),physical_cofactor_addresses=len(x),tail_charts=len(divisor_rows),
                tail_source_checks=physical_checks,max_tail_depth=largest_tail_depth,
                core_divisor_centered_by_order=divisor_rows,direct_tail_depths=excess_census,prime_count=pc['P'])


def score26(rows,variant,delta):
    sample=[(r,r['variants'][variant]['deltas'][delta]) for r in rows if variant in r['variants']]
    if not sample:return {}
    def extreme(entries,how):
        val,n=how(entries,key=lambda v:v[0])
        return [str(val),n]
    get=lambda key:[(Fraction(v[key]),r['N']) for r,v in sample]
    norm=lambda i:[(Fraction(v['normalized_squared'][i]),r['N']) for r,v in sample]
    mu=get('B_mean_over_T')
    rel=[(Fraction(v['slack'],v['exact']),r['N']) for r,v in sample]
    ratios=[(Fraction(v['safety_ratio']),r['N']) for r,v in sample if v['safety_ratio'] is not None]
    return dict(count=len(sample),exact_credit_positive=sum(v['margin']>0 for r,v in sample),
                safe_rational_positive=sum(v['rational_margin']>0 and r['rational_credit_verified'] for r,v in sample),
                all_safe=sum(r['rational_credit_verified'] for r,v in sample),
                positive_mean=sum(Fraction(v['B_mean'])>0 for r,v in sample),
                sub_half_percent=sum(u<Fraction(1,200) for u,_ in rel),
                min_margin=extreme(get('margin'),min),min_rat_margin=extreme(get('rational_margin'),min),
                least_mean_over_T=extreme(mu,min),mean_over_T=str(sum((v for v,_ in mu),Fraction())/len(mu)),
                peak_relative_slack=extreme(rel,max),min_safety=extreme(ratios,min) if ratios else None,
                max_safety=extreme(ratios,max) if ratios else None,
                max_norm_squared_wide=extreme(norm(0),max),max_norm_squared_head=extreme(norm(1),max))


def scores26(pre):
    rows=[r for r in pre['rows'] if r['N']!=14400]
    sets={'archive388':[r for r in rows if grid26(r['N'],GRID)],
          'written392':[r for r in rows if grid26(r['N'],WRITTEN26)],
          'union424':rows,'high32':[r for r in rows if r['N']>=100000]}
    assert [len(v) for v in sets.values()]==[388,392,424,32]
    charts=sorted({v for r in rows for v in r['variants']})
    all_scores={key:{v:{d:score26(vs,v,d) for d in pre['delta']} for v in charts} for key,vs in sets.items()}
    by_block={str(a):{v:{d:score26([r for r in rows if a<=r['N']<=b],v,d) for d in ('1/4','0')}
                      for v in charts} for a,b in UNION26}
    return dict(grids=all_scores,union_blocks=by_block)


def post26(pre,raw,ps,archives):
    physical=r22.post_shells([dict(N=r['N'],z=r['z'],T=r['T'],block_start=r['block'],q_slice=r['q_slice'],
                                   counts={'50':r['obs']},D={'50':r['D']},head_owner_counts=r['head']) for r in raw],ps)
    older=archives['Run24']
    past={v['N']:(v,s,c,rr) for v,s,c,rr in zip(older['A_post'],older['A_pre']['species'],
          older['A_pre']['counts'],older['A_pre']['rational']['rows'],strict=True)}
    last={v['N']:v for v in archives['Run25']['B_pre']['rows']}
    for r,sp,post in zip(raw,pre['rows'],physical,strict=True):
        n=sp['N']
        assert post['N']==n and post['prime']==sp['P']==sp['T']+sp['C']-sp['D']
        assert post['excess3']==sp['C'] and sum(post['rail_lpf'])==sp['T']-sp['P']
        if n in past:
            v,s,c,rr=past[n]
            assert post==v and np.array_equal(r['obs'],r24.unpack24(c['source_hits']))
            assert sp['species_by_lpf_rail']==s['rail'] and sp['credit_box']==rr['C_rat']
        if n in last:
            v=last[n]; cutoff=sp['stages']['quarter_floor']
            name=next((k for k,w in sp['variants'].items() if w['core'] is None and w['y']==19),None)
            if name:
                wc=sp['variants'][name]['deltas']['1/4']
                assert wc['margin']==v['margin_full_phase'][0] and wc['upper']==v['totals'][3]
            assert post['prime']==v['P']
    controls=[control26(row,ps) for row in pre['rows'] if row['N'] in CONTROL26]
    scores=scores26(pre)
    unit=scores['grids']['union424'];high=scores['grids']['high32']
    by_block=scores['union_blocks']
    sequence=[Fraction(by_block[str(a)]['quarter_floor']['1/4']['mean_over_T']) for a,b in UNION26]
    gates={'QUARTER-FLOOR-EXACT-C-ALL':unit['quarter_floor']['1/4']['exact_credit_positive']==424,
           'QUARTER-FLOOR-RATIONAL-C-ALL':unit['quarter_floor']['1/4']['safe_rational_positive']==424,
           'THREE-TENTHS-FLOOR-EXACT-C-ALL':unit['three_tenths_floor']['1/4']['exact_credit_positive']==424,
           'THREE-TENTHS-FLOOR-RATIONAL-C-ALL':unit['three_tenths_floor']['1/4']['safe_rational_positive']==424,
           'QUARTER-FLOOR-MEAN-ALWAYS-POSITIVE':unit['quarter_floor']['1/4']['positive_mean']==424,
           'QUARTER-FLOOR-BLOCK-MEANS-NONDECREASING':all(u<=v for u,v in zip(sequence,sequence[1:])),
           'TAIL19-35-ZERO-NARROW-CLEAR-HIGH':high['tail_19_35']['0']['exact_credit_positive']==32,
           'TAIL19-35-ZERO-NARROW-CLEAR-UNION':unit['tail_19_35']['0']['exact_credit_positive']==424,
           'TAIL19-35-ZERO-NARROW-RATIONAL-C-UNION':unit['tail_19_35']['0']['safe_rational_positive']==424,
           'TAIL19-35-SLACK-BELOW-HALF-PERCENT-QUARTER':unit['tail_19_35']['1/4']['sub_half_percent']==424,
           'TAIL13-35-SLACK-BELOW-HALF-PERCENT-QUARTER':unit['tail_13_35']['1/4']['sub_half_percent']==424}
    return dict(physical_rows=physical,controls=controls,scores=scores,gates=gates,
                checks={'all_425_prospective_totals':len(physical)==425,'archived_388_restored':len(past)==388,
                        'three_source_controls':len(controls)==3,'high_32_history':len(last)==32})


def next_moment26(critical):
    families={}
    total=0
    signs=0
    zero=Fraction(0)
    for label,table in critical['families'].items():
        gamma=[tuple(map(Fraction,iv)) for iv in critical['gamma'][label]]
        result=[]
        for row in table['degrees']:
            d=row['d']
            actual=gamma[d+1]
            assert 0<actual[0]<=actual[1]
            co=crit_co26(gamma,d,1)
            partial=co[:-1]
            unit=math.prod([_CQ26]*d)
            walls=[]
            raw=[]
            for k,bracket in enumerate(row['s'],1):
                a,b=[Fraction(v)*_CQ26 for v in bracket]
                assert a.denominator==b.denominator==1 and a<b<0
                a,b=int(a),int(b)
                l,h=crit_eval26(partial,a,b)
                sa,sb=math.prod([a]*d),math.prod([b]*d)
                values=[Fraction(-v*unit,_CS26*s) for v in (l,h) for s in (sa,sb)]
                wall=(min(values),max(values))
                raw.append(wall)
                rl,rh=crit_eval26(co,a,b)
                if (d-k)%2:
                    rl,rh=-rh,-rl
                assert rl>0 and (actual[0]>wall[1] if k%2==0 else actual[1]<wall[0])
                signed=crit_format26(Fraction(rl,_CS26),Fraction(rh,_CS26))
                walls.append(dict(k=k,side='lower' if k%2==0 else 'upper',
                                  threshold=crit_format26(*wall),signed_shift_one_at_shift_zero_root=signed))
            # Positivity is always a strict left endpoint, also when d=1 has no even index.
            lower=[(zero,zero)]+raw[1::2]
            upper=raw[::2]
            L=(max(a for a,b in lower),max(b for a,b in lower))
            H=(min(a for a,b in upper),min(b for a,b in upper))
            assert L[1]<actual[0]<=actual[1]<H[0]
            # Round the inner printed window *inwards*, while each uncertainty box is outward.
            inner=[crit_format26(L[1],L[1])[1],crit_format26(H[0],H[0])[0]]
            assert Fraction(inner[0])<actual[0]<=actual[1]<Fraction(inner[1])
            lratio=L[0]/actual[1],L[1]/actual[0]
            hratio=H[0]/actual[1],H[1]/actual[0]
            margin=min(1-lratio[1],hratio[0]-1),min(1-lratio[0],hratio[1]-1)
            possible_l=[2*i for i,(a,b) in enumerate(lower) if b>=L[0]]
            possible_h=[2*i+1 for i,(a,b) in enumerate(upper) if a<=H[1]]
            result.append(dict(d=d,coefficient=critical['gamma'][label][d+1],
                               lower_wall=crit_format26(*L),upper_wall=crit_format26(*H),
                               safe_open_window=inner,thresholds=walls,
                               possible_lower_owners=possible_l,possible_upper_owners=possible_h,
                               lower_over_coefficient=crit_format26(*lratio),upper_over_coefficient=crit_format26(*hratio),
                               relative_clearance=crit_format26(*margin)))
            signs+=d
        families[label]=result
        total+=len(result)
    assert total==62 and signs==737
    return dict(families=families,degree_cases=total,sign_cases=signs,
                checks={'all_next_moments_strictly_interior':total==62,'all_independent_signs':signs==737})


def next_tables26(result):
    lines=['### Noncircular next-moment intervals','',
           'For each existing shift-zero root sₖ (ordered increasingly), set Tₖ equal to minus the shift-one polynomial with its leading term omitted, divided by sₖ to degree d. The admissible interval for γ at index d+1 has lower endpoint max(0, max Tₖ over even k) and upper endpoint min Tₖ over odd k. The bounds in the receipt use original, unscaled abscissae and interval Horner evaluation. At d=1 the lower wall is zero. Owner 0 denotes the positivity condition.',
           '',
           'A coefficient inside this open interval gives (−1)^(d−k) Jᵈ,¹(sₖ)>0. Consequently Jᵈ⁺¹,⁰(sₖ)=sₖ Jᵈ,¹(sₖ) alternates sign. Its positive constant and leading coefficient give the two end signs and hence d+1 distinct negative roots. This test uses only the certified roots of Jᵈ,⁰. All '+str(result['degree_cases'])+' coefficient intervals cleared both walls, and all '+str(result['sign_cases'])+' signs were checked directly.',
           '','Owners attaining either wall are recorded below. The clearance column is an outward lower bound for the distance to the nearer wall divided by the actual coefficient. Scientific notation is rounded down for display. Each exact input coefficient interval and a conservatively rounded inner window appear in the receipt.',
           '','| Family | d | Lower owner k | Upper owner k | Relative clearance, lower |',
           '|---|---:|---:|---:|---:|']
    from decimal import Context,ROUND_FLOOR
    display=Context(prec=7,rounding=ROUND_FLOOR)
    for family,rows in result['families'].items():
        for row in rows:
            owners=['/'.join(map(str,row[key])) for key in ('possible_lower_owners','possible_upper_owners')]
            val=display.create_decimal(row['relative_clearance'][0])
            lines.append(f"| {family} | {row['d']} | {owners[0]} | {owners[1]} | {val:.6E} |")
    return lines

def continuum26():
    """Evaluate the stated conditional headroom model separately from the shell certificates."""
    from mpmath import iv
    old=iv.dps;iv.dps=50
    try:
        one=iv.mpf(1);r=iv.exp(-iv.euler)
        T=4*r;C=2*(T-one-iv.log(3));out={}
        for tag,delta in (('0',0),('1/4',one/4)):
            panels=1024;narrow=iv.mpf(0)
            if delta:
                step=delta/panels
                def f(x):return (1+iv.log(3-2*x))/(x*(4-2*x))
                vals=[f(one-delta+j*step) for j in range(panels+1)]
                # The numerator decreases and the positive denominator increases.
                narrow=4*step*iv.mpf([sum(vals[1:]).a,sum(vals[:-1]).b])
            for a,b in ((1,4),(3,10),(7,20)):
                wide=2*r*iv.log(2*(one-delta))*b/a
                headroom=100*(T+C-narrow-wide)/T
                out[f'{a}/{b}@{tag}']=r25._w25_ticks(headroom,50)
        return dict(bits=50,percent=out,panels=1024)
    finally:iv.dps=old


def archives26():
    pins,values=r25.archives25()
    path,=(ROOT/'research').glob('Run25_RH_GRH*/receipt*.json')
    body=path.read_bytes();digest=r21.sha21(body)
    assert digest=='92cd482dfd3c15964791b100277767231fbf8eb8f8c6aa74af68b1c41d4138c3'
    obj=json.loads(body)
    assert obj['all_checks_ok'] and obj['results_sha256']==r21.sha21(r21.json21(obj['results']))
    assert obj['results_sha256']=='cd73fffb23a88f3e1e6a1c1ba14511fa468986fc58f0fb83b46705d513bd3092'
    pins[str(path.relative_to(ROOT))]=[digest,obj['results_sha256']]
    values['Run25']=obj['results']
    return pins,values


def phase_tables26(pre,post,model):
    scr=post['scores']['grids'];blocks=post['scores']['union_blocks']
    bind=next(r for r in pre['rows'] if r['N']==161615)
    def fmt(f):return f'{float(Fraction(f)):.6g}'
    def pair(v):return f'{v[0]} at {v[1]:,}'
    def sroot(q):return f'{math.sqrt(float(Fraction(q))):.5f}'
    rows=['## B. Growing primorials on physical cofactor intervals','',
          'The two requested grids differ. The archived ranges have 64 shells beginning at 4,000 and 64 beginning at 65,536. The written ranges have 100 and 32 at those two starts. Their totals are 388 and 392. The 424 distinct targets and the separate N=14,400 control were forecast together. Every high-block comparison uses the same 32 shells.','',
          'For N²<x<(N+1)² set z=⌊√N⌋. T is the number of head survivors and C is the exact repeated-incidence credit. For each prime z<q≤N the earlier cofactor clip is (a,b]=(⌊N²/q⌋,⌊(N²+2N)/q⌋]. The factorial quotient-shear identity reconstructs both endpoints and remainders. The complete composite cutoff is N. The wide range ends at N raised to 1−δ. The narrow debit counts the remaining sources exactly. At δ=0 it is identically zero.','',
          'The reported lower bound is T+C−D_narrow−ΣU. The second version uses ⌊3 C_rat,lo /4⌋, with the rational input and outward rounding inherited from Run 24. This forecast uses only N-capped primes. Its validity as credit is checked separately against the source-generated exact C for every target, then against the later physical overlap count. Uniform validity would require an inequality between these two credits.','',
          'For the exact ladder, the floor prime is the largest prime p with pᵇ≤Nᵃ. The ceiling prime is the smallest with pᵇ≥Nᵃ, including equality. At N=10,000 the quarter-root is 10 and the brackets are 7 and 11. At N=161,615 the three-tenths brackets are 31 and 37, and the seven-twentieths floor is 61. Fixed 23 and 37 comparisons were also run on the last block.','',
          '| Variant | δ | Archived 388 exact / rational positive | Written 392 exact / rational positive | High 32 exact / rational positive | Union minimum exact margin | Union minimum rational margin |',
          '|---|---:|---:|---:|---:|---:|---:|']
    variants=['quarter_floor','quarter_ceil','three_tenths_floor','three_tenths_ceil','seven_twentieths_floor',
              'tail_13_30','tail_19_30','tail_13_35','tail_19_35']
    for name in variants:
        for d in ('1/4','0'):
            v=scr['union424'][name][d]
            counts=[f"{s[name][d]['exact_credit_positive']} / {s[name][d]['safe_rational_positive']}" for s in (scr[k] for k in ('archive388','written392','high32'))]
            rows.append('| '+' | '.join([name,d,*counts,pair(v['min_margin']),pair(v['min_rat_margin'])])+' |')
    rows+=['','### Exact means and one-sided phase errors','',
           'With ρ the chosen density and w=b−a, the full-cycle mean headroom is B_mean=T+C−D_narrow−ρΣw. The signed error E=ΣU−ρΣw gives the physical lower bound B_mean−E. A signed safety ratio is meaningful alongside the sign of B_mean. The machine receipt includes it and the exact square of |E| divided by the wide-source count and by T at every shell.','',
           '| Union block | Quarter floor / ceil | Three-tenths floor / ceil | Seven-twentieths floor | Quarter floor B_mean/T min / mean | Three-tenths floor B_mean/T min / mean | Largest quarter-floor ∣E∣/√q_count / ∣E∣/√T at δ=1/4 |',
           '|---|---:|---:|---:|---:|---:|---:|']
    for a,b in UNION26:
        z=blocks[str(a)];u=z['quarter_floor']['1/4'];v=z['three_tenths_floor']['1/4']
        aset=[r['stages'] for r in pre['rows'] if a<=r['N']<=b]
        def cuts(key):return ','.join(map(str,sorted({s[key] for s in aset})))
        rows.append(f"| {a:,}–{b:,} | {cuts('quarter_floor')} / {cuts('quarter_ceil')} | {cuts('three_tenths_floor')} / {cuts('three_tenths_ceil')} | {cuts('seven_twentieths_floor')} | {fmt(u['least_mean_over_T'][0])} / {fmt(u['mean_over_T'])} | {fmt(v['least_mean_over_T'][0])} / {fmt(v['mean_over_T'])} | {sroot(u['max_norm_squared_wide'][0])} / {sroot(u['max_norm_squared_head'][0])} |")
    rows+=['','The quarter-floor mean headroom is positive on all 424 targets. Its block averages decrease on some transitions. The conditional model below uses T₀=4 exp(−γ), C₀=2(T₀−1−ln 3) and the terminal Buchstab integral for the narrow debit from Run 24. The exact full-period mean of the growing wheel has leading wide coefficient 2 exp(−γ) ln(2(1−δ))/α in units of N/ln N. This follows from the Mertens product and reciprocal-prime estimates with integer-width errors summed over the actual sources. Converting this mean to an individual-shell lower bound additionally requires control of T, C, the narrow debit and the signed phase error. [Mertens estimates](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/)','',
           '| α | δ | Model headroom as percent of T₀, outward |','|---|---|---:|']
    for k,box in model['percent'].items():
        lo,hi=box
        rows.append(f"| {k.split('@')[0]} | {k.split('@')[1]} | [{math.floor(lo*1000/(1<<50))/1000:.3f}, {math.ceil(hi*1000/(1<<50))/1000:.3f}] |")
    rows+=['','### Anchored tail placements','',
           'A core-clear cofactor hit by k distinct tail primes contributes 1−k+binom(k,2). This equals its surviving indicator at k=0,1,2. At k≥3 the overcharge is binom(k−1,2). The three signed rows below count actual placements using U_core(⌊a/d⌋,⌊b/d⌋) for tail divisor orders zero, one and two. Each divisor is coprime to the core. Exact densities and the three centered errors are retained as rationals.','',
           'If the nominal endpoint y precedes a requested core prime, taking core=min(requested core,y) keeps the comparison on P(y)#. The literal larger-core variants in the receipt instead count units for P(max(core,y))#. Each stores the number of clips in which the resulting upper count is smaller than the nominal P(y)# count. A core stays below the physical head z throughout both conventions.','',
           '| N=161,615 | y | Tail divisors | δ | Exact wheel | Depth-two upper | Extra debit | Mean headroom | Centered error by order 0 / 1 / 2 | Exact-credit margin | Rational-credit margin |',
           '|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    for name in variants[5:]:
        v=bind['variants'][name];core,y=v['core'],v['y'];nd=sum(map(len,tail_terms26(core,y)))
        for d in ('1/4','1/5','1/8','0'):
            t=v['deltas'][d];err=' / '.join(fmt(e) for e in t['layer_centered'])
            rows.append(f"| {name} | {y} | {nd} | {d} | {t['exact']} | {t['upper']} | {t['slack']} | {fmt(t['B_mean'])} | {err} | {t['margin']} | {t['rational_margin']} |")
    rows+=['','| Tail variant | δ | Union below 0.5% slack | Largest slack / exact | At N | Signed safety ratio min / max |',
           '|---|---:|---:|---:|---:|---:|']
    for v in variants[5:]:
        for d in ('1/4','0'):
            s=scr['union424'][v][d];ratio,n=s['peak_relative_slack']
            rows.append(f"| {v} | {d} | {s['sub_half_percent']}/424 | {fmt(ratio)} | {n} | {fmt(s['min_safety'][0])} / {fmt(s['max_safety'][0])} |")
    rows+=['','On the 19# core the 37# comparison has 11 divisors and the 61# comparison has 56. The depth-two full-period density is an upper estimate. The ratio exact density / upper density quantifies its tightness. For 37 and 61 these ratios are '+', '.join(fmt(Fraction(wheel26(y)[1],wheel26(y)[0])/sum(depth_density26(19,y))) for y in (37,61))+'.','',
           '| Physical replay | Wide sources at δ=0 | Cofactor addresses | Tail variant-by-source checks | Largest observed distinct tail count |',
           '|---|---:|---:|---:|---:|']
    for v in post['controls']:
        rows.append(f"| {v['N']} | {v['q']} | {v['physical_cofactor_addresses']} | {v['tail_source_checks']} | {v['max_tail_depth']} |")
    rows+=['','For every one of these clips a second computation opened the earlier physical cofactors, counted tail multiplicity and recovered all three signed layers. A separate signed core-divisor floor table reconstructed the numerator of each centered remainder from its two endpoint residues. Both agreed with the pre-sealed source vectors. The full target replay recovered all 425 prime counts, species rails and overlap credits.','',
           '### Why a fixed core eventually overcharges','',
           'Fix a core W and three distinct primes t₁,t₂,t₃ just beyond it. As soon as the growing tail includes those primes, every core-clear cofactor divisible by D=t₁t₂t₃ pays at least one unit of the depth-two upper debit. These cofactors have periodic density φ(W)/(WD). Their count on a source clip is that density times w plus a bounded error depending only on W and D.',
           '', 'Sum over √N<q≤N^(1−δ) at fixed 0≤δ<1/2. There are o(N) such primes, including at δ=0. Their reciprocal sum tends to ln(2(1−δ)). Consequently the wide debit divided by N has limit inferior at least 2φ(W) ln(2(1−δ))/(WD)>0. Meanwhile T=o(N) by first comparing the head to any fixed primorial and then increasing that primorial. The fourth-power cutoff N²+2N<(z+1)⁴ implies C≤2T and D_narrow≤3T. A fixed-core depth-two debit therefore eventually exhausts this particular lower bound. [Proof of the reciprocal-prime estimate](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/)','',
           'For the raw, unclipped expression one can say more. Put b₂(k)=1−k+binom(k,2). For any fixed finite subset L of tail primes, b₂(k)≥b₂(k_L)−1. On core-free addresses the periodic mean of this latter quantity is ρ_core(S₂(L)−S₁(L)), where S_j sums reciprocal products of j distinct primes in L. Since S₂=(S₁²−Σ1/p²)/2, this mean tends to infinity as L grows. Taking the shell limit first for each fixed L proves that the raw upper debit divided by N tends to infinity. The exact growing-wheel count is bounded by the total clip widths, which are O(N). This inference applies to the precise raw truncation evaluated here.','',
           'A way forward is to keep the measured physical phases and replace the raw truncation by an adaptive one. At upper cofactor b, the product of the j smallest eligible tail primes gives the first possible placement with j distinct contributors. Let K(b) be the last j whose product fits. Inclusion–exclusion through K(b) then recovers the exact count. The receipt records this cap per variant as a histogram over physical clips and checks it against actual multiplicities at all three control targets. A uniform Legendre proof still needs a one-sided placement estimate for the resulting debit and compatible credit bounds.']
    return rows


def write26(results,digest,full_hash):
    a=results['A1'];b=results['B_post'];next_step=results['next_moment']
    d30=a['families']['xi']['degrees'][-1]
    heat=a['heat']['-0.50']['degrees'][-1]
    worst=heat['least_relative_k']
    wall=next_step['families']['xi'][-1]
    lobe=next(r for r in results['A2']['lobes'] if r['d']==20 and r['k']==8)
    union=b['scores']['grids']['union424']['tail_19_35']['0']
    nlow=union['min_rat_margin']
    lines=['# Run 26 findings','',
           'At shift zero, all 737 tested critical values have the required sign, including all 465 for ξ. An independent formulation verifies the next coefficient directly against an interval computed from the current roots. On the Legendre side, the 19# core with the seven-twentieths tail certifies shell survival across all 424 distinct targets with the narrow band removed. Each result identifies a different requirement for continuing to arbitrary degree or shell index.','',
           '| Question | Result |','|---|---|',
           f"| Where is the tightest ξ critical value in the term normalization at degree 30? | Root {d30['kstar']} of 30, with minimum {float(d30['min_mu'][0]):.8g}. The least unnormalized value occurs at root {d30['min_v_k']}. |",
           f"| Can the degree-30 step be tested at already known roots? | Yes. The index-31 moment has relative clearance {float(wall['relative_clearance'][0]):.8g} inside its two admissible walls. |",
           '| Does negative heat cause a collision in the requested rectangle? | All eight parameter cells certify degree-21 shift zero throughout [−0.50,+0.05]. This covers the critical-value experiment through degree 20, including between sample parameters. |',
           f"| What cancels at the d=20, k=8 Hermite bottleneck? | The signed sum is {float(lobe['ratio_mass'][0]):.8g} of total absolute mass. It takes {lobe['lock_absolute_lobes']}/21 initial lobes for the absolute tail bound to certify its sign. |",
           f"| Can the growing tail handle all source primes z<q≤N? | Both the exact and the separately checked rational credit work on the full 424-shell union for the 19# core at α=0.35. Its smallest rational-credit lower bound is {nlow[0]} at N={nlow[1]:,}. |",
           '| Will a fixed core with raw depth-two inclusion–exclusion keep this property for all N? | The raw debit divided by N eventually diverges. The physical triple-hit contribution gives an elementary obstruction, even though the finite excess is small. |','',
           'The numeric receipt contains outward intervals and exact rational counts. The analytic arguments and empirical fits have their hypotheses stated alongside them.','',
           '## Next proof targets','',
           '1. **RH and quadratic-field GRH.** Let s₁<⋯<s_d be the simple negative roots of the known shift-zero polynomial. For each k form τₖ by removing the leading term of J(d,1), evaluating the remaining polynomial at sₖ and dividing its negative by sₖᵈ. The uniform target is max(0,max τₖ over even k)<γ_(d+1)<min τₖ over odd k. This puts the next polynomial on alternating sides of zero at known addresses. In reciprocal coordinates the derivative of y^(d+1)J(d+1,0)(1/y) equals (d+1)yᵈJ(d,0)(1/y). Thus a proof at these nodes can induct on d from shift zero, and Rolle transfers the result to every shift. The signed Hermite integral is a candidate for controlling the new coefficient against those two walls. The required inequality remains open at unbounded degree. [Jensen criterion and its scope](https://arxiv.org/abs/1902.07321)','',
           '2. **Legendre.** Bound the signed centered debit of the exact growing wheel on each physical shell, or give a growing-core or adaptive-depth upper bound whose excess fits the same budget. Keep the local product threshold for distinct contributors, first ownership and the narrow or zero-narrow convention explicit. The fixed-core lower obstruction below explains why an unchanged depth-two rule cannot give a uniform continuation.','',
           f"At d=20 and λ=−0.50, the smallest raw critical value is at k={heat['min_v_k']} and the term-normalized minimum is at k={heat['kstar']}. The smallest ratio of the raw value to its own λ=0 value occurs at k={','.join(map(str,worst))}. These comparisons measure finite changes between parameter values. Simplicity throughout the interval follows from the directed Taylor sign certificates. The full entire Fourier transform can have a nonreal zero at negative heat while this finite collection remains strictly real-rooted. [Rodgers and Tao](https://arxiv.org/abs/1801.05914)",'']
    jlines=crit_tables26(a)
    first=next(i for i,v in enumerate(jlines) if v.startswith('| Family | d | k | r |'))
    end=next(i for i,v in enumerate(jlines) if v.startswith('| λ | d | Minimum'))
    lines+=jlines[:first]+['<details><summary>All 737 critical values and their two normalizations</summary>','']+jlines[first:end]+['','</details>','','<details><summary>Heat scan by degree and parameter</summary>','']+jlines[end:]+['','</details>','']
    lines+=next_tables26(next_step)+['']+integral_tables26(results['A2'])+['']+macro_tables26(results['A3'])+['']
    lines+=phase_tables26(results['B_pre'],b,results['conditional_mean_model'])
    lines+=['','## Reproducibility and scientific outcomes','',
            f"Canonical results SHA-256 `{digest}`. Complete receipt SHA-256 `{full_hash}`.",
            '',f"Prospective shell seal `{results['prospective_seal']}`. The 425 forecasts, including all source-level commitments and the three replay tables, were sealed before opening the four numerical archives or any target tile. The seal was recomputed after all independent checks. [Reproduction manifest](MANIFEST_R26.md)",'',
            '| Scientific check | Outcome |','|---|---|']
    for name,val in results['gates'].items():lines.append(f"| {name} | {'Met' if val else 'Failed'} |")
    (HERE/'findings_r26_shift_zero_jensen_induction_growing_wheel_phase.md').write_text('\n'.join(lines)+'\n',encoding='utf-8')


def run26():
    lean=r25.pins25()
    pre,rows,ps=forecast26()
    seal=r21.sha21(r21.json21(pre))
    print('Prospective shell seal',seal,flush=True)
    pins,ref=archives26();pins.update(lean)
    post=post26(pre,rows,ps,ref)
    print('Physical and divisor replays complete',len(post['physical_rows']),flush=True)
    critical=crit26(ref['Run16B'],ref['Run25'])
    following=next_moment26(critical)
    integral=integral26(ref['Run25'],critical)
    print('Jensen, next-moment and Hermite certificates complete',flush=True)
    macro=macro26(ref['Run23'],ref['Run24'],ref['Run25'])
    model=continuum26()
    assert lean==r25.pins25() and r21.sha21(r21.json21(pre))==seal
    gates={}
    for track,obj in (('JENSEN',critical),('COEFFICIENT',following),('HERMITE',integral),('MACRO',macro),('PHASE',post)):
        assert all(obj['checks'].values()),(track,obj['checks'])
        marks=obj['gates'] if 'gates' in obj else {'all_next_coefficients_between_walls':obj['checks']['all_next_moments_strictly_interior']}
        for name,val in marks.items():
            key=('R26-POS-' if val else 'R26-GUARD-')+track+'-'+name.upper().replace('_','-')
            assert key not in gates
            gates[key]=bool(val)
    result=json.loads(r21.json21(dict(tier='C',inputs=pins,prospective_seal=seal,B_pre=pre,B_post=post,
             conditional_mean_model=model,A1=critical,next_moment=following,A2=integral,A3=macro,gates=gates)))
    assert r21.sha21(r21.json21(result['B_pre']))==seal
    digest=r21.sha21(r21.json21(result))
    native=dict(prospective_shells=len(rows),square_cutoff_physical_checks=sum(s['T'] for s in rows),
                source_rows=sum(b-a for a,b in (s['q_slice'] for s in rows)),
                physical_earlier_cofactor_checks=sum(v['physical_cofactor_addresses'] for v in post['controls']),
                centered_tail_rows=sum(v['tail_source_checks'] for v in post['controls']),
                macro_wave_cells=len(macro['bare'])+len(macro['joint']),
                critical_values=following['sign_cases'],critical_root_brackets=1474,
                hermite_lobe_sums=len(integral['lobes']))
    blob=r21.json21(dict(tier='C',all_checks_ok=True,results_sha256=digest,results=result,native_operator_receipts=native))+b'\n'
    (HERE/'receipt_r26_shift_zero_jensen_induction_growing_wheel_phase.json').write_bytes(blob)
    write26(result,digest,r21.sha21(blob))
    print('Canonical and full receipt SHA-256',digest,r21.sha21(blob),len(blob),flush=True)


if __name__ == '__main__':
    run26()
