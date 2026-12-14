"""Run 30. Tier C. Prospective square-shell counts and coefficient-only spectral bounds."""
import base64
import hashlib
import json
import math
import os
import sys
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parent
ROOT = RESEARCH.parent
sys.path.insert(0, str(next(RESEARCH.glob("Run29_NarrowedTarget_*"))))
import probe_r29_narrowed_spectral_spread_quartic_offset as r29

r28, r27, r26, r25, r24, r23, r22, r21, r20 = (
    r29.r28, r29.r27, r29.r26, r29.r25, r29.r24, r29.r23,
    r29.r22, r29.r21, r29.r20)

# SPECTRAL30

_BU30=1<<224


def b30_box(iv):
    a,b=map(Fraction,iv)
    return math.floor(a*_BU30),math.ceil(b*_BU30)


def b30_midrad(iv):
    l,h=iv;center=(l+h)//2
    return center,h-center


def b30_matmul(a,b):
    am,ar=a;bm,br=b;unit=_BU30
    mid=am@bm
    change=abs(am)@br+ar@(abs(bm)+br)
    return mid//unit,(change+mid%unit+unit-1)//unit


def b30_scalar_times(s,a):
    m,r=s;am,ar=a;unit=_BU30
    mid=m*am
    change=abs(m)*ar+r*(abs(am)+ar)
    return mid//unit,(change+mid%unit+unit-1)//unit


def b30_scale_div(a,s):
    am,ar=a;m,r=s;unit=_BU30
    assert m>r
    mid=(am*unit)//m
    delta=am*unit-mid*m
    bound=(delta+ar*unit+abs(mid)*r+m-r-1)//(m-r)
    return mid,bound


def b30_jacobi_basis(c):
    # Select positive rational subdiagonals purely as basis scales. The
    # signed superdiagonal compensates exactly; no sign is required on alpha.
    d=len(c)//2
    scale=1
    while scale*_BU30<max(max(-a,b) for a,b in c[1:]):scale+=scale
    v=[(a//scale,-((-b)//scale)) for a,b in c[1:]]
    diag=[v[0]]+[(a+l,b+h) for (a,b),(l,h) in zip(v[1::2],v[2::2])]
    lower=[];upper=[]
    for (a,b),(l,h) in zip(v[::2],v[1::2]):
        terms=[a*l,a*h,b*l,b*h]
        al=min(terms)//_BU30;ah=-((-max(terms))//_BU30)
        s=max(1,math.isqrt(abs((al+ah)//2)*_BU30))
        lower.append(s);upper.append((al*_BU30//s,-((-ah*_BU30)//s)))
    z=np.zeros((d,d),dtype=object)
    jm=z.copy();jr=z.copy()
    for i,(l,h) in enumerate(diag):
        jm[i,i],jr[i,i]=b30_midrad((l,h))
    for j,iv in enumerate(upper):
        jm[j+1,j]=lower[j]
        jm[j,j+1],jr[j,j+1]=b30_midrad(iv)
    I=np.eye(d,dtype=object)*_BU30
    bm=[I];br=[z]
    for i in range(d-1):
        # Removing the (i,i) entry exactly avoids dependencies with beta_i.
        dm=jm.diagonal().copy()-jm[i,i];dr=jr.diagonal().copy()+jr[i,i];dr[i]=0
        mid=dm[:,None]*bm[-1]
        rad=abs(dm[:,None])*br[-1]+dr[:,None]*(abs(bm[-1])+br[-1])
        for dest,src,off in ((slice(1,None),slice(None,-1),-1),(slice(None,-1),slice(1,None),1)):
            e=jm.diagonal(off)[:,None];f=jr.diagonal(off)[:,None]
            mid[dest]+=e*bm[-1][src]
            rad[dest]+=abs(e)*br[-1][src]+f*(abs(bm[-1][src])+br[-1][src])
        if i:
            ep,er=b30_midrad(upper[i-1]);mid-=ep*bm[-2]
            rad+=abs(ep)*br[-2]+er*(abs(bm[-2])+br[-2])
        mid2,rad2=b30_scale_div((mid//_BU30,(rad+mid%_BU30+_BU30-1)//_BU30),(lower[i],0))
        l=mid2-rad2;h=mid2+rad2
        col=np.eye(d,dtype=object)[:,i+1]*_BU30
        assert np.all(l[:,0]<=col) and np.all(col<=h[:,0])
        mid2[:,0]=col;rad2[:,0]=0
        bm.append(mid2);br.append(rad2)
    return np.stack(bm).reshape(d,d*d),np.stack(br).reshape(d,d*d)


def b30_commutant(c):
    # For V_ij=P_i(t_j), G=VV^T. Solving Gz=c1 e0 gives V^T z=w
    # since V w=c1 e0. Thus F=sum_i z_i P_i(J) has eigenvalues w_k.
    d=len(c)//2
    M,E=b30_jacobi_basis(c)
    def trace_transpose(x):
        return x.reshape(d,d,d).transpose(0,2,1).reshape(d,d*d).T
    gm,ge=b30_matmul((M,E),(trace_transpose(M),trace_transpose(E)))
    U=r28._STU;up=U//_BU30
    G=[[(int(gm[i,j]-ge[i,j])*up,int(gm[i,j]+ge[i,j])*up) for j in range(d)] for i in range(d)]
    rhs=[r28._stscale(c[0],up)]+[r28._ST0]*(d-1)
    for k in range(d):
        assert G[k][k][0]>0
        for i in range(k+1,d):
            factor=r28._stdiv(G[i][k],G[k][k])
            rhs[i]=r28._stsub(rhs[i],r28._stmul(factor,rhs[k]))
            for j in range(k+1,i+1):
                G[i][j]=r28._stsub(G[i][j],r28._stmul(factor,G[j][k]))
    z=[r28._ST0]*d
    for k in range(d-1,-1,-1):
        value=rhs[k]
        for j in range(k+1,d):
            value=r28._stsub(value,r28._stmul(G[j][k],z[j]))
        z[k]=r28._stdiv(value,G[k][k])
    coef=[b30_midrad((l//up,-((-h)//up))) for l,h in z]
    zm=np.array([x for x,y in coef],dtype=object);zr=np.array([y for x,y in coef],dtype=object)
    wm,wr=b30_matmul((zm,zr),(M,E))
    return wm.reshape(d,d),wr.reshape(d,d)


def b30_iroot(n,k):
    if n<=1:return n
    if k==2:return math.isqrt(n)
    v=1<<((n.bit_length()+k-1)//k)
    while True:
        w=((k-1)*v+n//math.prod([v]*(k-1)))//k
        if w>=v:break
        v=w
    assert math.prod([v]*k)<=n<math.prod([v+1]*k)
    return v


def b30_radical(v,k):
    shift=math.prod([_BU30]*(k-1))
    a,b=v
    assert a>=0
    l=b30_iroot(a*shift,k);h=b30_iroot(b*shift,k)
    return l,h+int(math.prod([h]*k)<b*shift)


def b30_fracbox(v):
    return Fraction(int(v[0]),_BU30),Fraction(int(v[1]),_BU30)


def b30_show(v):
    return r26.crit_format26(*b30_fracbox(v))


def b30_trace_square(X):
    # trace(X X), including both orientations of each off-diagonal pair.
    xm,xr=X
    center=int(np.sum(xm*xm.T))
    change=int(np.sum(abs(xm)*xr.T+xr*(abs(xm.T)+xr.T)))
    return max(0,(center-change)//_BU30),-((-(center+change))//_BU30)


def b30_fixed_roots(rhos,order):
    total_l=total_h=0
    for row in rhos:
        l,h=b30_fracbox(b30_box(row))
        a,b=(2*l-1,2*h-1) if order==4 else ((3*l-1)/2,(3*h-1)/2)
        m,n=max(0,a,-b),max(-a,b)
        total_l+=math.prod([m]*order);total_h+=math.prod([n]*order)
    return b30_box((total_l,total_h))


def b30_fixed_traces(d,W):
    out=[]
    for k,factor in ((2,Fraction(-(2*d+1))),(3,Fraction(-3*(2*d+1),4))):
        zm,zr=b30_scalar_times(b30_midrad(b30_box((factor,factor))),W)
        for j in range(d):zm[j,j]+=_BU30
        Z=zm,zr
        square=b30_matmul(Z,Z)
        X=square if k==2 else b30_matmul(square,Z)
        out.append(b30_trace_square(X))
    return out


def b30_degree(coeffs):
    c=[b30_box(x) for x in coeffs];d=len(c)//2
    # mean rho = 1 - (d+1/2)c1/d. Compute Y before taking powers so small
    # centered traces do not depend on subtraction of large raw moments.
    f=Fraction(2*d+1,2);mass=b30_fracbox(c[0])
    mean=b30_box((1-f*mass[1]/d,1-f*mass[0]/d))
    wm,wr=b30_commutant(c)
    fixed=b30_fixed_traces(d,(wm,wr))
    if d==1:return mean,[((0,0),(0,0),mean)]*4,fixed
    m,r=b30_midrad(b30_box((mass[0]/d,mass[1]/d)))
    ym=-wm.copy();yr=wr.copy()
    for j in range(d):ym[j,j]+=m;yr[j,j]+=r
    sf=b30_midrad(b30_box((f,f)))
    Y=b30_scalar_times(sf,(ym,yr));X=Y
    out=[]
    for p in range(1,5):
        k=2*p
        low,high=b30_trace_square(X)
        droot=b30_radical((low//d,-((-high)//d)),k)
        weight=math.prod([d-1]*(k-1))
        margin=b30_radical((low*weight//(weight+1),-((-high*weight)//(weight+1))),k)
        upper=(mean[0]+margin[0],mean[1]+margin[1])
        out.append(((low,high),droot,upper))
        if p<4:X=b30_matmul(X,Y)
    return mean,out,fixed


def b30_root_reference(rhos,mean):
    d=len(rhos);U=_BU30
    if d==1:return [(0,0)]*4
    v=[b30_box(iv) for iv in rhos]
    independent=(sum(a for a,b in v)//d,-((-sum(b for a,b in v))//d))
    assert max(independent[0],mean[0])<=min(independent[1],mean[1])
    centered=[(a-independent[1],b-independent[0]) for a,b in v]
    squares=[(max(0,a,-b)*max(0,a,-b)//U,-((-max(-a,b)*max(-a,b))//U)) for a,b in centered]
    prod=squares;out=[]
    for p in range(1,5):
        out.append((sum(a for a,b in prod),sum(b for a,b in prod)))
        if p<4:
            prod=[(a*c//U,-((-b*d0)//U)) for (a,b),(c,d0) in zip(prod,squares)]
    return out


def b1_30(old29):
    tables=old29['A_spectral']['families']
    computed={}
    # All coefficient-only solves are complete before isolated-root data enter the replay.
    for family,bank in tables.items():
        end=30 if family=='xi' else 16
        computed[family]=[b30_degree(r['c']) for r in bank['degrees'][:end]]
    seam=old29['A_crescent']['controls']['on_seam']['degrees']
    seam_grids=[b30_fixed_traces(r['d'],b30_commutant([b30_box(x) for x in r['c']]))[1] for r in seam]
    output={};total=0;horizons={};fixed_summary={}
    for family,values in computed.items():
        degrees=[];counts=[[] for _ in range(4)];last=[None]*4
        for i,((mean,rows,(fixed,sixth)),arch) in enumerate(zip(values,tables[family]['degrees'])):
            d=i+1;assert arch['d']==d
            control=b30_root_reference(arch['rho'],mean)
            peak=tuple(map(Fraction,arch['max_rho']));powers=[]
            for j,((moment,norm,upper),ref) in enumerate(zip(rows,control,strict=True)):
                assert max(moment[0],ref[0])<=min(moment[1],ref[1]),(family,d,j,moment,ref)
                uf=b30_fracbox(upper);nf=b30_fracbox(norm)
                assert uf[1]>=peak[0]
                assert uf[1]<1 or uf[0]>=1
                if uf[1]<1:counts[j].append(d)
                growth=None;change=None
                if last[j] is not None:
                    l,h=last[j];change=r26.crit_format26(nf[0]-h,nf[1]-l)
                    if l>0:growth=r26.crit_format26(nf[0]/h,nf[1]/l)
                last[j]=nf
                powers.append(dict(p=j+1,trace=b30_show(moment),root_control=b30_show(ref),centered_norm=b30_show(norm),
                                   upper=b30_show(upper),upper_over_max=r26.crit_format26(uf[0]/peak[1],uf[1]/peak[0]),
                                   norm_successive_difference=change,norm_successive_ratio=growth,certifies=uf[1]<1))
                total+=1
            if 'centered_max_upper' in arch:
                lo,hi=map(Fraction,arch['centered_max_upper'])
                a,b=b30_fracbox(rows[0][2]);assert max(a,lo)<=min(b,hi)
            root_min=(min(Fraction(x[0]) for x in arch['rho']),min(Fraction(x[1]) for x in arch['rho']))
            ml,mh=b30_fracbox(mean)
            limiting=(max(peak[0],2*ml-root_min[1]),max(peak[1],2*mh-root_min[0]))
            obstruction=2*ml-root_min[1]>=1
            assert obstruction or 2*mh-root_min[0]<1
            replay=b30_fixed_roots(arch['rho'],4)
            assert max(fixed[0],replay[0])<=min(fixed[1],replay[1])
            cert=fixed[1]<_BU30
            assert cert or fixed[0]>=_BU30
            fl,fh=b30_fracbox(b30_radical(fixed,4))
            enclosure=r26.crit_format26((1-fh)/2,(1+fh)/2)
            sixth_row=b30_sixth_replay(sixth,arch)
            degrees.append(dict(d=d,mean=b30_show(mean),max_rho=arch['max_rho'],powers=powers,
                                even_order_limit_root_control=r26.crit_format26(*limiting),
                                centered_all_even_obstruction=obstruction,fixed_quartic=b30_show(fixed),
                                fixed_quartic_root_control=b30_show(replay),fixed_rho_range=enclosure,
                                fixed_certifies=cert,signed_sextic=sixth_row))
        horizons[family]=[]
        for j,ds in enumerate(counts):
            end=next((i-1 for i in range(1,len(degrees)+1) if i not in ds),len(degrees))
            trend=[row['powers'][j]['norm_successive_difference'] for row in degrees[1:]]
            count_up=sum(Fraction(l)>0 for l,h in trend);count_down=sum(Fraction(h)<0 for l,h in trend)
            horizons[family].append(dict(p=j+1,certified=ds,highest=max(ds,default=0),consecutive=end,
                                         norm_increasing_steps=count_up,norm_decreasing_steps=count_down,
                                         norm_unresolved_steps=len(trend)-count_up-count_down,
                                         tested_through=len(degrees)))
        output[family]=degrees
        fixed_summary[family]=dict(certified=[r['d'] for r in degrees if r['fixed_certifies']],
                                   obstructed_all_mean_centered=[r['d'] for r in degrees if r['centered_all_even_obstruction']],
                                   sextic_certified=[r['d'] for r in degrees if r['signed_sextic']['certifies']],
                                   maximum_sextic_upper=max((r['signed_sextic']['trace'][1] for r in degrees),key=Fraction),
                                   maximum_trace_upper=max((r['fixed_quartic'][1] for r in degrees),key=Fraction))
    assert total==248 and horizons['xi'][0]['consecutive']==10
    # Poles 1 and 3 with residues 2 and -1 have negative Jacobi off-diagonal
    # product. Their velocities are -4 and 7/2, and every two-point sharp bound is exact.
    control_c=[[str(v),str(v)] for v in (1,-1,8,-3)]
    test_mean,control,fixed_control=b30_degree(control_c)
    assert test_mean[0]<=-_BU30//4<=test_mean[1]
    for j,(mom,norm,upper) in enumerate(control,1):
        exact=2*math.prod([Fraction(15,4)]*(2*j))
        assert b30_fracbox(mom)[0]<=exact<=b30_fracbox(mom)[1]
        assert upper[0]<=7*_BU30//2<=upper[1]
    assert fixed_control[0][0]<=(9*9*9*9+6*6*6*6)*_BU30<=fixed_control[0][1]
    signed_test=b30_fixed_roots([['-4','-4'],['3.5','3.5']],6)
    assert max(signed_test[0],fixed_control[1][0])<=min(signed_test[1],fixed_control[1][1])
    on=[b30_sixth_replay(iv,r) for iv,r in zip(seam_grids,seam,strict=True)]
    return dict(families=output,horizons=horizons,fixed_summary=fixed_summary,count=total,seam_sextic=on,
                checks={'all_248_independent_root_overlaps':total==248,'reproduces_Xi_variance_horizon':True,
                        'positive_Gram_pivots_and_exact_radical_brackets':True,'negative_residue_control':True,
                        'all_62_fixed_center_quartics_replayed':sum(map(len,output.values()))==62,
                        'all_97_signed_sextics_replayed':sum(map(len,output.values()))+len(on)==97},
                gates={'xi_L4_beats_variance':horizons['xi'][1]['consecutive']>10,
                       'xi_L6_beats_variance':horizons['xi'][2]['consecutive']>10,
                       'xi_L8_beats_variance':horizons['xi'][3]['consecutive']>10,
                       'xi_L8_all_30_tested_degrees':horizons['xi'][3]['consecutive']==30,
                       'fixed_center_quartic_all_62':all(len(v['certified'])==len(output[k]) for k,v in fixed_summary.items()),
                       'signed_sextic_all_62':all(len(v['sextic_certified'])==len(output[k]) for k,v in fixed_summary.items()),
                       'signed_sextic_all_35_on_seam':all(r['certifies'] for r in on),
                       'qi_all_even_obstruction_present':bool(fixed_summary['zeta_Qi']['obstructed_all_mean_centered'])})


def b30_sixth_replay(iv,row):
    replay=b30_fixed_roots(row['rho'],6)
    assert max(replay[0],iv[0])<=min(replay[1],iv[1])
    cert=iv[1]<_BU30
    assert cert or iv[0]>=_BU30
    fl,fh=b30_fracbox(b30_radical(iv,6))
    return dict(d=row['d'],trace=b30_show(iv),root_control=b30_show(replay),certifies=cert,
                rho_range=r26.crit_format26((1-2*fh)/3,(1+2*fh)/3))


def b1_text30(a):
    fmt=lambda v:format(float(v[0]),'.7g')
    lines=['## B1. Sharp one-outlier ceilings from the coefficient data','',
           'Let J be the real tridiagonal matrix built from the certified S-fraction and m=c₁ its mass. Choose positive rational subdiagonals freely and compensate each superdiagonal to keep its signed Jacobi product α. This permits negative residues. The polynomial recurrence gives Pᵢ(J)e₀=eᵢ. The uniform Gram Gᵢⱼ=tr(Pᵢ(J)Pⱼ(J)) is a Gram matrix for the Newton trace form. Its certified positive pivots imply simple real poles: repeated nodes reduce its rank, and a nonreal conjugate pair makes the quadratic form indefinite by real polynomial interpolation. Solve Gz=me₀ and form W=ΣzᵢPᵢ(J). At the simple nodes tₖ the square evaluation matrix Vᵢₖ=Pᵢ(tₖ) satisfies G=VVᵀ and Vw=me₀, so Vᵀz=w. Thus the eigenvalues of W are the individual residues.',
           '',
           'Set f=d+1/2 and Y=f[(m/d)I−W]. Since ρₖ=1−f wₖ, the exact centered traces are S₂ₚ=tr((Yᵖ)²). Once all coefficient-only solves were complete, the archived isolated-root intervals supplied a separate direct sum for all 248 traces. A signed control with poles 1 and 3 and residues 2 and −1 recovers the exact ceiling 7/2 for every order. At d=1 the centered traces vanish and the ceiling is exactly the mean. At d>1, if the largest deviation is a, the other deviations have mean −a/(d−1). Convexity gives S₂ₚ≥a²ᵖ[1+(d−1)¹⁻²ᵖ], attained when all the other deviations are equal. Integer radicals give directed endpoints for each resulting ceiling.',
           '','| Family | Tested through | Centered order | Highest certified | Consecutive from d=1 | Norm increases / decreases / unresolved |','|---|---:|---:|---:|---:|---|']
    for name,rows in a['horizons'].items():
        for row in rows:
            lines.append(f"| {name} | {row['tested_through']} | {2*row['p']} | {row['highest']} | {row['consecutive']} | {row['norm_increasing_steps']} / {row['norm_decreasing_steps']} / {row['norm_unresolved_steps']} |")
    lines+=['','Each cell gives the normalized centered moment (S₂ₚ/d)^(1/(2p)), the ceiling U₂ₚ and its ratio to the actual maximum, in that order. The receipt includes directed bounds on each successive-degree difference and growth ratio.','',
            '| Family | d | Max ρ | Order 2 | Order 4 | Order 6 | Order 8 |','|---|---:|---:|---|---|---|---|']
    for name,rows in a['families'].items():
        for row in rows:
            cols=[', '.join(fmt(q[k]) for k in ('centered_norm','upper','upper_over_max')) for q in row['powers']]
            lines.append('| '+' | '.join([name,str(row['d']),fmt(row['max_rho'])]+cols)+' |')
    last=a['families']['xi'][-1]
    lines+=['','For fixed d the ceilings tend to μ+max|ρ−μ|, equivalently max(max ρ, 2μ−min ρ). At ξ degree '+str(last['d'])+' the independent root intervals place this limit at '+fmt(last['even_order_limit_root_control'])+', while the actual maximum is '+fmt(last['max_rho'])+'. A horizon equal to the last tested degree leaves subsequent degrees untested.']
    lines+=['','### Fixed-center quartic certificate','',
            'From the same coefficient matrix form Z=I−(2d+1)W, whose eigenvalues are 2ρₖ−1. The condition tr(Z⁴)<1 forces 0<ρₖ<1 at every slot. It supplies a stronger, two-sided baseline test. The corrected seam gate itself requires ρₖ<1 and allows negative values. Each quartic below was computed before the separate isolated-root replay.',
            '',
            'The convexity argument also applies after changing signs. Thus every sharp mean-centered even ceiling is at least 2μ−min ρ, including every finite order. At degrees where that number reaches 1, a fixed center can still certify the interval.','',
            '| Family | Tested | Fixed quartic passes | Largest quartic upper | Degrees obstructed at every mean-centered even order |',
            '|---|---:|---:|---:|---|']
    for family,summary in a['fixed_summary'].items():
        obstruction=', '.join(map(str,summary['obstructed_all_mean_centered'])) or 'none'
        lines.append(f"| {family} | {len(a['families'][family])} | {len(summary['certified'])} | {float(summary['maximum_trace_upper']):.8g} | {obstruction} |")
    lines+=['','The signed alternative uses Z=(3ρ−I)/2, computed as I−3(2d+1)W/4. Its sufficient condition tr(Z⁶)<1 guarantees −1/3<ρₖ<1, admitting negative velocities. All 97 coefficient-only traces were compared with separate sums over the Run 29 root enclosures. This fixed shift is selected from earlier diagnostics, so these are finite certificates on those spectra.','',
            '| Family | Tested | Signed sextic passes | Largest sextic upper |','|---|---:|---:|---:|']
    for family,summary in a['fixed_summary'].items():
        lines.append(f"| {family} | {len(a['families'][family])} | {len(summary['sextic_certified'])} | {float(summary['maximum_sextic_upper']):.8g} |")
    on=a['seam_sextic'];largest=max(Fraction(r['trace'][1]) for r in on)
    lines.append(f"| On-seam control | {len(on)} | {sum(r['certifies'] for r in on)} | {float(largest):.8g} |")
    return lines

# QDTABLE30

def _qd_iv30(v):
    return tuple(map(Fraction,v))


def _qd_sum30(a,b):
    return a[0]+b[0],a[1]+b[1]


def _qd_diff30(a,b):
    return a[0]-b[1],a[1]-b[0]


def _qd_sign30(a):
    if a[0]>0:return 1
    if a[1]<0:return -1
    raise ArithmeticError('undecided directed qd comparison')


def _qd_text30(x):
    return r26._i26_out(x,26)


def _qd_ratio30(x,y):
    assert x[0]>0 and y[0]>0
    return x[0]/y[1],x[1]/y[0]


def _qd_back30(c):
    """Return denominator and proper numerator for the generating series in z/R."""
    R=1
    while max(max(map(abs,v)) for v in c[1:])>R:R+=R
    p=[r28._ST1];q=[r28._ST1]
    for lo,hi in reversed(c[1:]):
        step=r28._stbox((lo/R,hi/R))
        dest=list(q)+[r28._ST0]*max(0,1+len(p)-len(q))
        for j,v in enumerate(p,1):
            dest[j]=r28._stsub(dest[j],r28._stmul(step,v))
        p,q=q,dest
    return R,q,[r28._stmul(r28._stbox(c[0]),v) for v in p]


def _qd_meet30(q,p,den,num):
    assert len(q)==len(den) and len(p)==len(num)
    assert all(r28._stmeet(a,b) for a,b in zip(q+p,den+num,strict=True))


def _qd_atomic30(row,c):
    # Insert each pole in the actual rational partial fraction. These coefficients
    # are independent of the S-fraction; the mass comes from the heat spectrum.
    R,q,p=_qd_back30(c)
    den=[r28._ST1];num=[]
    d=row['d']
    for sx,rv in zip(row['s'],row['rho'],strict=True):
        a,b=_qd_iv30(sx);l,h=_qd_iv30(rv)
        pole=r28._stbox((-b/R,-a/R));weight=r28._stbox((2*(1-h)/(2*d+1),2*(1-l)/(2*d+1)))
        next_den=den[:]+[r28._ST0];next_num=num[:]+[r28._ST0]
        for j,v in enumerate(den):
            next_den[j+1]=r28._stsub(next_den[j+1],r28._stmul(pole,v))
            next_num[j]=r28._stadd(next_num[j],r28._stmul(weight,v))
        for j,v in enumerate(num):
            next_num[j+1]=r28._stsub(next_num[j+1],r28._stmul(pole,v))
        den,num=next_den,next_num
    _qd_meet30(q,p,den,num)


def _qd_family30(degrees):
    if len(degrees)<2:raise ValueError('two successive degrees are needed')
    out=[];previous=None
    base=_qd_iv30(degrees[0]['c'][1])
    failures={};sign_counts={};first={}
    def record(label,d,j,iv,desired):
        sig=_qd_sign30(iv)
        counts=sign_counts.setdefault(label,[0,0])
        counts[int(sig>0)]+=1
        if sig!=desired:
            failures[label]=failures.get(label,0)+1
            first.setdefault(label,dict(d=d,j=j,difference=_qd_text30(iv)))
        return sig
    for row in degrees:
        d=row['d'];c=list(map(_qd_iv30,row['c']))
        assert d==len(out)+1 and len(c)==2*d and all(v[0]>0 for v in c)
        _qd_atomic30(row,c)
        order=sorted(range(2*d),key=lambda j:c[j][0])
        assert all(c[i][1]<c[j][0] for i,j in zip(order,order[1:]))
        assert [i+1 for i in order]==row['c_order']
        min_even=next(i for i in order if i%2);max_even=next(i for i in reversed(order) if i%2)
        odd,even,cross=[],[],[]
        for j in range(2,2*d-1):
            diff=_qd_diff30(c[j+1],c[j-1])
            key='odd_within_decreases' if j%2 else 'even_within_increases'
            sg=record(key,d,j,diff,-1 if j%2 else 1)
            (odd if j%2 else even).append([j,sg,_qd_text30(diff)])
        item=dict(d=d,min_even_index=min_even+1,max_even_index=max_even+1,
                  min_even=_qd_text30(c[min_even]),max_even=_qd_text30(c[max_even]),
                  odd_adjacent=odd,even_adjacent=even,shift_from_preceding=cross)
        if previous is not None:
            base_test=_qd_diff30(c[min_even],base)
            record('all_even_above_degree_one',d,min_even+1,base_test,1)
            item['min_even_minus_c2_at_d1']=_qd_text30(base_test)
            for j,(new,old) in enumerate(zip(c[:len(previous)],previous,strict=True),1):
                key='mass_shift_positive' if j==1 else ('even_shift_positive' if j%2==0 else 'odd_higher_shift_negative')
                diff=_qd_diff30(new,old);sg=record(key,d-1,j,diff,-1 if j>=3 and j%2 else 1)
                cross.append([j,sg,_qd_text30(diff)])
            ratio=_qd_ratio30(c[-2],previous[-2])
            square=(ratio[0]*ratio[0],ratio[1]*ratio[1])
            delta=(d*square[0]*square[0]-(d-1),d*square[1]*square[1]-(d-1))
            sign=_qd_sign30(delta)
            if d>=3:record('diagonal_above_quarter_comparator',d-1,2*d-3,delta,1)
            item['penultimate_ratio']=list(map(str,ratio))
            item['fourth_power_difference']=_qd_text30(delta)
            item['above_quarter_comparator']=sign>0
            item['from_mass_boundary']=d==2
        out.append(item);previous=c
    ratios=[v for v in out[2:] if not v['above_quarter_comparator']]
    start=max([v['d'] for v in ratios]+[2])
    start_iv=_qd_iv30(degrees[start-1]['c'][-2])
    end_iv=_qd_iv30(degrees[-1]['c'][-2])
    # Multiplying the strict finite chain gives c(D)^4 D > c(start)^4 start.
    l=end_iv[0]*end_iv[0];h=start_iv[1]*start_iv[1]
    strict=start<len(out)
    if strict:assert len(out)*l*l>start*h*h
    growing_columns=all(sign_counts[key][0]==0 for key in ('mass_shift_positive','even_shift_positive','odd_higher_shift_negative'))
    if growing_columns:
        for row in degrees:
            for j,v in enumerate(row['c'],1):
                birth=(j+1)//2
                if row['d']>birth:
                    assert Fraction(v[0])>Fraction(degrees[birth-1]['c'][j-1][1])
    return dict(degrees=out,negative_positive_counts=sign_counts,failures=failures,first_failures=first,
                d1_even_reference=list(map(str,base)),quarter_failures_transition_from=[v['d']-1 for v in ratios],
                finite_chain_start=start,finite_chain_end=len(out),nonempty_quarter_tail=strict,
                all_existing_columns_increase=growing_columns)


def _qd_vieta30(xi):
    gamma=[(Fraction(1),Fraction(1))]
    for d,row in enumerate(xi[:36],1):
        assert row['d']==d
        low=high=Fraction(1)
        for v in row['s']:
            a,b=_qd_iv30(v)
            assert b<0
            low*=-b;high*=-a
        # gamma_d/gamma_0 is the inverse product of the positive pole coordinates.
        # Compact each outward product before combining moment ratios across
        # degrees; the originals have a common root denominator per family.
        gamma.append(_qd_iv30(r26._i26_out((1/high,1/low),90)))
    return gamma


def _qd_control30(controls,xi):
    g=_qd_vieta30(xi);out={}
    for name,trial in controls.items():
        alpha,beta=Fraction(trial['alpha']),Fraction(trial['beta'])
        bank=[]
        for j,v in enumerate(g):
            if j:v=_qd_sum30(v,r27.v27_scale(j*alpha,g[j-1]))
            if j>1:v=_qd_sum30(v,r27.v27_scale(j*(j-1)*beta,g[j-2]))
            bank.append(v)
        rows=[]
        for rec in trial['degrees']:
            d=rec['d'];c=list(map(_qd_iv30,rec['c']))
            R,q,p=_qd_back30(c)
            # Signed control polynomials come directly from the perturbed coefficient
            # bank, also when some spectral poles lie off the real line.
            norm=[r27.v27_div(v,bank[d]) for v in bank[:d+2]]
            norm[d]=(Fraction(1),Fraction(1))
            den=[r28._ST1];num=[];scale=1
            for j in range(1,d+1):
                m=norm[d-j]
                a,b=_qd_diff30(norm[d-j+1],r27.v27_mul(norm[d+1],m))
                f=Fraction(math.comb(d,j)*(1 if j%2 else -1),scale)
                num.append(r28._stbox(r27.v27_scale(f,(a,b))))
                den.append(r28._stbox(r27.v27_scale(-f/R,m)))
                scale*=R
            _qd_meet30(q,p,den,num)
            neg_steps=[i for i,v in enumerate(c,1) if _qd_sign30(v)<0]
            real=list(map(_qd_iv30,rec['root_intervals']));velocity=list(map(_qd_iv30,rec['rho']))
            assert len(velocity)==len(real)==d-rec['nonreal']
            neg=sum(_qd_sign30(v)<0 for v in real);pos=len(real)-neg
            off=[i for i,v in enumerate(velocity,1) if _qd_sign30((v[0]-1,v[1]-1))>0]
            backwards=[i for i,v in enumerate(velocity,1) if _qd_sign30(v)<0]
            assert neg_steps==rec['negative_steps'] and off==rec['upper_alarm_indices']
            assert neg==rec['negative_real'] and pos==rec['positive_real'] and backwards==rec['negative_velocity_indices']
            support=neg==d
            # The forall over d ordered velocities requires a wholly real spectrum.
            corrected=not neg_steps and len(real)==d and not off
            rows.append(dict(d=d,negative_steps=neg_steps,real_speeds_above_one=off,negative_speeds=backwards,
                             negative_poles_in_s=neg,positive_poles_in_s=pos,nonreal=d-len(real),
                             complete_negative_support=support,corrected_all_d_gate=corrected))
        first=lambda f:next((r['d'] for r in rows if f(r)),None)
        out[name]=dict(rows=rows,passed_degrees=sum(r['corrected_all_d_gate'] for r in rows),
                       first_corrected_failure=first(lambda r:not r['corrected_all_d_gate']),
                       first_negative_c=first(lambda r:r['negative_steps']),
                       first_real_speed_above_one=first(lambda r:r['real_speeds_above_one']),
                       first_positive_root=first(lambda r:r['positive_poles_in_s']),
                       first_nonreal=first(lambda r:r['nonreal']),
                       negative_speed_total=sum(len(r['negative_speeds']) for r in rows))
    return out


def b2_30(old29):
    spectra=old29['A_spectral']['families']
    fam={k:_qd_family30(v['degrees']) for k,v in spectra.items()}
    controls=_qd_control30(old29['A_crescent']['controls'],spectra['xi']['degrees'])
    checks={'all_3094_baseline_steps_backward_continuants':sum(sum(2*r['d'] for r in v['degrees']) for v in fam.values())==3094,
            'all_175_control_rows_backward_continuants':sum(len(v['rows']) for v in controls.values())==175,
            'all_within_and_cross_comparisons_strictly_resolved':True,
            'all_census_positions_agree_with_independent_archived_order':True}
    gates={k+'_'+p:v['failures'].get(p,0)==0 for k,v in fam.items() for p in v['negative_positive_counts']}
    gates.update({k+'_all_existing_columns_increase':v['all_existing_columns_increase'] for k,v in fam.items()})
    # The rounded number in the prompt is a second concrete comparator.
    xi=fam['xi'];rounded=Fraction('43.28')
    literal=all(Fraction(row['min_even'][0])>rounded for row in xi['degrees'][1:])
    gates.update(xi_even_above_literal_43_28_at_d2_through_50=literal,
                 corrected_on_seam_all_35_degrees=controls['on_seam']['passed_degrees']==35,
                 all_four_off_seam_detected=all(v['first_corrected_failure'] is not None for k,v in controls.items() if k!='on_seam'))
    return dict(families=fam,controls=controls,checks=checks,gates=gates)


def b2_text30(section):
    text=['## B2. Ordering of the S-fraction coefficients','',
          'Every order comparison uses disjoint directed intervals. The independent check reconstructs both polynomials backwards from each S-fraction. For the 82 baseline degree rows, a second numerator and denominator are built directly by inserting each certified positive pole and its heat-derived residue into the partial fraction. For every degree of each injected control the second construction instead uses the transformed Taylor coefficient ratios, obtained by Vieta products of the unmodified ξ root intervals. This covers the real-axis pair and the quartets after nonreal roots enter. The receipt records each signed within-degree and cross-degree difference.','',
          '| Family | Test | Negative differences | Positive differences | First failure (degree, coefficient index) |',
          '|---|---|---:|---:|---|']
    for name,fam in section['families'].items():
        for key,(n,p) in fam['negative_positive_counts'].items():
            f=fam['first_failures'].get(key);bad='—' if f is None else f"({f['d']}, {f['j']})"
            text.append(f'| {name} | {key} | {n} | {p} | {bad} |')
    text+=['','Within a degree the signed difference is $c_{j+2}-c_j$. Across adjacent degrees it is $c_j(d+1)-c_j(d)$, labeled by the starting d. Each degree has its own Jensen numerator and denominator. A general quotient-difference recurrence relating these rows would require a separate identity. The mass c₁ has its own row. The quarter-power test uses the exact sign of (d+1)r⁴−d for the positive ratio $r=c_{2d+1}(d+1)/c_{2d-1}(d)$. The d=1→2 transition divides by the mass and is excluded from the higher-step induction.','',
           '| Family | d | Minimum / maximum even index | Minimum even | Strictly above c₂(1)? | Penultimate ratio from d−1 | Above quarter comparator? |',
           '|---|---:|---|---:|---|---:|---|']
    tail_notes=[]
    for name,fam in section['families'].items():
        for v in fam['degrees'][1:]:
            ratio=float(Fraction(v['penultimate_ratio'][0]));above=Fraction(v['min_even_minus_c2_at_d1'][0])>0
            text.append(f"| {name} | {v['d']} | {v['min_even_index']} / {v['max_even_index']} | {float(v['min_even'][0]):.8g} | {above} | {ratio:.9g} | {v['above_quarter_comparator']} |")
        if fam['nonempty_quarter_tail']:
            start=fam['finite_chain_start'];end=fam['finite_chain_end']
            tail_notes+=['',f'For {name}, multiplying the certified ratios from degree {start} through {end} gives $c_{{2D-1}}(D)>c_{{{2*start-1}}}({start})({start}/D)^{{1/4}}$ for {start}<D≤{end}. Extending the diagonal comparison to every later degree would extend this bound by induction.']
    text+=tail_notes
    names=[k for k,v in section['families'].items() if v['all_existing_columns_increase']]
    if names:
        text+=['','All fixed-index columns increase across the tested degrees for '+', '.join(names)+
               '. This reduces a possible induction to two new entries per degree. At degree m the odd column starts at the penultimate coefficient $c_{2m-1}(m)$, and the even column starts at $c_{2m}(m)$. If those two initial values are positive for every m and existing columns never decrease, positivity passes to every row. The finite tables check each entry against its own initial value.']
    text+=['','## B2. Corrected seam gate','',
           'The corrected gate requires positive S-fraction coefficients and every real speed below one on a complete real spectrum. Negative velocity is permitted. An off-real pole leaves some velocity comparisons undefined, so the receipt lists the support and velocity alarms individually.','',
           '| Control | Passing degrees / 35 | First failed gate | First negative c | First real speed >1 | First positive root | First nonreal root | Negative speeds |',
           '|---|---:|---:|---:|---:|---:|---:|---:|']
    for key,v in section['controls'].items():
        values=[v[k] or '—' for k in ('first_corrected_failure','first_negative_c','first_real_speed_above_one','first_positive_root','first_nonreal')]
        text.append('| '+' | '.join(map(str,[key,v['passed_degrees'],*values,v['negative_speed_total']]))+' |')
    return text

# SELBERG30
def _a2_levels30(n,y):
    cap=math.prod(p for p in r27.alphabet27(y) if p>19)
    return {key:min(cap,r20.split20(n,b-a,b)) for key,a,b in [('1/4',1,4),('3/10',3,10),('1/3',1,3)]}


@lru_cache(maxsize=None)
def _a2_chart30(y,z,D):
    primes=[p for p in r27.alphabet27(y) if 19<p<=D]
    # The measured growing levels have singleton support. At the next product
    # birth the same union algebra uses the general squarefree divisor weights.
    if len(primes)>=2 and primes[0]*primes[1]<=D:
        A,by_subset,union=r29._product_chart29(y,D)
        lam={math.prod(p for j,p in enumerate(primes) if mask&(1<<j)):v for mask,v in by_subset.items()}
        stage=r29.wheel_chart29(y,z)
        W=stage['period']
        quadratic_density=sum((Fraction(v,d) for d,v in union.items()),Fraction())/(A*A)
        core_density=math.prod(Fraction(p-1,p) for p in r27.alphabet27(19))
        rho=core_density*quadratic_density*(1-Fraction(stage['linear'])+Fraction(stage['quadratic']))
        num=W*A*A*rho
        assert lam[1]==A and num.denominator==1
        return dict(A=A,den=A*A,lam=lam,union=union,rho=rho,wnum=int(num),W=W,mid=stage['mid'])
    B=1
    for t in r27.alphabet27(max(D,2)):
        v=t
        while any((p-1)%v==0 for p in primes):B*=t;v*=t
    A=B+sum(B//(p-1) for p in primes)
    lam={1:A};lam.update({p:-p*(B//(p-1)) for p in primes})
    union={}
    for h,s in lam.items():
        for k,t in lam.items():
            m=h if h==k else h*k
            union[m]=union.get(m,0)+s*t
    union={k:v for k,v in union.items() if v}
    mid=r29.wheel_chart29(y,z)['mid'];core=r27.alphabet27(19)
    stage=r29.wheel_chart29(y,z);W=stage['period'];rho0=math.prod(Fraction(p-1,p) for p in core)
    theta=1-Fraction(stage['linear'])+Fraction(stage['quadratic'])
    rho=rho0*Fraction(B,A)*theta;den=A*A;num=W*den*rho
    assert num.denominator==1 and sum((Fraction(v,h) for h,v in union.items()),Fraction())/den==Fraction(B,A)
    orig,weights,_=r29._product_chart29(y,D)
    assert weights[0]==orig
    assert all(weights[1<<j]*A==lam[p]*orig for j,p in enumerate(primes))
    return dict(A=A,den=den,lam=lam,union=union,rho=rho,wnum=int(num),W=W,mid=mid)


def _a2_physical30(row,ps):
    n=row['N'];q,a,b,owner,u=r29._product_carrier29(n,ps)
    ys={v['y'] for v in row['rungs'].values()}
    levels={tag:_a2_levels30(n,r['y']) for tag,r in row['rungs'].items()}
    cuts={v for sched in levels.values() for v in sched.values()}
    total=np.zeros(len(u),np.int16);head={};hits={}
    for p0 in ps[ps.searchsorted(19,'right'):ps.searchsorted(row['z'],'right')]:
        p=int(p0);pulse=np.asarray(r29.b_pulse_z(u,p),np.int16);total+=pulse
        if p<=max(cuts):hits[p]=pulse.astype(bool)
        if p in ys:head[p]=total.copy()
    result={};witness={}
    for tag,r in row['rungs'].items():
        y=r['y'];k=total-head[y];beta=(k-1)*(k-2)//2
        o1=np.bincount(owner,beta*(head[y]==0),minlength=len(q)).astype(np.int64)
        assert int(o1.sum())==r['upper'] and r27.compressed27(o1)==r['source_hash']
        for schedule,D in levels[tag].items():
            chart=_a2_chart30(y,row['z'],D);A=chart['A']
            terms=chart['lam'];scale=A*A
            # Number of active tail hits is small; use exact integer pattern values before squaring.
            mask_dtype=np.uint32 if len(terms)-1<=32 else (np.uint64 if len(terms)-1<=64 else object)
            mask=np.zeros(len(u),mask_dtype)
            for i,d in enumerate(terms):
                if d!=1:
                    fires=hits[d] if d in hits else r29.b_pulse_z(u,d)!=0
                    mask|=fires.astype(mask_dtype)<<(i-1)
            stated=(head[y]!=0)&(beta>0)
            ids,inverse=np.unique(mask[stated],return_inverse=True)
            tail=list(terms.values())[1:];values=[]
            for bm in ids.tolist():
                v=A+sum(t for i,t in enumerate(tail) if bm&(1<<i));values.append(v*v)
            extra=[0]*len(q)
            for src,j,weight in zip(owner[stated].tolist(),inverse.tolist(),beta[stated].tolist(),strict=True):
                extra[src]+=values[j]*weight
            local=[scale*int(v)+e for v,e in zip(o1,extra,strict=True)]
            upper=sum(local)
            assert min(extra)>=0
            result[tag,schedule]=(D,upper)
            if n in (14400,100000,161615,250000,500000):witness[tag,schedule]=local
    return result,witness


def _a2_support30(chart,cap):
    # A modulus is represented by its integer product and an index into the exact weight list.
    core=r28.divisors28(r27.alphabet27(19),cap)
    mid=chart['mid'];terms=[(1,1)]+[(p,-1) for p in mid]+[(p*t,1) for p,t in combinations(mid,2)]
    terms.sort();m=np.array([v for v,s in terms],np.int64);neg=np.array([int(s<0) for v,s in terms],np.int64)
    unions=tuple(chart['union'].items())
    bit=max(1,(2*len(unions)-1).bit_length())
    scales=[(c*h,i,cs<0) for i,(h,t) in enumerate(unions) for c,cs in core if c*h<=cap]
    ends=m.searchsorted(cap//np.array([s for s,i,v in scales],np.int64),'right')
    arr=np.empty(int(ends.sum()),np.int64);o=0
    for (s,i,minus),end in zip(scales,ends,strict=True):
        end=int(end)
        arr[o:o+end]=((s*m[:end])<<bit)+(i+i)+(neg[:end]^int(minus));o+=end
    arr.sort()
    coeff=[w for _,v in unions for w in (v,-v)]
    return arr,bit,coeff


def _a2_prefix30(chart,cuts):
    codes,bit,coeff=_a2_support30(chart,int(cuts[-1]))
    ends=codes.searchsorted((cuts+1)<<bit)
    stops,inv=np.unique(ends,return_inverse=True);values=[0]*len(stops)
    W=chart['W'];mask=(1<<bit)-1;total=0
    for base in range(0,len(codes),40000):
        end=min(len(codes),base+40000);s=codes[base:end];lo,hi=stops.searchsorted([base,end],'right')
        if lo==hi:
            total+=sum(coeff[x&mask]*(W//(x>>bit)) for x in s.tolist())
        else:
            vals=np.asarray([coeff[x&mask]*(W//(x>>bit)) for x in s.tolist()],dtype=object)
            vals[0]+=total
            vals=np.cumsum(vals)
            values[lo:hi]=vals[stops[lo:hi]-base-1].tolist()
            total=vals[-1]
    # stops beginning at 0 require no events; their pre-allocated value remains 0.
    assert stops[-1]==len(codes) and values[-1]==total
    return values,inv,ends,len(codes)


def _a2_dense30(n,q,chart):
    U=r24._macro_fold(n)+2*n;L=U-2*n;codes,bit,coeff=_a2_support30(chart,2*n//int(q[0]));mask=(1<<bit)-1
    num=0;pairs=0
    for x in codes.tolist():
        v=x>>bit;stop=int(q.searchsorted(2*n//v,'right'))
        M=q[:stop]*v;vint=U//M-L//M
        assert np.all(vint>=1);num+=coeff[x&mask]*int(vint.sum());pairs+=stop
    return num,pairs


def a2_pre30(rows,ps):
    use=[v for v in rows if 100000<=v['N']<=500007 or v['N']==14400]
    assert len(use)==49
    groups={};raw={};samples={};lookup={};bases={};coeffs={};out={}
    ledger=r28.RationalLedger28(ps)
    for row in use:
        n=row['N'];raw[n],w=_a2_physical30(row,ps)
        if w:samples[n]=w
        out[str(n)]={}
        for (tag,schedule),(D,v) in raw[n].items():
            y=row['rungs'][tag]['y']
            groups.setdefault((y,row['z'],D),[]).append((row,tag,schedule))
    def token(v):
        if v not in lookup:
            k=str(len(lookup));lookup[v]=k;coeffs[k]=r28.blob28(v)
        return lookup[v]
    summaries={}; small_units=1<<60
    for (y,z,D),items in groups.items():
        chart=_a2_chart30(y,z,D);W=chart['W'];den=chart['den']
        positions=[];arrays=[]
        for row,tag,schedule in items:
            n=row['N'];i=int(ps.searchsorted(z,'right'));j=int(ps.searchsorted(n,'right'));q=ps[i:j]
            b=(n*n+2*n)//q;h=(2*n)//q
            arrays.extend([h,b]);positions.append((i,j,q,h,b))
        cuts=np.unique(np.concatenate(arrays));weights,ids,ends,terms=_a2_prefix30(chart,cuts)
        for (row,tag,schedule),(i,j,q,h,b) in zip(items,positions,strict=True):
            n=row['N'];T=row['T'];H=2*n;r=row['rungs'][tag]
            P,S=ledger.basis(i,j);qkey=f'{int(q[0])}-{int(q[-1])}'
            if qkey not in bases:bases[qkey]=[r28.blob28(P),r28.blob28(S)]
            ki=cuts.searchsorted(h);bi=cuts.searchsorted(b)
            fd=ledger.weighted(i,j,ids[ki],weights);fa=ledger.weighted(i,j,ids[bi],weights)
            dnum,ndense=_a2_dense30(n,q,chart)
            assert int(ends[ki].sum())==ndense
            total=raw[n][tag,schedule][1]
            PD=P*W;denom=PD*den
            full=H*chart['wnum']*S;clipped=H*fa;dense_mean=H*fd
            ed=dnum*PD-dense_mean;es=(total-dnum)*PD-(full-dense_mean)
            esc=(total-dnum)*PD-(clipped-dense_mean);B=T*denom-full
            Bc=T*denom-clipped;ratio=abs(ed)+abs(es);ratio_c=abs(ed)+abs(esc)
            assert ed+es==total*PD-full and esc-es==full-clipped
            o1=r29.wheel_chart29(y,z)['numerator'];o1den=T*PD-H*o1*S
            if tag not in out[str(n)]:
                mn,md=map(r28.unblob28,row['o1_mean'][tag])
                assert (mn==H*o1*S and md==PD) or mn*PD==H*o1*S*md
            excess=total-r['upper']*den
            assert excess>=0
            ticks=lambda a,b:r28.ticks28(a,b)
            width=int((b-(n*n)//q).sum())
            rec=dict(level=D,selberg_den=den,W=str(W),q_basis=qkey,density=str(chart['rho']),density_numerator=str(chart['wnum']),
                dense_weighted=token(fd),active_weighted=token(fa),total_numerator=str(total),dense_numerator=str(dnum),
                O1=r['upper'],T=T,zero_floor=T-total//den,rational_floor=T+row['credit']-total//den,
                exact_floor=T+row['C']-total//den,physical_dense_terms=ndense,physical_clipped_terms=int(ends[bi].sum()),catalog_terms=int(ends[bi[0]]),
                excess_over_O1=str(Fraction(excess,den)),o1_mean_numerator=str(o1),
                full_budget_positive=B>0,clipped_budget_positive=Bc>0,triangle=ratio<B,
                clipped_triangle=ratio_c<Bc,headroom_ticks=(ticks(excess*PD,den*o1den) if o1den>0 else None),
                triangle_ticks=ticks(ratio,B) if B>0 else None,clipped_triangle_ticks=ticks(ratio_c,Bc) if Bc>0 else None,
                dense_error_ticks=ticks(ed,denom),sparse_error_ticks=ticks(es,denom),
                clipped_sparse_error_ticks=ticks(esc,denom),omitted_ticks=ticks(clipped-full,denom),
                full_mean_ticks=ticks(full,denom),clipped_mean_ticks=ticks(clipped,denom),
                integer_cofactor_width=width,integer_width_mean=str(width*chart['rho']))
            # These ticks certify block comparisons; the full exact ratios are recoverable from the common basis.
            out[str(n)].setdefault(tag,{})[schedule]=rec
            block=next((l for l,h in r27.BLOCKS27 if l<=n<=h),14400)
            if n!=14400:summaries.setdefault((tag,schedule,block),[]).append(rec)
    blocks={};gates={}
    for tag in ('3/8','7/20'):
        blocks[tag]={}
        for sch in ('1/4','3/10','1/3'):
            table={};previous=None;declines=[]; allrat=[]
            for base,top in r27.BLOCKS27[-4:]:
                rs=summaries[tag,sch,base];nums=[v['headroom_ticks'] for v in rs]
                assert all(v is not None for v in nums)
                peak=[max(v[j] for v in nums) for j in (0,1)]
                if previous is not None:
                    assert peak[0]>previous[1] or peak[1]<previous[0]
                    declines.append(peak[1]<previous[0])
                previous=peak
                ratios=[v['triangle_ticks'] for v in rs if v['triangle_ticks']]
                clipped_ratios=[v['clipped_triangle_ticks'] for v in rs if v['clipped_triangle_ticks']]
                table[str(base)]=dict(count=len(rs),level=rs[0]['level'],floor_min=min(v['zero_floor'] for v in rs),
                    zero_wins=sum(v['zero_floor']>0 for v in rs),triangles=sum(v['triangle'] for v in rs),
                    clipped_triangles=sum(v['clipped_triangle'] for v in rs),excess_ratio_max=peak,
                    max_triangle_ticks=[max(v[i] for v in ratios) for i in (0,1)] if ratios else None,
                    max_clipped_triangle_ticks=[max(v[i] for v in clipped_ratios) for i in (0,1)] if clipped_ratios else None,
                    budget_positive=sum(v['full_budget_positive'] for v in rs),clipped_budget_positive=sum(v['clipped_budget_positive'] for v in rs))
                allrat.extend(rs)
            aux=out['14400'][tag][sch]
            blocks[tag][sch]=dict(blocks=table,maximum_strictly_decreases=declines)
            gates[tag+'_'+sch+'_all_48_zero']=all(v['zero_floor']>0 for v in allrat)
            gates[tag+'_'+sch+'_all_48_triangle']=all(v['triangle'] for v in allrat)
            gates[tag+'_'+sch+'_all_48_clipped_triangle']=all(v['clipped_triangle'] for v in allrat)
            gates[tag+'_'+sch+'_triangle_auxiliary']=aux['triangle']
            gates[tag+'_'+sch+'_block_max_excess_strictly_decreases']=all(declines)
    return dict(rows=out,q_bases=bases,weighted_reciprocals=coeffs,blocks=blocks,gates=gates,tick_den=small_units),samples


def a2_post30(forecast,rows,ps,cache):
    controls={}
    for row in rows:
        n=row['N']
        if n not in cache:continue
        q,a,b=r28._sb_clip28(n,ps);L=r24._macro_fold(n);U=L+2*n
        selected=list(range(len(q))) if n==14400 else [0,len(q)//2,len(q)-1]
        per={}
        for tag,rung in row['rungs'].items():
            y=rung['y'];z=row['z']
            for sch,D in _a2_levels30(n,y).items():
                chart=_a2_chart30(y,z,D);codes,bit,coef=_a2_support30(chart,int(max(b[selected])))
                mask=(1<<bit)-1;scores=cache[n][tag,sch]
                if n==14400:
                    got=np.zeros(len(q),dtype=object)
                    for v in codes.tolist():
                        t=v>>bit;last=int(q.searchsorted(U//t,'right'))
                        M=t*q[:last];jump=U//M-L//M
                        hit=np.flatnonzero(jump)
                        got[hit]+=coef[v&mask]*jump[hit].astype(object)
                    assert got.tolist()==scores
                else:
                    for idx in selected:
                        stop=int(codes.searchsorted((int(b[idx])+1)<<bit));c=codes[:stop]
                        # Physical sparse support: evaluate every possible union modulus,
                        # advancing numerator weights only at nonzero floor differences.
                        got=0
                        for l in range(0,len(c),60000):
                            block=c[l:l+60000];M=int(q[idx])*(block>>bit)
                            jump=U//M-L//M
                            hit=np.flatnonzero(jump)
                            got+=sum(coef[v]*w for v,w in zip((block[hit]&mask).tolist(),jump[hit].tolist()))
                        assert got==scores[idx]
                per[tag+'_'+sch]=dict(source_count=len(selected),source_witnesses=[int(q[j]) for j in selected] if n!=14400 else [],
                    active_moduli=len(codes),full_quotient_agreement=True)
        controls[str(n)]=per
    assert len(controls)==5
    birth={}
    for D in (666,667):
        chart=_a2_chart30(31,53,D);ds=chart['lam']
        assert (667 in ds)==(D>=667)
        for n in (1,23,29,31,667,1334,20677):
            v=sum(c for d,c in ds.items() if r29.b_pulse_z(n,d))
            merged=sum(c for d,c in chart['union'].items() if r29.b_pulse_z(n,d))
            assert v*v==merged
        birth[str(D)]=sorted(ds)
    return dict(controls=controls,first_tail_pair=birth,checks={'independent_floor_controls':len(controls)==5,
                'first_tail_pair_exact_birth':True,
                'complete_dense_sparse_conservation':len(forecast['rows'])==49},gates=forecast['gates'])


def a2_text30(forecast,post):
    out=['### Growing Selberg levels on the physical square shell','',
         'The three levels are exact integer roots, capped by the product of active primes in (19,y]. On this finite range D≤79, below the birth of 23·29. The optimal divisor alphabet therefore contains the unit and individual primes up to D. Primes between D and y receive no weight. The squared divisor sum on the exact 19# core is multiplied by (k−1)(k−2)/2 for k distinct middle primes. All totals retain each physical source q. Fixing D restricts which primes enter the Selberg weights. An asymptotic for the whole physical debit additionally requires control of the moving middle-prime factor on the clipped windows.',
         '',
         'For each shell the physical total and dense count have common Selberg denominator A². In the receipt let P and S be the two signed base64 integers in q_basis, giving ∑1/q=S/P. Let F and K be the integers named by dense_weighted and active_weighted. With H=2N and denominator P·W·A², the exact full mean numerator is H·density_numerator·S, the dense mean numerator is H·F, and the clipped mean numerator is H·K. Subtract the dense mean from either total mean for its sparse part. The omitted centering correction is clipped minus full. The same numerator basis gives every reported headroom, error and ratio, including the exact excess ratio computed against O1. Tick pairs enclose readable values in units of 2⁻⁶⁰. A nonpositive headroom cannot pass the triangle gate.',
         '','| Rung | Schedule | 48 high shells, zero wins | Minimum zero floor | Minimum rational-credit floor | Minimum exact-credit floor | Full triangle wins | Clipped triangle wins |',
         '|---|---|---:|---:|---:|---:|---:|---:|']
    def mid(v):return '—' if v is None else format((v[0]+v[1])/(2*forecast['tick_den']),'.6g')
    for tag,rungs in forecast['blocks'].items():
        for sch in rungs:
            rows=[v[tag][sch] for n,v in forecast['rows'].items() if n!='14400']
            out.append('| '+' | '.join(map(str,[tag,sch,sum(v['zero_floor']>0 for v in rows),
                       min(v['zero_floor'] for v in rows),min(v['rational_floor'] for v in rows),min(v['exact_floor'] for v in rows),
                       sum(v['triangle'] for v in rows),sum(v['clipped_triangle'] for v in rows)]))+' |')
    out+=['','The trend test makes three comparisons between the observed block maxima of the excess fraction, in order 100k, 161k, 250k, 500k. Each maximum ranges over the shells of that block only. Disjoint dyadic bounds certify the direction of each comparison. Maximum triangle ratios below use shells with positive denominators under the corresponding centering; a dash means there were none.',
          '','| Rung | Schedule | Block start | D | Zero wins | Min zero floor | Full / clipped triangle wins | Positive full / clipped budgets | Max excess/O1 headroom | Max full triangle | Max clipped triangle |',
          '|---|---|---:|---:|---:|---:|---|---|---:|---:|---:|']
    for tag,rungs in forecast['blocks'].items():
        for sch,reg in rungs.items():
            for block,v in reg['blocks'].items():
                out.append('| '+' | '.join(map(str,[tag,sch,block,v['level'],v['zero_wins'],v['floor_min'],
                      str(v['triangles'])+' / '+str(v['clipped_triangles']),str(v['budget_positive'])+' / '+str(v['clipped_budget_positive']),
                      mid(v['excess_ratio_max']),mid(v['max_triangle_ticks']),mid(v['max_clipped_triangle_ticks'])]))+' |')
    out+=['','The physical controls replay every union modulus and every q at N=14,400. At 100,000, 161,615, 250,000 and 500,000 the smallest, middle and largest source have separate literal floor sums for all six charts.',
          '','| Auxiliary rung | Schedule | Level | Zero floor | Full triangle | Clipped triangle | Excess/O1 headroom |',
          '|---|---|---:|---:|---|---|---:|']
    for tag,reg in forecast['rows']['14400'].items():
        for sch,v in reg.items():out.append('| '+' | '.join(map(str,[tag,sch,v['level'],v['zero_floor'],v['triangle'],v['clipped_triangle'],mid(v['headroom_ticks'])]))+' |')
    return out


# SHELL30

RUNGS30 = ('3/8', '7/20')
SCALE30 = 1 << 60
MILLION30 = 1000000
CONTROL30 = 14400
BLOCKS30 = tuple(sorted((*r27.BLOCKS27, (CONTROL30, CONTROL30), (MILLION30, MILLION30))))
STEM30 = 'r30_triple_residual_bounds_growing_selberg_rh'


def bounds30(num, den):
    assert den > 0
    q, rem = divmod(num * SCALE30, den)
    return [q, q + int(bool(rem))]


def folded30(d):
    """Keep both additive blocks so the central address can be recovered."""
    def summation(a, b):
        return (a + b) * (b - a + 1) // 2
    t = d * (d - 1) // 2
    square = t + t + d
    upper = summation(square - d + 1, square) + t
    fold = summation(t, t + d - 1)
    assert upper - fold - fold == d
    assert (fold + fold) * square == upper * (square - 1)
    return square, upper, fold


@lru_cache(maxsize=5000)
def log_ratio30(a,b):
    """Outward scaled log of a positive rational at least one."""
    assert a>=b>0
    k=max(0,a.bit_length()-b.bit_length())
    if (b<<k)>a:
        k-=1
    qlo,qhi=r22._buch_log_unit(a,b<<k,SCALE30)
    l2,h2=r22._buch_log_unit(2,1,SCALE30)
    return k*l2+qlo,k*h2+qhi


def factorial_log30(n,L,order,anchor):
    """Convert the FLog chart to both shell log scales, retaining the within-wave offset."""
    assert anchor==math.prod(range(2,order+1)) and anchor<=L<anchor*(order+1)
    steps=[log_ratio30(j,1) for j in range(2,order+1)]
    base_lo=sum(s[0] for s in steps)
    base_hi=sum(s[1] for s in steps)
    # One-slot K-orials at 2 and 5, as ratios of consecutive factorial marks.
    limbs=[math.prod(range(1,p+1))//math.prod(range(1,p)) for p in (2,5)]
    unit=math.prod(limbs)
    assert limbs==[2,5] and unit==10
    v2=v5=0
    for p in limbs:
        quotient=order
        depth=0
        while quotient>=p:
            quotient//=p
            depth+=quotient
        if p==2:
            v2=depth
        else:
            v5=depth
    match=min(v2,v5)
    anchor_tail=anchor//math.prod([unit]*match)
    assert anchor_tail*math.prod([unit]*match)==anchor and anchor_tail%unit!=0
    log2,log5=(log_ratio30(p,1) for p in limbs)
    unit_log=log_ratio30(unit,1)
    ln10=(max(unit_log[0],log2[0]+log5[0]),min(unit_log[1],log2[1]+log5[1]))
    assert 0<ln10[0]<=ln10[1]
    def decimal_bounds(lo,hi):
        return (lo*SCALE30//ln10[1],-(-hi*SCALE30//ln10[0]))
    record={}
    for k,X in ((n,L),(n+1,L+2*n+1)):
        assert X==folded30(k)[0]
        wave,slot=divmod(X,anchor)
        assert (X-anchor)==(wave-1)*anchor+slot
        r0,r1=log_ratio30(X,anchor)
        via=[(base_lo+r0)//2,-(-(base_hi+r1)//2)]
        direct=log_ratio30(k,1)
        iv=[max(direct[0],via[0]),min(direct[1],via[1])]
        assert iv[0]<=iv[1]
        decimal_mark,pairs=1,0
        while decimal_mark*unit<=k:
            decimal_mark*=limbs[0]
            decimal_mark*=limbs[1]
            pairs+=1
        dec_lo,dec_hi=decimal_bounds(*log_ratio30(k,decimal_mark))
        ordinary=(pairs*SCALE30+dec_lo,pairs*SCALE30+dec_hi)
        a0,a1=log_ratio30(anchor_tail,1)
        b0,b1=decimal_bounds(a0+r0,a1+r1)
        via_pairs=((match*SCALE30+b0)//2,-(-(match*SCALE30+b1)//2))
        change=decimal_bounds(*iv)
        decimal=[max(change[0],ordinary[0],via_pairs[0]),min(change[1],ordinary[1],via_pairs[1])]
        assert decimal[0]<=decimal[1] and decimal_mark<=k<unit*decimal_mark
        record[str(k)]=dict(offset=X-anchor,wave_slot=[wave,slot],tail_ticks=[r0,r1],
                            direct_ticks=direct,via_factorial_ticks=via,intersection=iv,
                            anchor_v2_v5=[v2,v5],matched_anchor_pairs=match,anchor_after_pairs=anchor_tail,
                            decimal_mark=decimal_mark,decimal_pairs=pairs,ln10_ticks=ln10,
                            decimal_via_paired_anchor=via_pairs,decimal_intersection=decimal)
    return record


@lru_cache(maxsize=32)
def stage30(y, z):
    native = r29.wheel_chart29(y, z)
    W = native['period']
    symmetric = [Fraction(1), Fraction(), Fraction(), Fraction()]
    for p in native['mid']:
        for t in (3, 2, 1):
            symmetric[t] += symmetric[t-1] / p
    rho = Fraction(1)
    for p in native['primes']:
        if p > y:
            break
        square, cube, fold = folded30(p)
        rho *= Fraction((fold + fold) * p, cube * (p + 1))
    assert rho == Fraction(native['y_density'])
    weighted = [rho * v * W for v in symmetric]
    assert all(v.denominator == 1 for v in weighted)
    coeff = [int(v) for v in weighted]
    assert coeff[0] - coeff[1] + coeff[2] == native['numerator']
    return W, coeff, str(rho), list(native['mid'])


@lru_cache(maxsize=16)
def triple_chart30(y, z):
    mid = stage30(y,z)[3]
    product = np.fromiter((p*s*t for p,s,t in combinations(mid,3)), np.int64,
                          count=math.comb(len(mid),3))
    return product


@lru_cache(maxsize=40000)
def selberg_candidate30(y, level, mask):
    normalizer, lam, _ = r29._product_chart29(y,level)
    pulse = sum(c for idx,c in lam.items() if idx & mask == idx)
    return pulse*pulse, normalizer*normalizer


def triple_ladder30(n, z, y):
    """Only condition on candidate placement and small-source pulses in these upper bounds."""
    L = folded30(n)[0]
    H = 2*n
    U = L+H
    W, coeff, _, mid = stage30(y,z)
    products = triple_chart30(y,z)
    assert np.all(products>H) and np.all(products*(z+1)<=L)
    quot, rem = np.divmod(U, products)
    hit = (rem<H) & (quot>z)
    assert np.array_equal(hit, quot>L//products)
    a = products[hit]
    m = quot[hit]
    B0, B1 = len(products), len(m)
    for p in (2,3,5,7,11,13,17,19):
        passed = r29.b_pulse_z(m,p)==0
        m, a = m[passed], a[passed]
    B2 = len(m)
    masks = np.zeros(B2,dtype=np.uint64)
    small = [p for p in r27.alphabet27(y) if p>19]
    assert len(small)<=64
    for i,p in enumerate(small):
        masks |= np.asarray(r29.b_pulse_z(m,p),dtype=np.uint64)<<i
    patterns, counts = np.unique(masks,return_counts=True)
    B3 = int(np.count_nonzero(masks==0))
    majorants = {}
    for level in (300,1000):
        norm = r29._product_chart29(y,level)[0]
        total = 0
        for mask,freq in zip(patterns.tolist(),counts.tolist(),strict=True):
            value, den = selberg_candidate30(y,level,mask)
            assert den==norm*norm and (mask or value==den)
            total += value*freq
        assert total>=norm*norm*B3
        majorants[str(level)] = str(Fraction(total,norm*norm))
    assert 0<=B3<=B2<=B1<=B0
    physical = np.column_stack((a[masks==0],m[masks==0]))
    return (dict(B=[B0,B1,B2,B3],B4=majorants,mean=str(Fraction(H*coeff[3],W)),
                 placement_hash=r27.compressed27(physical)),
            physical)


def rough_groups30(part, ps):
    start, end = part[0]['N'],part[-1]['N']
    q = ps[part[0]['q_slice'][0]:part[-1]['q_slice'][1]]
    slots, _ = r21._l21_slots()
    stages = {(y,r['z']) for r in part for y in r29.cutoff29(r['N'],ps).values()}
    core = min(19,min(y for y,z in stages))
    pool = r27.core_pool27(start,end,q,core,slots)
    by_stage = {}
    for y,z in sorted(stages):
        rough = pool
        for p in r27.alphabet27(y):
            if p>core:
                rough = rough[r29.b_pulse_z(rough,p)==0]
        hits = np.zeros(len(rough),np.uint8)
        for p in stage30(y,z)[3]:
            hits += np.asarray(r29.b_pulse_z(rough,p),np.uint8)
        assert int(hits.max(initial=0))<=4
        by_stage[y,z] = [rough[hits==k] for k in range(5)]
    return by_stage


def shells_pre30(blocks=BLOCKS30):
    raw, sources = r24.source_counts24(blocks)
    ps, species = r24.species_batch24(raw,sources)
    rational = r23._b23_rat_prefix(ps,1<<48)
    ledger = r28.RationalLedger28(ps)
    rows, market, stages, reciprocal = [], {}, {}, {}
    offset = 0
    for left,right in blocks:
        part = raw[offset:offset+right-left+1]
        groups = rough_groups30(part,ps)
        for idx,rr in enumerate(part):
            n,z,T = rr['N'],rr['z'],rr['T']
            i,j = rr['q_slice']
            q,lo,hi = r28._sb_clip28(n,ps)
            assert np.array_equal(q,ps[i:j])
            H = 2*n
            L = folded30(n)[0]
            U = L+H
            assert U==folded30(n+1)[0]-1 and math.isqrt(U)==n
            anchor,order = 1,1
            while anchor*(order+1)<=L:
                order+=1
                anchor*=order
            source_basis = f'{int(q[0])}/{int(q[-1])}'
            P,S = ledger.basis(i,j)
            if source_basis not in reciprocal:
                reciprocal[source_basis]=[r28.blob28(P),r28.blob28(S)]
            sp = species[offset+idx]
            credit = 3*r24._r24_chart(n,z,ps,*rational,i,j)[2][0]//(4*(1<<24))
            row = dict(N=n,block=left,z=z,T=T,D=rr['D'],C=sp['C'],P=sp['P'],credit=credit,
                       source_count=len(q),reciprocal_ref=source_basis,rails=sp['rail'],
                       factorial=[order,anchor],log_chart=factorial_log30(n,L,order,anchor),
                       ends=[list(divmod(x,anchor)) for x in (L,U)],
                       source_shear=r27.compressed27(np.column_stack((q,lo,hi,L-q*lo,U-q*hi))),rungs={})
            assert row['P']==T-row['D']+row['C']
            for tag,y in r29.cutoff29(n,ps).items():
                W, coeff, density, mid = stage30(y,z)
                key = f'{y}/{z}'
                stages[key] = dict(W=W,F=coeff,y_density=density,middle=mid)
                ell = int(ps[ps.searchsorted(y,'right')])
                assert int(hi.max())<r20.mul_int20(ell,4 if tag=='3/8' else 5)
                strata = [u.searchsorted(hi,'right')-u.searchsorted(lo,'right') for u in groups[y,z]]
                assert np.array_equal(strata[0],rr['obs'])
                if tag=='3/8':
                    assert not np.any(strata[4])
                weights = [sum(math.comb(k,t)*v for k,v in enumerate(strata) if k>=t) for t in range(3)]
                major = weights[0]-weights[1]+weights[2]
                excess = strata[3]+3*strata[4]
                assert np.array_equal(major-rr['obs'],excess)
                vals = [int(v.sum()) for v in weights]
                upper = int(major.sum())
                den = W*P
                E = [v*den-H*S*c for v,c in zip(vals,coeff[:3],strict=True)]
                mean = H*S*(coeff[0]-coeff[1]+coeff[2])
                budget = T*den-mean
                signed = E[0]-E[1]+E[2]
                assert den*upper-mean==signed and budget-signed==(T-upper)*den
                floor = T-upper
                row['rungs'][tag] = dict(y=y,ell=ell,stage=key,layers=vals,
                    strata=[int(x.sum()) for x in strata],upper=upper,true=rr['D'],excess=int(excess.sum()),
                    source_hash=r27.compressed27(major),extra_hash=r27.compressed27(excess),
                    floors=[floor,floor+credit,floor+sp['C']],abs_dominant=max(range(3),key=lambda k:abs(E[k])),
                    ticks=[bounds30(v,den) for v in E],zero_budget=bounds30(budget,den),
                    triangle=bounds30(sum(map(abs,E)),budget) if budget>0 else None,
                    triangle_pass=sum(map(abs,E))<budget)
            ladder, market[n] = triple_ladder30(n,z,row['rungs']['3/8']['y'])
            row['ladder'] = ladder
            rows.append(row)
        offset += len(part)
    return dict(rows=rows,reciprocals=reciprocal,stages=stages,scale=SCALE30), raw, ps, market


def selberg_rows30(shell):
    """Pass recoverable O1 full means to the independent O2 calculation."""
    rows=[]
    for row in shell['rows']:
        if not (row['N']==CONTROL30 or 100000<=row['N']<MILLION30):
            continue
        P,S = map(r28.unblob28,shell['reciprocals'][row['reciprocal_ref']])
        enc={}
        for tag,v in row['rungs'].items():
            stage=shell['stages'][v['stage']]
            f=stage['F']
            enc[tag]=[r28.blob28(2*row['N']*S*(f[0]-f[1]+f[2])),r28.blob28(P*stage['W'])]
        rows.append(dict(row,o1_mean=enc))
    return rows

def triple_replay30(row, market, ps):
    n,z=row['N'],row['z']
    y=row['rungs']['3/8']['y']
    a,m=market.T
    assert r27.compressed27(market)==row['ladder']['placement_hash']
    i,j=map(int,ps.searchsorted([z,n],'right'))
    index=ps.searchsorted(m)
    source=(ps[index]==m)
    actual=np.bincount(index[source]-i,minlength=j-i)
    rung=row['rungs']['3/8']
    assert np.all(m[source]>z) and r27.compressed27(actual)==rung['extra_hash']
    assert int(actual.sum())==rung['excess']
    # Each unaccepted rough quotient is a product of two middle primes.
    a,m=a[~source],m[~source]
    unowned=np.ones(len(m),bool)
    for p in ps[ps.searchsorted(y,'right'):ps.searchsorted(math.isqrt(int(m.max(initial=1))),'right')]:
        hit=unowned & (r29.b_pulse_z(m,p)!=0)
        co=m[hit]//p
        assert np.all((co>=p)&(co<=z)) and np.all(ps[ps.searchsorted(co)]==co)
        unowned[hit]=False
    assert not np.any(unowned)
    addresses,mult=np.unique(a*m,return_counts=True)
    distinct=np.zeros(len(addresses),np.uint8)
    for p in stage30(y,z)[3]:
        distinct+=r29.b_pulse_z(addresses,p).astype(np.uint8)
    assert all(int(v)==math.comb(int(k),3) for v,k in zip(mult,distinct,strict=True))
    hist={str(int(k)):int((distinct==k).sum()) for k in np.unique(distinct)}
    assert sum(math.comb(int(k),3)*v for k,v in hist.items())+rung['excess']==row['ladder']['B'][3]
    examples=[]
    for addr,weight in zip(addresses[:4],mult[:4],strict=True):
        work=int(addr);factors=[]
        for p in stage30(y,z)[3]:
            while r29.b_pulse_z(work,p):
                factors.append(p)
                work//=p
        assert work==1 and len(factors)==5 and math.comb(len(set(factors)),3)==weight
        examples.append(dict(address=int(addr),middle_factors=factors,triple_multiplicity=int(weight)))
    first=None if not len(addresses) else [int(addresses[0]),int(distinct[0]),int(mult[0])]
    return dict(Q=int(actual.sum()),rough_five_factor_addresses=hist,alias_example=first,
                five_factor_examples=examples,
                largest_source=int(ps[i:j][actual>0].max(initial=0)),source_hash=r27.compressed27(actual))


def universal_control30():
    """Exact finite controls for the Selberg identities used on an arbitrary interval."""
    checks=[]
    for level in (2,5,11,23,50):
        ps=r27.alphabet27(level)
        support=[(0,1,1)]
        for i,p in enumerate(ps):
            support.extend([(v|(1<<i),d*p,phi*(p-1)) for v,d,phi in support if d*p<=level])
        G=sum((Fraction(1,phi) for _,_,phi in support),Fraction())
        lam={}
        for v,d,phi in support:
            inner=sum((Fraction(1,h) for t,e,h in support if not t&v and e*d<=level),Fraction())
            lam[v]=(-1 if v.bit_count()%2 else 1)*Fraction(d,phi)*inner/G
        divisor={v:d for v,d,_ in support}
        union={v|t for v in lam for t in lam}
        for u in union:
            divisor[u]=math.prod(p for j,p in enumerate(ps) if u&(1<<j))
        mass=sum((lv*lt/divisor[v|t] for v,lv in lam.items() for t,lt in lam.items()),Fraction())
        assert lam[0]==1 and max(map(abs,lam.values()))<=1 and mass*G==1
        harmonic=sum(Fraction(1,h) for h in range(1,level+1))
        by_radical=Counter()
        for n in range(1,level+1):
            radical=math.prod(p for p in ps if r29.b_pulse_z(n,p))
            by_radical[radical]+=Fraction(1,n)
        assert harmonic<=G and sum(by_radical.values())==harmonic
        assert all(by_radical[d]<=Fraction(1,phi) for _,d,phi in support)
        for lo,hi in ((0,1),(100,179),(719,843),(5000,5031)):
            bound=sum((lv*lt*(hi//divisor[v|t]-lo//divisor[v|t]) for v,lv in lam.items() for t,lt in lam.items()),Fraction())
            count=sum(all(r29.b_pulse_z(h,p)==0 for p in ps) for h in range(lo+1,hi+1))
            assert count<=bound<=(hi-lo)/G+len(support)*len(support)
        checks.append(dict(D=level,support=len(support),G=str(G),harmonic=str(harmonic)))
    return checks


def corr30(xs,ys):
    if len(xs)<2:
        return None
    mx,my=math.fsum(xs)/len(xs),math.fsum(ys)/len(ys)
    dx=[v-mx for v in xs]
    dy=[v-my for v in ys]
    scale=math.sqrt(math.fsum(v*v for v in dx)*math.fsum(v*v for v in dy))
    return math.fsum(a*b for a,b in zip(dx,dy,strict=True))/scale if scale else None


def summary30(rows):
    """The table maxima use independently certified outward coordinates."""
    out={}
    for name,chosen in [('target440',[r for r in rows if r['N'] not in (CONTROL30,MILLION30)]),
                        ('all442',rows)]+[(str(n),[r for r in rows if r['block']==n]) for n,_ in BLOCKS30]:
        if not chosen:
            continue
        caps={}
        for tag in RUNGS30:
            vs=[r['rungs'][tag] for r in chosen]
            cols=[[((v['ticks'][t][0]+v['ticks'][t][1])/(2*SCALE30)) for v in vs] for t in range(3)]
            def upper(v):
                return max(abs(v[0]),abs(v[1]))
            peaks=[]
            for t in range(3):
                idx=max(range(len(vs)),key=lambda i:upper(vs[i]['ticks'][t]))
                iv=vs[idx]['ticks'][t]
                low=min(abs(s) for s in iv) if iv[0]*iv[1]>=0 else 0
                peaks.append(dict(N=chosen[idx]['N'],abs_ticks=[low,upper(iv)]))
            triangles=[(v['triangle'],r['N']) for r,v in zip(chosen,vs,strict=True) if v['triangle'] is not None]
            worst=max(triangles,key=lambda t:t[0][1]) if triangles else None
            caps[tag]=dict(max_abs=peaks,corr=[corr30(cols[a],cols[b]) for a,b in ((0,1),(0,2),(1,2))],
                           max_triangle=worst,triangle_wins=sum(v['triangle_pass'] for v in vs),
                           zero_wins=sum(v['floors'][0]>0 for v in vs),min_floor=min(v['floors'][0] for v in vs),
                           dominant=[sum(v['abs_dominant']==t for v in vs) for t in range(3)])
        ladder={}
        for t in range(4):
            ratios=[(Fraction(r['ladder']['B'][t],r['T']-r['D']),r['N']) for r in chosen]
            high=max(ratios,key=lambda pair:pair[0])
            ladder[str(t)]=dict(max=str(high[0]),at=high[1],
                fails_headroom=sum(x>=1 for x,n in ratios),below_three_percent=sum(100*x<3 for x,n in ratios))
        first=next((r['N'] for r in chosen if r['ladder']['B'][0]>r['T']-r['D']),None)
        compare=[(Fraction(r['ladder']['B'][3])/Fraction(r['ladder']['mean']),r['N']) for r in chosen]
        lo=min(compare);hi=max(compare)
        out[name]=dict(shells=len(chosen),rungs=caps,ladder=ladder,first_B0_above_headroom=first,
                       Q3_over_mean_range=[[str(lo[0]),lo[1]],[str(hi[0]),hi[1]]])
    return out


def shells_post30(shell,raw,ps,market,old29):
    rows=shell['rows']
    archived={r['N']:r for r in old29['B_pre']['shell']['rows']}
    post=r22.post_shells([dict(N=r['N'],z=r['z'],T=r['T'],block_start=r['block'],q_slice=r['q_slice'],
                               counts={'50':r['obs']},D={'50':r['D']},head_owner_counts=r['head']) for r in raw],ps)
    inverse={}
    for r,o in zip(rows,post,strict=True):
        n=r['N']
        assert r['P']==o['prime'] and r['C']==o['excess3'] and r['T']==o['T'] and r['D']==o['D']
        inverse[str(n)]=triple_replay30(r,market[n],ps)
        if n in archived:
            a=archived[n]
            assert all(r[k]==a[k] for k in ('T','D','C','credit','P','rails','source_shear','factorial','ends'))
            for tag in RUNGS30:
                u,v=r['rungs'][tag],a['rungs'][tag]
                for k in ('y','ell','layers','upper','excess','floors','source_hash','extra_hash'):
                    assert u[k]==v[k],(n,tag,k,u[k],v[k])
    assert set(archived)==set(market)-{MILLION30}
    stats=summary30(rows)
    mil=rows[-1]
    assert mil['N']==MILLION30 and (mil['z'],mil['rungs']['3/8']['y'])==(1000,179)
    gates={'elementary_order_bound':True,'three_percent_440':stats['target440']['ladder']['3']['below_three_percent']==440,
           'three_percent_442':stats['all442']['ladder']['3']['below_three_percent']==442,
           'B0_always_below_headroom_on_grid':stats['target440']['ladder']['0']['fails_headroom']==0,
           'rough_candidates_all_prime_on_grid':all(not a['rough_five_factor_addresses'] for a in inverse.values())}
    for tag in RUNGS30:
        gates[tag+'_three_layer_triangle_440']=stats['target440']['rungs'][tag]['triangle_wins']==440
        gates[tag+'_million_zero_credit']=mil['rungs'][tag]['floors'][0]>0
    literal={}
    for n in (4000,CONTROL30,500000,MILLION30):
        row=next(r for r in rows if r['N']==n)
        y,z=row['rungs']['3/8']['y'],row['z']
        triples=triple_chart30(y,z)
        if n>CONTROL30:
            triples=triples[np.linspace(0,len(triples)-1,12,dtype=int)]
        L=folded30(n)[0];U=L+2*n
        jumps=np.zeros(len(triples),np.int64)
        for d,sign in r28.divisors28(r27.alphabet27(y),U//int(triples.min())):
            mod=triples*d
            jumps+=sign*(U//mod-L//mod)
        physical=market[n][:,0]
        assert np.array_equal(jumps,np.isin(triples,physical))
        literal[str(n)]=dict(triples=len(triples),clear=int(jumps.sum()),complete=n<=CONTROL30)
    cross=factorial_log30(4,16,3,6)
    assert 16<24<25 and cross['5']['wave_slot']==[4,1]
    assert mil['log_chart'][str(MILLION30)]['decimal_intersection']==[6*SCALE30,6*SCALE30]
    return dict(blocks=stats,inverse=inverse,selberg_order_controls=universal_control30(),divisor_floor_controls=literal,
                factorial_crossing_at_24=cross,
                physical_replay_hash=r21.sha21(r21.json21(post)),
                checks=dict(physical_shells=len(post)==442,historical_forecasts=len(archived)==441,
                    filter_chain_and_reverse=len(inverse)==442,layer_sum_and_source_balances=True,
                    five_factor_fibers=True,elementary_order_control=True,signed_B3_floor_controls=len(literal)==4,
                    both_factorial_to_log_scales=sum(len(r['log_chart']) for r in rows)==884,
                    paired_2_and_5_decimal_conversions=True),gates=gates)


def unpack_ratio30(txt):
    return float(Fraction(txt))


def a1_text30(shell,post):
    rows=shell['rows']
    summary=post['blocks']
    pts={r['N']:r for r in rows}
    grid=summary['target440']
    lines=['## A1. The residual set and its four elementary majorants','',
        'Take L=N², H=2N, U=L+H and z=⌊√N⌋. On the 3/8 rung let y be the first prime with y⁸≥(N+1)³, capped at z. A middle triple is a three-element subset of the primes in (y,z]. Write a for its product. The Run 29 placement law gives a>H whenever such a triple exists. Also a≤z²(z−1), so a(z+1)≤z⁴≤L. Thus m=⌊U/a⌋ exceeds z and the cutoff a<U/z in the proposed mean retains every triple. Its unique candidate x=am belongs to (L,U] exactly when U−am<H. The inclusive square cutoff for a source remains ⌊√U⌋=N. The two endpoint wave and slot coordinates, their source quotient and remainder, and the source vector digests are retained for independent replay.','',
        'B0 counts all triples. B1 retains the physical hits, B2 retains the 19#-clear quotients, and B3 retains the y-rough quotients. These three filters only read small-source divisibility. For y≥19, a true source m>z belongs to every set and B3⊆B2⊆B1⊆B0. At smaller indices the same nesting uses the core through min(19,y). The two bonus B4 values are separate upper bounds on B3 from squaring the optimal divisor weights at levels 300 and 1,000 on the 19# core. Their exact rational values are in every shell row.','',
        '| N | T−D_true | B0 | B1 | B2 | B3 | True triples | B4 at 300 / 1000 | Product mean | B3/headroom | Zero floor 3/8 / 7/20 |',
        '|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    for n in sorted({v[0] for v in BLOCKS30} | {161615,500007}):
        r=pts[n];h=r['T']-r['D'];b=r['ladder'];u=r['rungs']
        values=[n,h,*b['B'],u['3/8']['excess'],' / '.join(format(unpack_ratio30(b['B4'][d]),'.6f') for d in ('300','1000')),
                format(unpack_ratio30(b['mean']),'.6f'),format(b['B'][3]/h,'.4%'),
                f"{u['3/8']['floors'][0]} / {u['7/20']['floors'][0]}"]
        lines.append('| '+' | '.join(map(str,values))+' |')
    lines+=['','Each entry below is the largest observed fraction of T−D_true taken by that bound in the indicated block. The last two entries use the actual B3 and the proposed full-cycle product mean, respectively.','',
            '| Block | Shells | B0 | B1 | B2 | B3 | B3 below 3% | Min–max B3/product mean |',
            '|---|---:|---:|---:|---:|---:|---:|---:|']
    for name,g in summary.items():
        ladder=g['ladder'];sp=g['Q3_over_mean_range']
        lines.append('| '+' | '.join([name,str(g['shells']),*[format(unpack_ratio30(ladder[str(t)]['max']),'.5%') for t in range(4)],
              str(ladder['3']['below_three_percent']),'–'.join(format(unpack_ratio30(s[0]),'.6g') for s in sp)])+' |')
    ratios=grid['ladder']
    lines+=['',f"The first sampled N where B0 exceeds headroom is {grid['first_B0_above_headroom']:,}. Across the 440 target shells B1 peaks at {unpack_ratio30(ratios['1']['max']):.4%} and B3 at {unpack_ratio30(ratios['3']['max']):.4%} of headroom. B1 counts and headroom were compared only at the named indices. Equating the proposed approximations 0.00794N and 0.689N/log N gives log N≈86.8. That is a model crossover.",'',
        '| N | B1/N | B3 log(N)/N | Product mean log(N)/N | Headroom log(N)/N | B3/headroom |',
        '|---:|---:|---:|---:|---:|---:|']
    for n in (4000,CONTROL30,100000,161615,250000,500000,MILLION30):
        h=pts[n]['T']-pts[n]['D'];v=pts[n]['ladder'];b=v['B']
        ticks=pts[n]['log_chart'][str(n)]['intersection']
        f=(ticks[0]+ticks[1])/(2*SCALE30*n)
        lines.append(f"| {n} | {b[1]/n:.7f} | {b[3]*f:.7f} | {unpack_ratio30(v['mean'])*f:.7f} | {h*f:.7f} | {b[3]/h:.6f} |")
    lines+=['','The normalization here comes from the factorial waveform. For the lower endpoint L=N² take f=FLog(L), A=f!, and keep the offset X−A in the same chart for both X=L and X=U+1. Then 2 log N=Σ_{j=2}^f log j+log(L/A), and 2 log(N+1)=Σ_{j=2}^f log j+log((U+1)/A). Both equalities follow by factoring the positive endpoint into A times X/A. They remain valid when a factorial boundary falls inside the shell. Each receipt row includes its FLog index, factorial anchor, tail, wave and slot, and two independent outward log enclosures. This conversion preserves the within-wave variation needed for the analytic comparison.','',
        'The analytic logarithm here is natural. A decimal unit is the product of two one-slot K-orials, (2!/1!)(5!/4!)=10. Match h=min(v₂(A),v₅(A)) pairs at the factorial anchor and retain B=A/10ʰ. Then for X=k² one has 2 log₁₀ k=h+[ln B+ln(X/A)]/(ln 2+ln 5). The producer checked this formula against a decimal mark and its rational mantissa at both endpoints of every shell. At N=1,000,000 the three routes intersect at exactly 6. For a term cN/ln N the coefficient on N/log₁₀ N becomes c/ln 10, so a ratio between two such terms is invariant.','',
        'The mean μ=Hρ(y)e₃, with ρ(y)=∏(1−1/p) over p≤y and e₃=Σ1/a over the middle triples, is exactly rational. An exact identity for the discrepancy is B3−μ=ΣₐΣ_{d∣W_y} μ_Möb(d)[⌊U/(ad)⌋−⌊L/(ad)⌋−H/(ad)]. It follows from the signed subsets of the primes dividing the single candidate quotient. A separate expansion evaluates all divisor floors at N=4,000 and 14,400 and checks twelve triples each at the two highest controls. The constant 0.01190, the headroom constant 0.689 and their quotient remain hypotheses about scale or local discrepancy.','',
        '### An all-index bound obtained from the physical fibers','',
        'At an accepted B3 hit, write x=am. All prime divisors of x exceed y. If the stage is uncapped then six such factors would exceed (N+1)², because y⁸≥(N+1)³. Hence Ω(x)≤5. Moreover m≤⌈N/2⌉ and y³>N, so m is prime or has exactly two factors. If either factor of a composite m were q>z, then q²≥N+1 and qy⁴≥(N+1)², too large for x. Both factors of m are therefore middle primes. The capped stage has an empty middle set.','',
        'Consequently B3 equals the number of true prime-source triples plus Σₓ binom(ω(x),3) over addresses with exactly five middle prime factors counted with multiplicity. A square or cube among the factors reduces the number of distinct eligible triples. Every three-element subset gives the corresponding complementary quotient at that address. At each of the 442 indices the physical fiber multiplicity was checked against this binomial coefficient. This proves B3≤10 times the number of y-rough integers in (L,U] for every uncapped shell. The actual prime-source set has multiplicity one.','',
        'For an explicit uniform estimate choose D=⌊(N+1)³ᐟ⁸⌋≤y. Let S contain all squarefree d≤D, G=Σ_{d∈S}1/φ(d), and assign λ₁=1 and λ_d=μ_Möb(d)(d/φ(d))G_d(D/d)/G, where the inner sum uses support disjoint from d. Expanding Σₓ(Σ_{d∣x}λ_d)² majorizes the rough count. Its full mean is H/G. Indeed the density quadratic form equals Σ_r φ(r)(Σ_{r∣d}λ_d/d)² by the divisor sum for φ, and the displayed weights give inner sums μ_Möb(r)/(φ(r)G) by subset inversion. Each |λ_d|≤1 because all products of a divisor of d with an eligible inner term already occur separately in G. Each floor difference has error of magnitude below one, so total error is at most |S|²≤D².','',
        'Partition the positive integers by their radical r, the product of their distinct prime divisors. On the complete fiber, Σ_{rad(n)=r}1/n=∏_{p∣r}Σ_{e≥1}p⁻ᵉ=1/φ(r), including r=1. Truncating each fiber at D therefore gives G≥Σ_{n≤D}1/n≥log(D+1). Since D+1>(N+1)³ᐟ⁸, the bound for every N≥2 is **B3 ≤ (160/3) N/log(N+1) + 10(N+1)³ᐟ⁴**. It holds also at a capped stage, where B3=0. For the true prime-source count |Q| the fiber multiplicity is one and both terms can be divided by ten. This establishes the O(N/log N) order. A sharp comparison with T−D_true requires a smaller discrepancy and a pointwise lower bound on that headroom. The residue partition is what sharpens the constant. The FLog conversion above evaluates the same logarithm on the physical wavelength. The receipt verifies the radical fibers, divisor weights, density and four literal intervals at five small levels.','',
        '### Signed errors in the three O1 layers','',
        'Use W=∏_{p≤z}p and the source fraction S/P=Σ_{z<q≤N}1/q. For t=0,1,2 let F_t=Wρ(y)e_t, with e₀=1. The integer L_t counts actual earlier cofactors with weight binom(k,t) for k distinct middle factors. The exact discrepancy numerator is WP·L_t−H·S·F_t. The O1 signed error equals E₀−E₁+E₂, and its zero-credit budget is T−H(S/P)(F₀−F₁+F₂)/W. The stage and source tables recover all numerators exactly. The correlations below are descriptive Pearson correlations of the three errors before subtracting layer 1. The triangle comparison uses the integer numerators.','',
        '| Block | Rung | Maximum absolute errors 0,1,2 | Correlations 01,02,12 | Max triangle/budget | Triangle wins | Largest absolute layer counts 0,1,2 |',
        '|---|---|---|---|---:|---:|---|']
    for label,s in summary.items():
        for tag,v in s['rungs'].items():
            mx=', '.join(f"{x['abs_ticks'][1]/SCALE30:.4f}" for x in v['max_abs'])
            cor=', '.join('—' if x is None else f'{x:.4f}' for x in v['corr'])
            peak=v['max_triangle']
            bound='—' if peak is None else f'{peak[0][1]/SCALE30:.7f}'
            lines.append(f"| {label} | {tag} | {mx} | {cor} | {bound} | {v['triangle_wins']} | {', '.join(map(str,v['dominant']))} |")
    return lines


def archived30():
    pins,_ = r29.archives29()
    path, = RESEARCH.glob('Run29_NarrowedTarget_*/receipt*.json')
    content=path.read_bytes()
    digest=hashlib.sha256(content).hexdigest()
    assert digest=='51b56637bf199e0042762cfd1b7a155178237ab34ce02897f09fed5a5bc2ff18'
    obj=json.loads(content)
    expected='18276e8ccf7180235f4765cf9b033f25c1132853b4517e1d3cfb646390330c84'
    assert obj['all_checks_ok'] and r21.sha21(r21.json21(obj['results']))==obj['results_sha256']==expected
    assert r21.sha21(r21.json21(obj['results']['B_pre']))==obj['results']['prospective_seal']
    pins[str(path.relative_to(ROOT))]=[digest,expected]
    return pins,obj['results']


def findings30(r,sha,whole):
    shell=r['A_pre']['shell'];product=r['A_pre']['selberg'];sp=r['A_post']['shell']
    best=sp['blocks']['target440']['ladder']['3'];last=shell['rows'][-1]
    ordered=[g['consecutive'] for g in r['B1']['horizons']['xi']]
    example=sp['inverse'][str(MILLION30)]['five_factor_examples']
    fibers=', '.join('·'.join(map(str,e['middle_factors']))+f" ({e['triple_multiplicity']} triples)" for e in example)
    t=['# Run 30 findings','',
       f"The 3/8 rough-quotient bound stayed below 3% of zero-credit headroom on all 442 shells. Its largest target-grid fraction was {unpack_ratio30(best['max']):.5%} at N={best['at']:,}. At N=1,000,000 it admitted {last['ladder']['B'][3]} triples, of which {last['rungs']['3/8']['excess']} had an eligible prime source. The zero-credit prime floors were {last['rungs']['3/8']['floors'][0]:,} and {last['rungs']['7/20']['floors'][0]:,}.",
       '',f"The fourteen extra candidate triples at that shell occur on two physical addresses. Their middle-prime factorizations are {fibers}. The reported cardinalities count every triple at its own address.",
       '',f"The coefficient-only even-moment comparison certified the ξ velocity ceiling consecutively through degrees {', '.join(map(str,ordered))} at orders 2, 4, 6 and 8, respectively. The higher-order ξ series ended at degree 30. The shifted sixth-moment certificate also passed all 62 baseline family-degree cases and all 35 on-seam degrees.",
       '','**Next proof target.** Bound the signed, physically clipped discrepancy B3−μ against the available margin T−D_true−μ for every N. The elementary order estimate below gives a uniform scale for B3. Its constant is too large for this comparison, and the local headroom requires a lower estimate of its own. On the spectral side, derive a degree-uniform estimate on a shifted moment or a one-sided polynomial majorant. The reflected lower-tail obstruction in the Gaussian family explains the choice of center.','']
    t+=a1_text30(shell,sp)+['']+a2_text30(product,r['A_post']['selberg'])+['']+b1_text30(r['B1'])+['']+b2_text30(r['B2'])
    t+=['','## Reproducibility and scientific gates','',
        f"Prospective SHA-256 `{r['prospective_seal']}`. Canonical results SHA-256 `{sha}`. Full JSON SHA-256 `{whole}`. [Reproduction manifest](MANIFEST_R30.md)",'',
        '| Claim tested | Result |','|---|---|']
    for k,v in r['gates'].items():
        t.append('| '+k+' | '+('Met' if v else 'Failed')+' |')
    (HERE/('findings_'+STEM30+'.md')).write_text('\n'.join(t)+'\n',encoding='utf-8')


def run30():
    if not sys.dont_write_bytecode or os.environ.get('OPENBLAS_NUM_THREADS')!='1':
        raise RuntimeError('Run with OPENBLAS_NUM_THREADS=1 and python3 -B.')
    r27.pin27()
    shell,raw,ps,market=shells_pre30()
    subset=selberg_rows30(shell)
    sel,cache=a2_pre30(subset,ps)
    forecast=dict(shell=shell,selberg=sel)
    seal=r21.sha21(r21.json21(forecast))
    print('Prospective SHA-256',seal,flush=True)
    pins,old29=archived30()
    post=shells_post30(shell,raw,ps,market,old29)
    product=a2_post30(sel,subset,ps,cache)
    spectral=b1_30(old29)
    qd=b2_30(old29)
    checks={};gates={}
    for prefix,data in (('TRIPLE',post),('SELBERG',product),('MOMENT',spectral),('QD',qd)):
        assert all(data['checks'].values())
        checks[prefix]=data['checks']
        for tag,ok in data['gates'].items():
            name=('R30-POS-' if ok else 'R30-GUARD-')+prefix+'-'+tag.upper().replace('/','-OVER-').replace('_','-')
            assert name not in gates
            gates[name]=bool(ok)
    assert r21.sha21(r21.json21(forecast))==seal
    r27.pin27()
    result=dict(tier='C',inputs=r27.PINS27|pins,A_pre=forecast,prospective_seal=seal,
                A_post=dict(shell=post,selberg=product),B1=spectral,B2=qd,checks=checks,gates=gates)
    sha=r21.sha21(r21.json21(result))
    ops=dict(physical_shells=len(post['inverse']),source_clips=sum(r['source_count'] for r in shell['rows']),
             growing_charts=6*len(sel['rows']),centered_moments=spectral['count'],S_fraction_steps=3094)
    payload=r21.json21(dict(tier='C',all_checks_ok=True,results_sha256=sha,results=result,native_operator_receipts=ops))+b'\n'
    whole=r21.sha21(payload)
    (HERE/('receipt_'+STEM30+'.json')).write_bytes(payload)
    findings30(result,sha,whole)
    print('Canonical and full-file SHA-256',sha,whole,flush=True)


if __name__=='__main__':
    run30()
