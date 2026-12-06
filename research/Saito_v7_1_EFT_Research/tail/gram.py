"""Rational Schur complements and signed two-coordinate transport."""
from fractions import Fraction as F
from itertools import product
from math import isqrt
from common import W

PERIODS=(6,30,210,2310)
BANDS=22
FEATURES=10
D=[(W[r],W[(r+1)%6]) for r in range(6)]
def q3(x,y):return 4*(x*x-x*y+y*y)
def dot(v):
    return tuple(sum(p*a[d] for p,a in zip(v,D)) for d in range(2))
def sub(a,b):return [i-j for i,j in zip(a,b)]
def sqhi(a):
    # Upper dyadic 2^-36 square root, including in the 2x2 eigenvalue.
    a=F(a); assert a>=0
    scale=1<<36
    v=(a.numerator*scale*scale+a.denominator-1)//a.denominator
    k=isqrt(v)
    return F(k+(k*k<v),scale)
def decode(path):
    out={}
    for row in path.read_text().splitlines():
        s,j,r,c,h,*v=map(int,row.split())
        db=v[:BANDS];b=v[BANDS:BANDS+FEATURES];gg=iter(v[BANDS+FEATURES:])
        g=[[0]*FEATURES for _ in b]
        for i in range(FEATURES):
            for k in range(i,FEATURES):
                g[k][i]=g[i][k]=next(gg)
        assert sum(db)+h==c and next(gg,None) is None
        out[s,j,r]=(c,h,db,b,g)
    assert len(out)==96
    return out
def schur(t,s,r,level):
    js=range(s,4)
    c=sum(t[s,j,r][0] for j in js)
    b=[sum(t[s,j,r][3][i] for j in js) for i in range(level)]
    g=[[sum(t[s,j,r][4][i][k] for j in js) for k in range(level)] for i in range(level)]
    # Symmetric elimination of the actual Gram of (1,F), skipping null pivots.
    gram=[[F(c)]+list(map(F,b))]+[[F(v)]+list(map(F,row)) for v,row in zip(b,g)]
    for i in range(level,0,-1):
        d=gram[i][i]
        assert d>=0
        if d:
            for k in range(i):
                for l in range(k+1):
                    a=gram[k][l]-gram[i][k]*gram[i][l]/d
                    gram[k][l]=gram[l][k]=a
        else: assert all(gram[i][l]==0 for l in range(i))
    assert gram[0][0]>=0
    return gram[0][0]
def ellipse(u,source,total):
    U=sum(u);v=dot(u)
    m00=sum(a*d[0]*d[0] for a,d in zip(u,D));m01=sum(a*d[0]*d[1] for a,d in zip(u,D))
    m11=sum(a*d[1]*d[1] for a,d in zip(u,D))
    a=F(1,2) if total is None else F(total)/U
    if total is None: spread=U/4
    else:
        assert 0<=a<=1
        m00-=v[0]*v[0]/U;m01-=v[0]*v[1]/U;m11-=v[1]*v[1]/U
        spread=total*(1-a)
    # Largest eigenvalue of Q M via trace and determinant; the signed mixed moment is carried.
    trace=F(4,3)*(m00-m01+m11);det=F(4,3)*(m00*m11-m01*m01)
    eig=(trace+sqhi(trace*trace-4*det))/2
    dx,dy=(a*b-c for b,c in zip(v,source))
    return sqhi(q3(dx,dy)/3)+sqhi(eig*spread)
def poly(u,source,total):
    # Integer phase caps from each actual incomplete-frame Gram, with optional total-plane slice.
    caps=[int(c) for c in u]
    best=0
    if total is None:
        vertices=product(*[(0,c) for c in caps])
    else:
        def sliced():
            for i in range(6):
                for v in product(*[(0,caps[j]) for j in range(6) if i!=j]):
                    free=total-sum(v)
                    if 0<=free<=caps[i]:yield (*v[:i],free,*v[i:])
        vertices=sliced()
    for t in vertices:
        x,y=sub(dot(t),source);best=max(best,q3(x,y))
    return sqhi(F(best,3))
def one(a,t,s):
    js=range(s,4)
    sv=[sum(a[s,j,r][1] for j in js) for r in range(6)]
    tv=[sum(t[s,j,r][1] for j in js) for r in range(6)]
    src=dot(sv);true=dot(sub(tv,sv))
    actual=q3(*true)
    stages=[]
    for level in (0,6,8,9,10):
        u=[schur(t,s,r,level) for r in range(6)]
        assert all(F(k)<=z for k,z in zip(tv,u))
        row={'features':level,'squared_residual_norm_per_phase':[str(x) for x in u]}
        for name,tot in (('owner_free',None),('actual_total',sum(tv))):
            ell=ellipse(u,src,tot);ph=poly(u,src,tot)
            tight=min(ell,ph)
            assert actual<=3*tight*tight
            row[name]={'signed_ellipse_radius_ceiling':-(-ell.numerator//ell.denominator),
                       'phase_schur_radius_ceiling':-(-ph.numerator//ph.denominator),
                       'floor_of_radius_upper_enclosure':int(tight)}
        stages.append(row)
    # All four j-bands including the frozen prefix, stratified by q-band for each head.
    cells=[];scale=0
    for j in range(4):
        clear=[t[s,j,r][0]-a[s,j,r][0] for r in range(6)]
        def add(name,delta):
            nonlocal scale
            dx,dy=dot(delta);x,y=true
            # Three times the bilinear allocation <component,total>_Q
            numer=4*dx*x-2*dx*y-2*dy*x+4*dy*y
            if j>=s:scale+=numer
            cells.append([j,name,delta,dx,dy,numer if j>=s else None])
        add('wheel_clear',clear)
        for d in range(BANDS):
            phase=[a[s,j,r][2][d]-t[s,j,r][2][d] for r in range(6)]
            src_n=sum(a[s,j,r][2][d] for r in range(6))
            tar_n=sum(t[s,j,r][2][d] for r in range(6))
            if src_n+tar_n:
                add(d,phase)
                cells[-1].extend([src_n,tar_n])
    assert scale==actual
    # Reveal true LPF debit bands in order. Consecutive decreases quantify exactly
    # the ambiguity removed in this named experiment, at fixed actual target total.
    caps=[sum(t[s,j,r][0] for j in js) for r in range(6)]
    known=[]
    for db in range(BANDS):
        debt=[sum(t[s,j,r][2][db] for j in js) for r in range(6)]
        if sum(debt)==0:continue
        caps=sub(caps,debt)
        combined=[min(q,F(k)) for q,k in zip(u,caps)]
        bound=min(poly(combined,src,sum(tv)),ellipse(u,src,sum(tv)))
        assert 3*bound*bound>=actual
        known.append({'through_owner':PERIODS[s]*(1<<db),'new_target_debit_count':sum(debt),
                      'potential_slots':sum(caps),'radius_ceiling':-(-bound.numerator//bound.denominator),
                      'floor_of_upper':int(bound)})
    assert caps==tv and known[-1]['floor_of_upper']==isqrt(actual//3)
    signed_inputs={}
    for coord in range(2):
        for name,sign in (('positive',1),('negative',-1)):
            coef=[max(0,sign*d[coord]) for d in D]
            def aggregate(field_indices):
                total=0
                for j in js:
                    for r in range(6):
                        obj=t[s,j,r]
                        for i in field_indices:obj=obj[i]
                        total+=coef[r]*obj
                return total
            signed_inputs[f'coordinate_{coord}_{name}']={
                'phase_multipliers':coef,'constant_gram':aggregate([0]),
                'linear':[aggregate([3,i]) for i in range(FEATURES)],
                'upper_gram':[aggregate([4,i,k]) for i in range(FEATURES) for k in range(i,FEATURES)]}
    return {'W':PERIODS[s],'source_phase':sv,'target_phase':tv,'actual_delta_xy':true,
            'three_actual_radius_squared':actual,'actual_radius_floor':isqrt(actual//3),
            'ablations':stages,'target_signed_gram_inputs':signed_inputs,'actual_total_owner_reveal':known,'signed_incidence_cells':cells}
def assemble(paths):
    a=decode(paths[1000000]);out={}
    for n in (1000001,1000455):
        t=decode(paths[n]);out[str(n)]=[one(a,t,s) for s in range(4)]
    return {'full_carrier':True,'prefix_cap_used':False,'feature_source_ceiling':2039,
            'units':'unit prime incidence, signed phases -c6(j), -c6(j+1)',
            'cell_key':'jBand 0..3; wheel_clear or first owner band b (0: head<q<=W; b>=1: W*2^(b-1)<q<=W*2^b); signed six-count component, dx, dy, three times allocated energy (null on frozen prefix), source and target debit counts',
            'comparisons':out}
