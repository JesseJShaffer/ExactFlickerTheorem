"""Exact rational cross-check on the survey's integer data. No survey evaluation routines."""
from collections import Counter
from fractions import Fraction as Q
from math import isqrt
import json

from extract import HOME, DATA, PIN, digest, load, SCALE

MISSION = 'P5-GRH-V338C-STIELTJES-JACOBI'
BILLION = 1000000000
ROOT_SCALE = SCALE*SCALE


def divrem(f,g):
    # Generic long division on increasing coefficients, independent of Lean's pivot rule.
    rest = f[:]
    quotient = [Q(0)]*(len(f)-len(g)+1)
    while len(rest)>=len(g):
        delta = len(rest)-len(g)
        a = rest[-1]/g[-1]
        quotient[delta] = a
        for i,c in enumerate(g):
            rest[i+delta] -= a*c
        while rest and not rest[-1]:
            rest.pop()
    return quotient,rest


def stieltjes(f):
    d = len(f)-1
    if not f or f[-1]!=1:
        return None
    if not d:
        return [],[]
    g = [f[j]*j/d for j in range(1,d+1)]
    diag,off = [],[]
    while len(g)>1:
        q,r = divrem(f,g)
        if q[-1]!=1 or len(q)!=2 or len(r)!=len(g)-1 or r[-1]>=0:
            return None
        diag.append(-q[0])
        off.append(-r[-1])
        f,g = g,[v/r[-1] for v in r]
    assert g == [1] and len(f)==2 and f[1]==1
    return [-f[0]]+diag[::-1],off[::-1]


def root_floor(v):
    return isqrt((v*ROOT_SCALE*ROOT_SCALE)//1)


def weyl(diag,off):
    d = len(diag)
    a = max(map(abs,diag))
    b = max(abs(root_floor(v)-root_floor(i+1)) for i,v in enumerate(off,0))
    upper = a+2*Q(b+1,ROOT_SCALE)
    lower = a+2*Q(max(0,b-1),ROOT_SCALE)
    assert upper*upper*d < 1 or lower*lower*d >= 1
    return upper*upper*d < 1


def hermite(d):
    prev,cur=[Q(1)],[Q(0),Q(1)]
    for k in range(1,d):
        prev,cur=cur,[x-k*y for x,y in zip([Q(0)]+cur, prev+[Q(0),Q(0)])]
    return cur if d else prev


def polynomials(info, inp):
    records=[]
    for j,(kind,d,n,coeff) in enumerate(inp['grid']+inp['extra']):
        assert len(coeff)==d+1
        diag,off=stieltjes([Q(x,SCALE) for x in coeff])
        assert len(off)==d-1 and all(x>0 for x in off)
        match=weyl(diag,off)
        if j<len(inp['grid']):
            row=info['grid_measurements'][j]
            assert (kind,d,n)==(row['kernel'],row['d'],row['n'])
            assert row['stieltjes_jacobi_pos_off2'] and row['stieltjes_within_1_over_sqrt_d']==match
        records.append([kind,d,n,match])
    assert len(records)==len({tuple(z[:3]) for z in records})==258
    for d in range(13):
        assert stieltjes(hermite(d))==([0]*d,list(range(1,d)))
    for v in ([1,0,1],[0,0,1],[-1,0,2],[0]):
        assert stieltjes(list(map(Q,v))) is None
    return dict(pinned=len(inp['grid']), additional=len(inp['extra']),
                hypothesis='rationalized coefficients at 24 places', positive=len(records),
                count_per_degree=dict(Counter(str(row[1]) for row in records)),
                weyl_pinned=sum(x[-1] for x in records[:186]),
                weyl_supplement=sum(x[-1] for x in records[186:]), rows=records)


def ivt(d,cell):
    # Homogeneous Horner interval arithmetic, including reversal on negative nodes.
    hull=cell['coeff_boxes_S1e12']
    nodes=cell['p_nodes_Q1e6']
    assert len(hull)==len(nodes)==d+1 and all(l<=h for l,h in hull) and hull[-1][0]>0
    assert all(x<y for x,y in zip(nodes,nodes[1:]))
    for i,node in enumerate(nodes):
        lo,hi=hull[-1]
        scale=1
        for l,h in reversed(hull[:-1]):
            scale*=1000000
            a,b=node*lo,node*hi
            lo,hi=min(a,b)+l*scale,max(a,b)+h*scale
        assert hi<0 if (d-i)%2 else lo>0


def front(info,control,inp):
    totals, widths, last = Counter(), Counter(), {}
    for tier in info['front_bridge_d5_to_d10']:
        d=tier['d']
        for item in tier['kernels']:
            lo=0
            for box in item['boxes']:
                assert lo==box['n_lo']<=box['n_hi']
                ivt(d,box)
                lo=box['n_hi']+1
                totals[d]+=1
            assert lo==item['n0Tight']+1
            widths[d]+=lo
            last[item['kernel'],d,lo-1]=box['coeff_boxes_S1e12']
    assert [totals[d] for d in (6,7,8)]==[4,9,23] and sum(totals.values())==192
    assert sum(widths[d] for d in (5,6,7,8))==7554
    controls=control['EFT_OFF_2_raw_uncentered_ball_vs_tschirnhaus']['rows']
    assert len(inp['unshifted'])==len(controls)==18
    for (kind,d,n,raw,tsch),c in zip(inp['unshifted'],controls):
        assert (kind,d,n)==(c['kernel'],c['d'],c['n0Tight'])
        delta=max(abs(Q(v,SCALE)-w) for v,w in zip(raw,hermite(d)))
        assert delta>Q(c['hermiteBallEps']) and not c['raw_unshifted_passes_ball']
        hull=last[kind,d,n]
        assert len(hull)==len(tsch) and all(l*SCALE<=v*1000000000000<=h*SCALE
                                           for (l,h),v in zip(hull,tsch))
    return dict(checked_boxes={str(k):v for k,v in totals.items()},prefix_entries={str(k):v for k,v in widths.items()},new_boxes=36,
                d6_to_d8_prefix=6655,d5_to_d8_prefix=7554,raw_pass=0,centered_pass=18)


def ldlt(matrix):
    # Symmetric elimination with rational Schur updates and explicit matrix reconstruction.
    n=len(matrix)
    a=[[Q(v) for v in row] for row in matrix]
    d=[]
    cols=[]
    for j in range(n):
        pivot=a[j][j]
        assert pivot
        c=[Q(0)]*j+[a[i][j]/pivot for i in range(j,n)]
        cols.append(c)
        d.append(pivot)
        for i in range(j+1,n):
            for k in range(j+1,n):
                a[i][k]-=pivot*c[i]*c[k]
    for i in range(n):
        for j in range(n):
            assert sum(p*c[i]*c[j] for p,c in zip(d,cols))==matrix[i][j]
    return d


def basis_gram(raw,pole):
    if not pole:
        return raw
    vectors=[{0:-pole[j],j:pole[0]} for j in range(1,len(raw))]
    assert all(sum(pole[i]*v for i,v in vec.items())==0 for vec in vectors)
    return [[sum(a*b*raw[i][j] for i,a in left.items() for j,b in right.items())
             for right in vectors] for left in vectors]


def survey_round(x):
    units=int("1"+"0"*12)
    while abs(x)*units<100000000000 and units< SCALE*SCALE//1000000000000:
        units*=10
    return Q(round(x*units),units)


def matrices(info,inp):
    total=Counter()
    selected={}
    for row in info['primorial_H_ladder']:
        h,n,kind=row['H'],row['N_dim'],row['conductor']
        label=f'{h}/{n}/{kind}'
        data=inp['matrices'][label]
        raw,pole,arch=data['raw'],data['pole'],data['arch']
        assert raw[0][0]==row['raw_00_scaled_1e9']
        signs=ldlt(raw)
        raw_neg=sum(d<0 for d in signs)
        assert raw_neg==int(bool(pole))==row['raw_negative_pivots']
        pivots=ldlt(basis_gram(raw,pole))
        denom = 100000000000000000000000 if pole else BILLION
        assert min(pivots)>0 and len(pivots)==row['projected_dim']
        for u,field in [(min(pivots),'min'),(max(pivots),'max')]:
            assert survey_round(u/denom)==Q(row['ldlt_D_'+field+'_lean_scale'])
        arch_pivots=ldlt(basis_gram(arch,pole))
        assert min(arch_pivots)<0
        total['arch_negative']+=1
        total['positive_restriction']+=1
        quad=None
        if pole:
            quad=sum(x*y*raw[i][j] for i,x in enumerate(pole) for j,y in enumerate(pole))
            assert quad<0 and row['raw_pole_quad_form_neg']
            total['pole_raw_indefinite']+=1
            total['pole_quadratic_negative']+=1
        if n==10 and (h==510510 or (h==210 and kind=='dedekind_Q_sqrt3')):
            selected[label]=dict(raw_00=raw[0][0],pole_numerator=quad,
              raw_inertia=[n-raw_neg,raw_neg],restricted_dimension=len(pivots),
              min_pivot=str(min(pivots)/denom),arch_negative_pivots=sum(s<0 for s in arch_pivots))
    assert selected['210/10/dedekind_Q_sqrt3']['raw_00']==690455 and len(selected)==6
    assert total['pole_raw_indefinite']==36 and total['positive_restriction']==60
    row=info['dipole_H_ladder'][-1]['conductors'][0]
    assert row['conductor']=='zeta' and info['dipole_H_ladder'][-1]['H']==510510
    val=row['arch_nano']+row['pole_nano']-row['prime_H_nano']+row['q_neg_nano']['3/5']
    assert val==row['full_dipole_nano']['3/5']==-1583631225
    for r in info['weil_factor_262144_guard']:
        assert Q(r['E_six'])==262144*Q(r['E_Weil_lower'])
    return dict(counts=dict(total),certificates=selected,dipole=str(Q(val,BILLION)),factor=262144)

def main():
    from flicker import prime_channel
    assert __debug__ and digest(DATA)==PIN
    d=load(DATA)
    a,b,c,e=(v for k,v in d.items() if k.startswith('probe'))
    inp=load(HOME/'inputs.json')
    assert inp['source']==PIN and inp['scale']==SCALE
    assert digest(HOME/'inputs.json')=='42e6c9d8bc677956af8e8146daf93a1aede3c777b8d0858ba1a517d9b66a3a26'
    polys=polynomials(a,inp)
    boxes=front(b,e,inp)
    grids=matrices(c,inp)
    ft=prime_channel(inp['matrices'])
    assert ft['bank']==d['native_operator_receipts']['extendBankLead_primes']
    result=dict(mission=MISSION,all_checks_ok=True,source_sha256=PIN,inputs_sha256=digest(HOME/'inputs.json'),
        stieltjes=polys,ivt=boxes,grid=grids,flicker=ft,
        native_operator_receipts=dict(extendBankLead_primes=ft['bank'],prime_power_cell_checks=ft['cell_checks'],
          stieltjes_positive=polys['positive'],checkPolyBoxIVT_cells=sum(boxes['checked_boxes'].values()),
          grid_factored=grids['counts']['positive_restriction'],quartet_divisor=grids['factor']),
        ablations={'raw_indefinite_vs_projected':[36,36],'raw_pass_vs_centered_pass':[0,18],
                   'no_PH_negative_vs_full_positive':[60,60]},
        scope='Fixed-point inputs only. The analytic moment enclosures and global zero exclusion remain open.')
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
