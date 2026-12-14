"""Native GRH14 physical layers; Basis-A and hyperbolic-filter cubic B-spline pencils."""
import argparse
from hashlib import sha256
from math import comb, isqrt
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
# Keep the v26 driver first so its helpers import this module rather than the inherited run.py.
if __name__=='__main__':
    sys.modules['run']=sys.modules[__name__]
sys.path.insert(1,str(HERE.parent/'inputs/v25/w1'))
import native_frame as native
from carriers import address,ledger
from native_frame import iv,Q,Z,ball,ticks

ANCHORS=(12,60,720,2520,27720,360360,720720,1441440)
BASE=(4,8,12,16,24,32,48,64)

def sieve(B):
    flags=bytearray([1])*(B+1)
    flags[:2]=bytes(2)
    for p in range(2,isqrt(B)+1):
        if flags[p]: flags[p*p::p]=bytes(1+(B-p*p)//p)
    return (p for p in range(2,B+1) if flags[p])

def bank(B,h,cells,horizon=None):
    # Three exact, disjoint physical prime-power layers indexed by p^e, with complete local moments.
    sums=[[[[0,0] for _ in range(8)] for _ in range(cells)] for _ in range(3)]
    counts=[0]*3; exponents={}
    stop=B if horizon is None else horizon
    for p in sieve(stop):
        n=p; e=1; lp=iv.log(p)
        while n<=stop:
            site=address(B,p,e,n)
            n=site[1]*site[5]+site[6]
            k=site[-1]
            counts[k]+=1
            if n<B:
                ya,yb=ticks(e*lp/h)
                cell=ya//Q
                if cell!=yb//Q:
                    cell=yb//Q
                    assert pow(n,cells)==pow(B,cell)
                    ya=yb=cell*Q
                a,b=ya-cell*Q,yb-cell*Q
                pa,pb=ticks(lp/iv.sqrt(n))
                for v in sums[k][cell]:
                    v[0]+=pa;v[1]+=pb
                    pa,pb=pa*a//Q,-(-pb*b//Q)
            n*=p; e+=1
        E=e-1
        # The three factor valuations are 1, v_p(lcmAnchor(isqrt(B))), and
        # the count of odd e>=3. Independently compute the second valuation.
        root=isqrt(stop); val=0; j=p
        while j<=root: val+=1;j*=p
        assert E==1+val+(E-1)//2
        exponents[E]=exponents.get(E,0)+1
    return [[[ball(a,b) for a,b in s] for s in layer] for layer in sums],counts,exponents

def hyperbolic_rows(h):
    # h beta_7 is the correlation of the centered cardinal cubic generating window.
    # Each generator is filtered once by T_h + T_-h - 2 cosh(h/2) I.
    c=iv.exp(h/2)+iv.exp(-h/2)
    coeff=[1,-2*c,c*c+2,-2*c,1]
    raw={s:[h*comb(7,j)*sum((-1)**k*comb(8,k)*(s+4-k)**(7-j)
             for k in range(s+5))/5040 for j in range(8)] for s in range(-4,4)}
    z=[Z]*8
    return {s:[sum((coef*raw.get(s+i-2,z)[j] for i,coef in enumerate(coeff)),Z)
               for j in range(8)] for s in range(-6,6)}

def arch(h,rows,n,width,cells):
    native.N=cells-3   # predecessor gamma_bank tabulates exactly N+3 cells
    moments=native.gamma_bank(h)
    zero=[Z]*8
    out=[]
    for d in range(n):
        g=rows.get(d,zero)[0];value=Z
        for s in range(max(0,d-width),d+width):
            a,b=rows.get(s-d,zero),rows.get(s+d,zero)
            coef=[-(x+y)/2 for x,y in zip(a,b)]
            coef[0]+=g
            if s==0:
                for j in (0,1):
                    assert coef[j].a<=0<=coef[j].b
                    coef[j]=Z
            value+=sum((x*y for x,y in zip(coef,moments[s])),Z)
        if d<width:
            q=iv.exp(-(d+width)*h/2)
            value+=g*(iv.log((1+q)/(1-q))+2*iv.atan2(q,1))
        out.append(value)
    return out

def price(B,n,filtered,mesh=None):
    width=6 if filtered else 4
    cells=mesh if mesh is not None else n+width-1; h=iv.log(B)/cells
    assert h.b<iv.mpf(1)/4 # Removable-origin majorant uses |h*v|<=5/16.
    rows=hyperbolic_rows(h) if filtered else native.price_rows(h)
    moments,counts,hist=bank(B,h,cells)
    av=arch(h,rows,n,width,cells)
    c=-iv.log(iv.pi)-iv.euler-iv.pi/2-3*iv.log(2)
    d=[];g=[];r=[[],[],[]];zero=[Z]*8
    for lag in range(n):
        gg=rows.get(lag,zero)[0]
        g.append(ticks(gg));d.append(ticks(c*gg+av[lag]))
        for bankrows,charge in zip(moments,r):
            v=Z
            for k in range(max(0,lag-width),lag+width):
                a,b=rows.get(k-lag,zero),rows.get(k+lag,zero)
                v-=sum(((x+y)*z for x,y,z in zip(a,b,bankrows[k])),Z)
            charge.append(ticks(v))
    return {'B':B,'space':'hyperbolic_cubic' if filtered else 'basis_A','mesh_denominator':cells,
            'depth':n,'layer_counts':counts,'max_exponent_histogram':hist,'D':d,'G':g,'R_layers':r}

def pencil(f,dims,exe):
    cols=[f['D'],f['G'],*f['R_layers']]
    inp=f"{f['depth']} {len(dims)}\n"+' '.join(map(str,dims))+'\n'
    inp+=''.join(f'{lo} {hi}\n' for a in cols for lo,hi in a)
    result=subprocess.run([exe],input=inp,text=True,capture_output=True,check=True)
    return [json.loads(s) for s in result.stdout.splitlines()]

def quadratic_box(rows,x):
    lo=hi=0
    for i,a in enumerate(x):
        for j,b in enumerate(x):
            s=a*b; u,v=rows[abs(i-j)]
            lo+=s*(u if s>=0 else v);hi+=s*(v if s>=0 else u)
    return [lo,hi]

def compiler(td):
    # Pull the exact inherited interval matrix library without its fixed 64-row driver.
    old=(HERE.parent/'inputs/v25/w1/exact_pencil.cpp').read_text()
    lib,separator,_=old.partition('int main()')
    assert separator and 'std::pair<long,long> minimum(' in lib
    (Path(td)/'v25_pencil.hpp').write_text(lib)
    exe=Path(td)/'pencil'
    subprocess.run(['c++','-O2','-Wall','-Wextra','-Werror','-std=c++17','-I',str(td),
                    str(HERE/'spectral.cpp'),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
    return exe

def signed_horizon(f,exe):
    b=f['B']; n=f['depth']; cells=f['mesh_denominator']; cut=isqrt(b)
    h=iv.log(b)/cells; rows=hyperbolic_rows(h);zero=[Z]*8
    sums,counts,_=bank(b,h,cells,horizon=cut)
    charged=[]
    for lag in range(n):
        price=Z
        for layer in sums:
            for i in range(max(0,lag-6),lag+6):
                a,c=rows.get(i-lag,zero),rows.get(i+lag,zero)
                price-=sum(((x+y)*z for x,y,z in zip(a,c,layer[i])),Z)
        charged.append(ticks(price))
    total=[[sum(r[j] for r in t) for j in (0,1)] for t in zip(*f['R_layers'])]
    prefix=[[a[0]+r[0],a[1]+r[1]] for a,r in zip(f['D'],charged)]
    tail=[[a[0]-r[1],a[1]-r[0]] for a,r in zip(charged,total)]
    inp=f"{n} {len(BASE)}\n"+' '.join(map(str,BASE))+'\n'
    inp+=''.join(f'{l} {u}\n' for a in (prefix,tail,f['G']) for l,u in a)
    proc=subprocess.run([exe],input=inp,text=True,capture_output=True,check=True)
    return {'H0':cut,'pp_counts':counts,'prefix_R':charged,'pencils':[json.loads(s) for s in proc.stdout.splitlines()]}

def run():
    frames=[]
    with tempfile.TemporaryDirectory() as td:
        exe=compiler(td)
        for b in ANCHORS:
            for n,filtered,dims in [(64,False,BASE),(96,False,(64,80,96)),(64,True,BASE)]:
                f=price(b,n,filtered)
                f['pencils']=pencil(f,dims,exe)
                f['witness_1221_D']=quadratic_box(f['D'],(1,2,2,1))
                if n==64 and not filtered and b in ANCHORS[:6]:
                    control=next(row for row in json.loads((HERE.parent/'inputs/v25/w1/receipt.json').read_text())['anchors'] if row['anchor']==b)
                    for old,new in [(control['D'],f['D']),(control['G'],f['G']),
                                    (control['R'],[[sum(x[0] for x in trip),sum(x[1] for x in trip)] for trip in zip(*f['R_layers'])])]:
                        assert all(x[0]<=y[1] and y[0]<=x[1] for x,y in zip(old,new))
                    for old,new in zip(control['pencils'],f['pencils']):
                        l,u=old['min_DminusR_over_G_grid20']
                        assert new['tcrit_grid21'][0]<=-l and -u<=new['tcrit_grid21'][1]
                frames.append(f)
                print('W2:',b,n,f['space'],flush=True)
        tail=Path(td)/'tail'
        subprocess.run(['c++','-O2','-Wall','-Wextra','-Werror','-std=c++17','-I',str(td),
                        str(HERE/'tail.cpp'),'-lgmpxx','-lgmp','-o',str(tail)],check=True)
        for f in frames:
            if f['space']=='hyperbolic_cubic':
                f['signed_intermediate_horizon']=signed_horizon(f,tail)
        # Direct same-mesh control for the original v25 four-coordinate witness.
        matched=price(360360,4,True,mesh=67)
        matched['pencils']=pencil(matched,(4,),exe)
        matched['witness_1221_D']=quadratic_box(matched['D'],(1,2,2,1))
    from attribution import direction
    for f in frames:
        if f['space']=='basis_A':
            f['layer_direction']=direction(f)
    return {'grid_lag':str(Q),'grid_tcrit':2**21,'grid_spectrum':2**20,'frames':frames,
            'matched_v25_spacing_hyperbolic_control':matched}

def peer(data):
    aa=[f for f in data['frames'] if f['space']=='basis_A' and f['depth']==64]
    tt={f"B_{f['B']}":str(f['pencils'][-1]['tcrit_grid21'])+'/2097152' for f in aa[:-1]}
    hh=[f for f in data['frames'] if f['space']=='hyperbolic_cubic']
    hs=[v for f in hh for v in f['pencils']]
    witness=data['matched_v25_spacing_hyperbolic_control']['witness_1221_D']
    assert witness[0]>0 or witness[1]<0
    pos=[v['rho_grid20'] for v in hs if 'rho_grid20' in v]
    mx=[max(x[i] for x in pos) for i in (0,1)] if pos else []
    return {'grh14_three_way_lcm_anchor_folding_verified':True,'basis_a_t_crit_by_B_dim64':tt,
        't_crit_scaling_vs_grh14_layers':'Basis A n64 tcrit rises from [1675014,1675015]/2^21 at B=12 to [8970423,8970424]/2^21 at B=1441440, crossing 41/10 at B=720720. At B=1441440 the n96 threshold is [12303652,12303653]/2^21. On the n64 B=360360 near-extremal common vector, the p^1 layer contributes about +3.145, the even and odd>=3 layers about -0.580 and -0.210. All B have exact additive vector prices and independent removal tests. Uniform growth rate open.',
        'grh49b_hyperbolic_compact_pole_filter_defeats_1221_at_B360360':witness[0]>0,
        'grh50b_gram_whitened_D_all_frames_PD':all(v['D']=='PD' for v in hs),
        'grh49b_grh50b_max_rho_tested':str(mx)+'/1048576 over '+str(len(pos))+' positive-denominator frames of '+str(len(hs))+'; all others lack a verified positive denominator.',
        'all_dim_uniform_operator_bound_status':'Original raw coercivity fails on growing fixed-mesh and shrinking-mesh GRH49b cubic continuations by an exactly transported witness. All-dimension calibrated bound open. A finite t=6 repair and nonzero interior signed-tail prices appear in the spectral receipt.',
        'w2_guards':['GRH14 folds all even powers, including p^4, into the square-root anchor. Odd powers >=3 form the third layer. Each charge retains its actual p^e address.','Whitening is represented by the definite generalized pencil with the native autocorrelation Gram. Congruence preserves the inertia of D.','Positive-definite Weil W, raw D coercivity, and zero prime tail C_H are separate tests. Finite measurements cannot settle all-dimension scaling.']}
if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');opt=parser.parse_args()
    data=run()
    data['physical_carriers']=ledger(ANCHORS,sieve)
    from refine import refine
    data['high_precision_W']=refine(data['frames'])
    from calibrated import price as calibration
    data['finite_calibration_t6']=calibration(data)
    for name,obj in [('receipt',data),('peer',peer(data))]:
        blob=(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n').encode()
        path=HERE/(name+'.json')
        if opt.write:path.write_bytes(blob)
        else:assert path.read_bytes()==blob,name
        print(sha256(blob).hexdigest(),name)
