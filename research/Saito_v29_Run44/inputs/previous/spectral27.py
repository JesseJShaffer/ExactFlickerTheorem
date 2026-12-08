"""Run41 half-step receiver, corrected knot handling and odd reflection.
Uses inherited directed integer tick quadrature, not external analytical imports.
Every dimension uses support inside its declared prime-power cutoff.
"""
import sys,json
from pathlib import Path
import inherited_r41_weil as w
from fg_engine import ipow
S=w.HI_SCALE
ROOT=Path(__file__).resolve().parent

def add(x,y):return w.tp_add(x,y)
def mul(x,y):return w.tp_mul(x,y,S)
def div(x,y):return w.tp_div(x,y,S)
def sc(x,a,b=1):return w.tp_scale_rat(x,a,b)
def neg(x):return w.tp_neg(x)
def ex(x):return w.tp_exp_neg_hi(x,S)
def cosh(x):return w.tp_cosh_hi(x,S)
def pt(v):return (v*S,v*S)

def prime_moments(B,delta,cells,table):
    data={s:[[(0,0) for _ in range(8)] for _ in range(cells)] for s in ('primorial','sqrt_even','odd_ge3','total')}
    knots=0;straddle=0;counts=[0,0,0]
    for n,p,e,lp,y,wt in table:
        if n>B:break
        if n==B:continue
        x=div(y,delta);lo=x[0]//S;hi=x[1]//S
        if lo!=hi:
            assert hi==lo+1
            # Determine true side by exact integer power comparison, rather than
            # extrapolating a local polynomial across a knot.
            q=ipow(n,cells);k=ipow(B,hi)
            if q==k:cell=hi;v=(0,0);knots+=1
            elif q<k:cell=lo;v=(max(0,x[0]-cell*S),min(S,x[1]-cell*S));straddle+=1
            else:cell=hi;v=(max(0,x[0]-cell*S),min(S,x[1]-cell*S));straddle+=1
        else:cell=lo;v=(max(0,x[0]-cell*S),min(S,x[1]-cell*S))
        assert 0<=cell<cells and 0<=v[0]<=v[1]<=S
        j=0 if e==1 else (1 if e%2==0 else 2);counts[j]+=1
        key=('primorial','sqrt_even','odd_ge3')[j]
        for k in range(8):
            data[key][cell][k]=add(data[key][cell][k],wt)
            wt=mul(wt,v)
    for c in range(cells):
        for k in range(8):
            data['total'][c][k]=add(add(data['primorial'][c][k],data['sqrt_even'][c][k]),data['odd_ge3'][c][k])
    return data,{'exact_knots':knots,'resolved_nonknot_straddles':straddle,'layers':counts}

def basis(n,sign):
    v=[((i,1),(n-1-i,sign)) for i in range(n//2)]
    if n%2 and sign==1:v.append(((n//2,1),))
    return v

def sector(lags,n,sign,side):
    b=basis(n,sign);N=len(b);out=[]
    for i in range(N):
        row=[];radius=0
        for j in range(N):
            lo=hi=0
            for x,a in b[i]:
                for y,c in b[j]:
                    L,U=lags[abs(x-y)]
                    if a*c>0:lo+=L;hi+=U
                    else:lo-=U;hi-=L
            row.append(lo+hi);radius+=hi-lo
        row[i]+=side*radius;out.append(row)
    return out

def pd(lags,n,side=-1):
    return all(w.bareiss_sylvester_pd(M)[0] for M in (sector(lags,n,1,side),sector(lags,n,-1,side)) if M)

def status(lags,n):
    return 'PD' if pd(lags,n,-1) else ('NON_PD' if not pd(lags,n,1) else 'UNRESOLVED')

def lags_combine(a,b,s,t):return w.combine_lag_boxes(a,s,b,t)

def tail_bound(delta,kind,support,K,J=8):
    # arch kernel 2 exp(-u/2)/(1-exp(-2u)); far lag origin=0.
    # k=0 term vanishes by Laplace pole cancellation. For 1<=j<J,
    # exact filter factor (2 cosh(c_j hf)-al)^2 times base correlation.
    # Base correlation nonnegative, even, known integral C*delta^2.
    al=sc(cosh(sc(delta,1,2)),2);base_s=support-2
    raw,denom={'cubicBSpline':(w.B7_RAW_INT,5040),'fejerTent':(w.B3_RAW_INT,6),'sonine':(w.SONINE_RAW_INT,30)}[kind]
    I=(0,0)
    for row in raw.values():
        for j,c in enumerate(row):I=add(I,sc(pt(c),1,denom*(j+1)))
    assert I[0]>0
    mass=mul(mul(delta,delta),I);total=(0,0)
    for j in range(1,J):
        cnum=1+4*j
        fac=w.tp_sub(sc(cosh(sc(delta,cnum,2)),2),al)
        fac=(max(0,fac[0]),max(0,fac[1]));fac2=mul(fac,fac)
        M=mul(mul(mass,fac2),cosh(sc(delta,cnum*base_s,2)))
        first=ex(sc(delta,cnum*K));ratio=ex(sc(delta,cnum))
        total=add(total,div(mul(M,first),w.tp_sub(pt(1),ratio)))
    # all later j, L1 norm of filter via absolute 5 taps: (al+2)^2.
    cnum=1+4*J;gap=2*K-support;assert gap>0
    l1=mul(mass,mul(add(al,pt(2)),add(al,pt(2))))
    e=ex(sc(delta,cnum*gap,2));d1=w.tp_sub(pt(1),ex(sc(delta,cnum)));d2=w.tp_sub(pt(1),ex(sc(delta,2*gap)))
    total=add(total,div(mul(l1,e),mul(d1,d2)))
    return sc(total,2)

def symbol_certificate(lags,tail):
    # prefix symbol and Lipschitz remainder. All higher G lags vanish.
    K=len(lags);lip=sum(r*max(abs(l),abs(h)) for r,(l,h) in enumerate(lags))
    for J in (256,1024,4096):
        tab=[w.tp_cos_any_hi(sc(w.TWO_PI_HI,i,J)) for i in range(J//2+1)]
        tab.extend(tab[J-i] for i in range(J//2+1,J))
        mn=min(lags[0][0]+2*sum(mul(lags[r],tab[(r*q)%J])[0] for r in range(1,K)) for q in range(J//2+1))
        correction=sc(mul(w.TWO_PI_HI,(lip,lip)),1,J)[1]
        floor=mn-correction-tail
        if floor>0:break
    return {'grid':J,'grid_min_lower':mn,'Lipschitz_deduction':correction,'infinite_tail_upper':tail,'symbol_lower':floor,'positive':floor>0}

def main():
    out=[];table=w.build_prime_power_table(w.build_prime_bank_pure_addition(1441440),1441440)
    print('prime powers',len(table),flush=True)
    for B in (360360,720720,1441440):
        for cells,dims in ((134,(3,15,31,63,64,65)),(196,(95,96))):
            delta=sc(w.tp_ln_nat_hi(B),1,cells)
            gamma,chk=w.compute_gamma_bank_certified(delta,cells,max_deg=7,do_256_check=True)
            pb,knot=prime_moments(B,delta,cells,table)
            for kind in ('cubicBSpline','fejerTent','sonine'):
                rows,s,deg=w.build_grh49b_rows_hi(kind,delta,delta,1);n=max(dims);assert 2*(n-1)+s<=cells
                lags=w.assemble_weil_lags_hi(rows,s,deg,delta,2,n,gamma,pb)
                states=[]
                for d in dims:
                    rec={'n':d,**{k:status(lags[k],d) for k in ('D','G','W')},'D_minus_R':status(lags_combine(lags['D'],lags['R'],1,-1),d),'twoD_minus_R':status(lags_combine(lags['D'],lags['R'],2,-1),d)}
                    states.append(rec)
                K=min(48,n);T=tail_bound(delta,kind,s,K)
                ds=symbol_certificate(lags['D'][:K],T[1]);gs=symbol_certificate(lags['G'][:K],0)
                witness={k:list(w.eval_toeplitz_quad_pincer_hi(lags[k][:4],(1,2,2,1))) for k in ('D','G','W')}
                rec={'B':B,'mesh_cells':cells,'kind':kind,'knot':knot,'lags':{k:lags[k] for k in ('D','G','R','W')},'witness_1221':witness,'states':states,'all_dim_D':ds,'all_dim_G':gs,'arch_check':chk,'scale':S}
                out.append(rec);ROOT.joinpath('results','spectral.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
                print(B,cells,kind,'states',states,'witness',witness['D'],'D symbol',ds['symbol_lower'],'G symbol',gs['symbol_lower'],flush=True)
    assert status([(5,5),(4,4),(0,0)],3)=='NON_PD'
if __name__=='__main__':main()
