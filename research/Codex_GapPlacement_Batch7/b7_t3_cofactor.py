"""Directed cofactor-density quadrature on exact integer product intervals."""
from fractions import Fraction
from math import isqrt

import numpy as np

from b7_common import root, ls, m4
from b7_exact_log import Q, lb, ceiling
from b7_t3_phase import Q as RECIP

EDGES=((1,1),(6,5),(13,10),(7,5),(3,2),(8,5),(17,10),(2,1))
LABELS=('<1','[1,1.2)','[1.2,1.3)','[1.3,1.4)','[1.4,1.5)','[1.5,1.6)','[1.6,1.7)','[1.7,2)','[2,inf)')


def cutoffs(S,z):
    return [root(S**(2*b)//z**a,b) for a,b in EDGES]


def ratio0(x,y):
    return str(Fraction(x,y)) if y else None


def f(x):
    return str(Fraction(x,Q))


def fr(x,y):
    return (x*Q//y,ceiling(x*Q,y))


def mul(x,y,yq=Q):
    return x[0]*y[0]//yq,ceiling(x[1]*y[1],yq)


def out(x):
    return [f(v) for v in x]


def sub(x,y):
    return x[0]-y[1],x[1]-y[0]


def cofactor_density(S,L,H):
    ell=lb(S*S,H)[0];hi=lb(S*S,L)[1]
    assert ell>2*Q
    asym=(2*Q*Q//hi,ceiling(2*Q*Q,ell))
    # x -> 2*(x-1)/x^2 decreases on x > 2.
    model=(2*Q*Q*(hi-Q)//(hi*hi),ceiling(2*Q*Q*(ell-Q),ell*ell))
    return asym,model


def support(p,pre,mid,q,lower,upper):
    lo=np.maximum(q,np.searchsorted(p,np.uint64(lower-1)//mid,'right'))
    hi=np.maximum(lo,np.searchsorted(p,np.uint64(upper)//mid,'right'))
    diff=pre[hi]-pre[lo]
    cnt=hi.astype(np.uint64)-lo
    return int(cnt.sum()),int((diff//mid).sum()),int(((diff+cnt+mid-1)//mid).sum())


def cofactor_analysis(shells,b,p,pre,cut,rows):
    S,z,c=b['S'],b['z'],b['c']
    q=int(np.searchsorted(p,c,'right'))
    mid=p[int(np.searchsorted(p,z,'right')):q]
    V=Fraction(b['early_wheel_density'])
    vmax=2*V
    cap=b['ambient'][1]-b['ambient'][0]+1
    bl=int(mid[0])*int(p[q])
    fmin=min(s['bounds'][0] for s in shells)
    assert (cap//int(mid[0]))**2<=fmin
    # The same ambient dense pair bank is valid on all shells of the block.
    start=bl.bit_length()-1
    last=cap.bit_length()-1
    bank={}
    aggregate=np.zeros((9,8),dtype=np.int64)
    per_bin_pairs=[0]*9
    mult_sum=[[0,0] for _ in range(9)]
    lb_sum=[[0,0] for _ in range(9)]
    density_sum=[[0,0] for _ in range(9)]
    recip_sum=[[0,0] for _ in range(9)]
    for lg in range(start,last+1):
        width=1<<(lg-6)
        for i in range(64):
            lo=max(bl,(64+i)*width);hi=min(cap,(65+i)*width-1)
            if lo>hi:continue
            for u,(a,h) in enumerate(zip([cap,*cut],[*cut,0])):
                A=max(lo,h+1);H=min(hi,a)
                if A>H:continue
                n,rlo,rhi=support(p,pre,mid,q,A,H)
                if not n:continue
                x,y=cofactor_density(S,A,H)
                bank[(lg*64+i,u)]=(x,y)
                per_bin_pairs[u]+=n
                r=(rlo,rhi)
                for j,v in enumerate(mul(r,x,RECIP)):mult_sum[u][j]+=v
                for j,v in enumerate(mul(r,y,RECIP)):lb_sum[u][j]+=v
                for j,v in enumerate(r):recip_sum[u][j]+=v
                for j,v in enumerate(x):density_sum[u][j]+=v*n
    keys=('cof_ref','cof_mult','cof_lower_model','cof_lift_hit','cof_lift_mult','cof_residual',
          'cof_weighted_phase','cof_mult_residual','cof_exact_dense')
    blocks={k:[0,0] for k in keys}
    coeff_bin=[{'N':0,'P':0,'ref':[0,0],'rough_numerator':0,'rough_denominator':0} for k in LABELS]
    floors=[[],[],[]]
    b['u_cof_intervals']=LABELS
    b['cofactor_integer_product_thresholds']=cut
    b['cofactor_density_S2_anchor']=S*S
    for shell in shells:
        ch=shell.pop('cofactor_hits')
        W=shell['bounds'][1]-shell['bounds'][0]+1
        T=shell['T'];P=shell['P_dense'];pi=shell['prime_count']
        delta=Fraction(T,W//2)
        bound=[[0,0] for _ in LABELS]
        observed=ch.sum(axis=0)
        aggregate+=observed
        assert int(observed[:,1::2].sum())==P
        shell['cofactor_regimes']=observed.sum(axis=0).reshape(4,2).tolist()
        for j,u in np.argwhere(ch[:,:,::2].any(axis=2)):
            n=int(ch[j,u,::2].sum())
            x,y=bank[(j,u)]
            for i in (0,1):bound[u][i]+=n*x[i]
        shell['cofactor_bins']=[]
        for u,label in enumerate(LABELS):
            No=int(observed[u,::2].sum());Po=int(observed[u,1::2].sum());pairs=per_bin_pairs[u]
            if not pairs:continue
            a,h=bound[u];mult=[(W//2)*v for v in mult_sum[u]];LB=[(W//2)*v for v in lb_sum[u]]
            rr=[(W//2)*v for v in recip_sum[u]]
            ref0lo=rr[0]*vmax.numerator*Q//(vmax.denominator*RECIP)
            ref0hi=ceiling(rr[1]*vmax.numerator*Q,vmax.denominator*RECIP)
            signed={
                'cof_ref':bound[u], 'cof_mult':mult, 'cof_lower_model':LB,
                'cof_lift_hit':sub(bound[u],fr(delta.numerator*No,delta.denominator)),
                'cof_lift_mult':sub(mult,(ref0lo,ref0hi)),
                'cof_residual':sub((Po*Q,Po*Q),bound[u]),
                'cof_weighted_phase':sub(bound[u],mult),
                'cof_mult_residual':sub((Po*Q,Po*Q),mult),
                'cof_exact_dense':(Po*Q,Po*Q),
            }
            for k in keys:
                for j in (0,1):blocks[k][j]+=signed[k][j]
            mean=[density_sum[u][0]//pairs,ceiling(density_sum[u][1],pairs)]
            line={'experiment':'B7-T3-cofactor-bin','S':S,'shell':shell['shell'],'u_bin':label,
                  'candidate_pairs':pairs,'N':No,'P':Po,'P_over_N':ratio0(Po,No),
                  'delta':str(delta),'conditional_lift':ratio0(Po*delta.denominator,No*delta.numerator),
                  'mean_rho_cof':out(mean),'mean_rho_over_delta':out(
                      (mean[0]*delta.denominator//delta.numerator,
                       ceiling(mean[1]*delta.denominator,delta.numerator))),
                  **signed}
            shell['cofactor_bins'].append(line)
            rr=coeff_bin[u]
            rr['N']+=No;rr['P']+=Po
            for j in (0,1):rr['ref'][j]+=bound[u][j]
            rows.append({k:v for k,v in line.items() if not isinstance(v,(dict,list))}|
                        {k+s:f(v[j]) for k,v in signed.items() for j,s in enumerate(('_lo','_hi'))}|
                        {'mean_rho_lo':line['mean_rho_cof'][0],'mean_rho_hi':line['mean_rho_cof'][1],
                         'mean_rho_over_delta_lo':line['mean_rho_over_delta'][0],
                         'mean_rho_over_delta_hi':line['mean_rho_over_delta'][1]})
        base=T-shell['S_A']-shell['S_B']
        mod_as=[sum(y['cof_mult'][j] for y in shell['cofactor_bins']) for j in (0,1)]
        mod_lb=[sum(y['cof_lower_model'][j] for y in shell['cofactor_bins']) for j in (0,1)]
        row=base+P
        assert row<=pi
        shell['H1_actual_dense_floor']=row
        shell['H1_cofactor_model_range']=[base+mod_as[0]//Q,base+ceiling(mod_as[1],Q)]
        shell['H1_cofactor_lower_model_range']=[base+mod_lb[0]//Q,base+ceiling(mod_lb[1],Q)]
        floors[0].append(row)
        floors[1].append(shell['H1_cofactor_model_range'][0])
        floors[2].append(shell['H1_cofactor_lower_model_range'][0])
    total=sum(x['prime_count'] for x in shells)
    b['cofactor_fixed_scale']=Q
    b['cofactor_regime_columns']=['raw_odd_hits','rough_hits']
    b['cofactor_exact_regimes']=aggregate.sum(axis=0).reshape(4,2).tolist()
    assert b['cofactor_exact_regimes'][0][0]==b['cofactor_exact_regimes'][0][1]
    assert b['cofactor_exact_regimes'][1][1]==0
    b['cofactor_terms']=blocks
    b['cofactor_block_bins']=coeff_bin
    b['cofactor_floor_comparison']={k:{'total':sum(v),'LS2':ls(v),'M4':m4(v)}
            for k,v in zip(('actual_dense','asymptotic_model_lower_endpoint','lower_density_model_lower_endpoint'),floors)}
    for k,v in blocks.items():
        rows.append({'experiment':'B7-T3-cofactor-scale','S':S,'term':k,
                     'lo':f(v[0]),'hi':f(v[1]),
                     'over_pi_lo':ratio0(v[0],Q*total),'over_pi_hi':ratio0(v[1],Q*total)})
    for i,(n,pn) in enumerate(b['cofactor_exact_regimes'],1):
        rows.append({'experiment':'B7-T3-regime','S':S,'regime':i,'N':n,'P':pn,
                     'conditional_fraction':ratio0(pn,n)})
