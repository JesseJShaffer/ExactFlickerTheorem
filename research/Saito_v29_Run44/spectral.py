"""One-sided finite Weil certificates; fresh low B and sealed high B lags."""
from native import *
import spectral_kernel as sk
w=sk.w
S=sk.S

def run_spectral(bank):
    old=json.loads((ROOT/'inputs/previous/halfstep_lags.json').read_text());out=[]
    table=w.build_prime_power_table(bank,27720)
    for B in (12,60,720,2520,27720,360360,720720):
        if B<360360:
            delta=sk.sc(w.tp_ln_nat_hi(B),1,134)
            gamma,chk=w.compute_gamma_bank_certified(delta,134,max_deg=7,do_256_check=False)
            pb,knot=sk.prime_moments(B,delta,134,table)
            rs=[]
            for kind in ('cubicBSpline','fejerTent','sonine'):
                rows,s,deg=w.build_grh49b_rows_hi(kind,delta,delta,1)
                lags=w.assemble_weil_lags_hi(rows,s,deg,delta,2,65,gamma,pb)
                # independently recombine the three channels at the interval level
                for j in range(65):
                    u=sk.add(sk.add(lags['P_primorial'][j],lags['P_sqrt_even'][j]),lags['P_odd_ge3'][j]);v=lags['P_total'][j]
                    assert max(u[0],v[0])<=min(u[1],v[1])
                rs.append({'B':B,'kind':kind,'lags':{k:lags[k] for k in ('D','R','G','W')},'scale':S,'fresh_three_channel':True,'layers':knot['layers']})
        else:rs=[dict(x,fresh_three_channel=False) for x in old if x['B']==B]
        for r in rs:
            # Use conservative inherited Run43 global deduction 0.0007965505,
            # rounded up to 0.000797; not an independent new analytic tail proof.
            tail=797*S//1000000
            lags=r['lags'];results=[];assert r['scale']==S
            for L in (65,):
                # Fejer taper K=(1-d/L)_+, sum of first 65 weights =33.
                W=[sk.sc(tuple(v),max(0,L-d),L) for d,v in enumerate(lags['W'])]
                D=[sk.sc(tuple(v),max(0,L-d),L) for d,v in enumerate(lags['D'])]
                Wminus=sk.lags_combine(lags['D'],lags['R'],1,-1)
                upper=[sk.sc(v,max(0,L-d),L) for d,v in enumerate(Wminus)]
                # PD after independent conservative extra diagonal debit.
                debit=[(W[0][0]-tail,W[0][1]-tail)]+W[1:]
                states=[]
                for n in (15,24,31,63,64,65):
                    states.append({'n':n,'one_sided_PD_after_tail':sk.pd(debit,n),'two_sided_upper_PD':sk.pd(upper,n),'upper_cone_status':sk.status(upper,n),'D_PD':sk.pd(D,n)})
                # finite-dimensional Weyl margin; test a uniform rational lower bound.
                lo=0;hi=max(0,debit[0][1]);
                if states[-1]['one_sided_PD_after_tail']:
                    for _ in range(12):
                        m=(lo+hi+1)//2;q=[(debit[0][0]-m,debit[0][1]-m)]+debit[1:]
                        if sk.pd(q,65):lo=m
                        else:hi=m-1
                sym=sk.symbol_certificate(debit,0) # finite-support tapered symbol (not unweighted all-dim)
                J=256;tab=[w.tp_cos_any_hi(sk.sc(w.TWO_PI_HI,i,J)) for i in range(J//2+1)];tab.extend(tab[J-i] for i in range(J//2+1,J))
                v,q=min((debit[0][1]+2*sum(sk.mul(debit[d],tab[(d*j)%J])[1] for d in range(1,65)),j) for j in range(J//2+1));sym['sample_min_upper_ticks']=v;sym['sample_min_angle_fraction']=rat(q,J)
                results.append({'L':L,'L_eff_n65':rat(sum(max(0,L-d) for d in range(65)),L),'tail_extra_ticks':tail,'finite_n65_margin_lower_ticks':lo,'states':states,'tapered_symbol':sym})
            out.append({'B':B,'kind':r['kind'],'fresh_three_channel':r['fresh_three_channel'],'lags':lags,'results':results,'scale':S})
        print('spectral',B,[(x['kind'],x['results'][0]['states'][-1]['one_sided_PD_after_tail']) for x in out if x['B']==B],flush=True)
    save('spectral',out)
