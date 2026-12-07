"""Independently reprice Script 12, fix the Script 11 denominators at physical addresses."""
from decimal import Decimal as D,localcontext
from fractions import Fraction as F
from math import gcd,prod,isqrt
from pathlib import Path
from cover import candidate
from order import make_prime_certificates,verify_prime_certificates
from law import data, ROOT
import json
def dec(q):return D(q.numerator)/D(q.denominator)
def audit():
    d,ctrl=data();j=json.loads((ROOT/'receipts/w4_law12.json').read_text())
    repaired={};val=[];probes=[];qpos=[];adj=[];xx=[];ys=[];held=[]
    with localcontext() as ctx:
        ctx.prec=85
        for c in ctrl:
            g=int(c['g']);n,rec=d[g];h,K,P=map(int,(c['H'],c['K'],c['ctrl_primes_found']))
            T=round(2*K-2*h*F(c['d_K_all']));delta=F(K,h)-F(T-P,2*h)
            div=[p for p in range(3,g+1,2) if g%p==0 and all(p%i for i in range(2,isqrt(p)+1))]
            s=F(prod(v-1 for v in div),prod(v-2 for v in div))
            u=D(n).ln(); y=u-u.ln()+dec(s).ln()/2-D(g).sqrt();val.append((g,y,dec(delta)))
            if g in (12,154,500,800,802,1132,1400,1584):
                pr=[p for p in range(2,h) if all(p%i for i in range(2,isqrt(p)+1))]
                mask=prod(pr);aa=range(n+2,n+g,2);bb=range(n+g+2,n+g+2+4*h,2)
                actual=[p for p in bb if candidate(p)];qpos+=actual
                assert (sum(gcd(v,mask)==1 for v in aa),sum(gcd(v,mask)==1 for v in bb),len(actual))==(K,T,P)
                assert all(gcd(v,mask)==1 for v in actual)
                probes.append(dict(g=g,P=P,H=h,T=T,K=K,repaired=f'{delta.numerator}/{delta.denominator}'))
            if g>=802:xx.append(D(g).sqrt());ys.append(y+D(g).sqrt())
        def stats(u,v):
            mx=sum(u)/len(u);my=sum(v)/len(v)
            xy=sum((a-mx)*(b-my) for a,b in zip(u,v));vx=sum((a-mx)**2 for a in u);vy=sum((b-my)**2 for b in v)
            return xy/(vx*vy).sqrt(),xy/vx
        slope=stats(xx,ys)[1];assert abs(slope-D(j['slope']['802_1584']['1']))< D('5.1e-11')
        for name,rows in [('all',val),('g500p',[r for r in val if r[0]>=500])]:
            c,m=stats([r[2] for r in rows],[r[1] for r in rows]);ref=j['ols_shielding'][name]['repaired']
            assert abs(c-D(ref['pearson']))<D('5.1e-11') and abs(m-D(ref['OLS_slope']))<D('5.1e-11')
        for group in ('post1584_train_1584','strict28_train_154','heldout_width_multiple_5'):
            row=j[group];given=row['unadjusted_ln_start_predictions']
            for model,pr in given.items():
                errs=[abs(D(pred)-D(d[g][0]).ln()) for g,pred in zip(row['widths'],pr)]
                assert abs(sum(errs)/len(errs)-D(row['model_scores'][model]['raw_MAE_log']))<D('1.1e-10')
                offset=D(row['model_scores'][model]['offset_log'])
                calibrated=[abs(D(pred)+offset-D(d[g][0]).ln()) for g,pred in zip(row['widths'],pr)]
                assert abs(sum(calibrated)/len(calibrated)-D(row['model_scores'][model]['record_adjusted_MAE_log']))<D('1.6e-10')
        # Rebuild the two W2 training coefficients and each address target without
        # the primary dyadic logarithm or its quartic inversion implementation.
        def series_factor(g):
            primes=[p for p in range(3,g+1,2) if g%p==0 and all(p%i for i in range(2,isqrt(p)+1))]
            return F(prod(p-1 for p in primes),prod(p-2 for p in primes))
        def bd(n):
            k=n.bit_length()-1
            return F(n,2**k)+k-1
        alt_differences=[];loose_fail=[];tight_fail=[];tight_w1132=None
        for g in range(12,1585,2):
            ps=[v for v in range(3,g+1,2) if g%v==0 and all(v%i for i in range(2,isqrt(v)+1))]
            top=prod(v-1 for v in ps);bot=prod(v-2 for v in ps);f=F(top,bot);n=d[g][0]
            head=bd(n)-bd(n.bit_length())
            good=head+(bd(f.numerator)-bd(f.denominator))/2
            unreduced=head+(bd(top)-bd(bot))/2
            if good!=unreduced:alt_differences.append(g)
            c0=F(123,256)
            if not c0*(unreduced-5)**2<=g<=c0*(unreduced+4)**2:loose_fail.append(g)
            if not c0*(unreduced-5)**2<=g<=c0*(unreduced+2)**2:tight_fail.append(g)
            if g==1132:
                assert c0*(good-5)**2<=g and c0*(good+2)**2<g
                tight_w1132=str(g-c0*(good+2)**2)
        assert tight_w1132
        representation_test=dict(changed_B1_rows=len(alt_differences),example_widths=alt_differences[:8],
            unreduced_wider_failures=loose_fail,unreduced_tighter_failures=tight_fail,
            true_tight_upper_shortfall_g1132=tight_w1132)
        xtrain=[];ytrain=[]
        for g in range(12,1585,2):
            u=D(d[g][0]).ln()
            xtrain.append(D(g).sqrt())
            ytrain.append(u-2*u.ln()+dec(series_factor(g)).ln()/2)
        a=stats(xtrain,ytrain)[1]
        b=sum(ytrain)/len(ytrain)-a*sum(xtrain)/len(xtrain)
        shifts=sorted(y-x for x,y in zip(xtrain,ytrain))
        c=shifts[len(shifts)//2]
        cases=j['post1584_train_1584']['integer_start_inversions_post1584']
        assert len(cases)==28
        for case in cases:
            g=case['g'];s=series_factor(g);x=D(g).sqrt();ell=dec(s).ln()/2
            for name,rank,rhs in [('W1S_raw_start',1,x+2-ell),
                    ('W2S_fixed_raw_start',2,x+c-ell),('W2S_refit_raw_start',2,a*x+b-ell)]:
                n=case[name];u=D(n).ln();v=D(n+1).ln()
                assert u-rank*u.ln()<=rhs<v-rank*v.ln(), (name,g)
            for n in case['B1_integer_crossings']:
                def target(m):
                    return bd(m)-bd(m.bit_length())+(bd(s.numerator)-bd(s.denominator))/2-F(19,8)
                assert target(n)>0 and F(123,256)*target(n-1)**2<g<=F(123,256)*target(n)**2
        cv=verify_prime_certificates(make_prime_certificates(qpos));assert set(qpos)<=cv
    out=dict(exact_source_control_rows=probes,control_primes_proved=len(qpos),control_order_nodes=len(cv),
        dyadic_representation_check=representation_test,separate_decimal_precision=85,independent_post1584_integer_inversions=len(cases),ols_and_slope_checked=True,all_published_MAE_rows_repriced=True,zero_discrepancies=True)
    (ROOT/'receipts/w4_stat_audit.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
if __name__=='__main__':audit()
