"""A genuinely pre-opening stress forecast, using no shell factorization."""
import json
from decimal import Decimal as D, localcontext
from math import isqrt
from pathlib import Path

def main():
    with localcontext() as ctx:
        ctx.prec=55
        # Heuristic rough surviving semiprime density at the cube boundary is log(2)/log(x).
        wheels={}
        for w,num,den in [(6,1,3),(30,4,15)]:
            center=(1+D(10)*D(2).ln())/(2*D(num)/D(den))
            wheels[w]=dict(central_N=str(center.exp().quantize(D('0.01'))),
                sensitivity_bracket=[int((center-1).exp()),int((center+1).exp())+1],
                plain_mertens_center_N=str(((3*(-D('0.57721566490153286060651209')).exp()-1+D('0.1'))/(D('0.2')*D(num)/D(den))).exp().quantize(D('0.01'))))
    n0=131072
    p=2
    while p**3<=(n0+1)**2 or any(p%a==0 for a in range(2,isqrt(p)+1)):
        p+=1
    result=dict(id='F8',target_label_queries=0,evidence_class='PROSPECTIVE_SEALED',
        published_bracket=[131073,145000],first_break_point_guess=isqrt(p**3),point_rule_prime=p,
        point_method='First prime cube above published lower endpoint; a stress prediction, no assertion that every prior shell passed.',
        wheel_quantile_models=wheels,sensitivity='Log N center +/- 1; heuristic, not a confidence interval or first-failure theorem.')
    (Path(__file__).resolve().parents[1]/'forecasts'/'F8.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
if __name__=='__main__': main()
