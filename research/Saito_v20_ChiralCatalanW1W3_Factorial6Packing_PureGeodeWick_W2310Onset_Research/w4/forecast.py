"""Strict-raw head divisor prices and predeclared five-wheel discovery domain."""
from decimal import Decimal as D, localcontext
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import json, subprocess, sys
SOURCE=Path(__file__).resolve().parent
WHEELS=(2,6,30,210,2310)
N=(10_000,100_000,1_000_000,10_000_000,45_000_000,194_336_943,220_000_000)
def enclosed_model(w, phi):
    with localcontext() as c:
        c.prec=125
        # K=(5 ln(2)+1/2); evaluate 2^(5w/phi)*exp(w/(2phi))
        lo=c.ln(D(2)).next_minus();hi=c.ln(D(2)).next_plus()
        c.rounding='ROUND_FLOOR';arg=(5*lo+D('0.5'))*w/phi
        a=c.exp(arg).next_minus()
        c.rounding='ROUND_CEILING';arg=(5*hi+D('0.5'))*w/phi
        b=c.exp(arg).next_plus()
        assert a<b
        return [str(a),str(b)]
def prime(k):
    return k>=2 and all(k%d for d in range(2,isqrt(k)+1))
def dump(dest,num,**data):
    obj=dict(forecast='F'+str(num),target_label_queries=0,evidence_class='PROSPECTIVE_SEALED',**data)
    (dest/f'F{num}.json').write_text(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n')
def main(dest):
    dest.mkdir(exist_ok=True)
    cases=[(n,w) for w in WHEELS for n in N]+[(34_280_752,210)]
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/'bounds';subprocess.run(['g++','-std=c++17','-O3',SOURCE/'bounds.cpp','-o',exe],check=True)
        lines=subprocess.check_output([exe],input=''.join(f'{n} {w}\n' for n,w in cases),text=True).splitlines()
    atlas=[]
    for case,line in zip(cases,lines,strict=True):
        n,w,A,b2,g2,b4,g4,per=map(int,line.split())
        assert (n,w)==case and 0<=max(b2,g2,b4,g4)<=A and per<=2*n
        atlas.append(dict(N=n,W=w,track='strict_raw',max_period=per,slots=A,union_bonferroni2=b2,union_geode2=g2,union_bonferroni4=b4,union_geode4=g4,alpha_lower=str(Fraction(max(b2,g2,b4,g4),A))))
    samples=sorted({*range(160_000_000,220_000_001,2_000_000),194_336_943})
    assert len(samples)==32
    controls=[]
    for k in (309001,325001,335507,345001,360001):
        p=next(t for t in range(k,k+1000) if gcd(t,2310)==1 and prime(t)); a=isqrt(p**3)
        assert a*a<p**3<(a+1)**2
        controls.append(dict(N=a,p=p,cube=p**3,lane=p%4))
    models=[dict(W=w,phi=sum(gcd(x,w)==1 for x in range(w)),N_interval=enclosed_model(w,sum(gcd(x,w)==1 for x in range(w)))) for w in WHEELS]
    dump(dest,7,models=models,prediction_bracket=[160000000,225000000],samples=samples,cube_controls=controls,alpha=atlas,quantile_rule='least LPF at cumulative rank ceil(9C/10); candidate cube crossing 10*S <= C; strict exception requires LPF>q90 and Omega>=3',refinement_rule='first false-to-true adjacent checkpoint pair in ascending order, integer bisection; inspect offsets -15..14 around right endpoint; report earliest observed only',fourth_order='every product in complete prefix is admissible',physical_anchors=list(N))
    dump(dest,8,W=210,coarse=sorted({*range(28_000_000,33_800_001,100_000),33_794_298,33_794_322}),dense=list(range(33_794_000,33_794_501)),comparison='least on specified sample only',track='strict_raw',max_period=0)
if __name__=='__main__':main(Path(sys.argv[1]) if len(sys.argv)>1 else SOURCE.parent/'forecasts')
