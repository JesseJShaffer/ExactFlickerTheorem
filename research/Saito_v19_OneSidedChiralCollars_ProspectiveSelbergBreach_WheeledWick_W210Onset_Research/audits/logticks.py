"""Independent directed-log audit and the integer midpoint test for the binary64 control."""
from decimal import Decimal,localcontext
from fractions import Fraction
from importlib.util import spec_from_file_location,module_from_spec
from math import isqrt
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def module(file):
    spec=spec_from_file_location('standalone_'+file.parent.name,file)
    obj=module_from_spec(spec);spec.loader.exec_module(obj);return obj
def run():
    gram=module(ROOT/'w2/exact.py');wick=module(ROOT/'w3/common.py')
    vals={3,5,7,13,47,1031,4097,6501,6502,6550}
    for k in range(2,37):
        vals.update([2**k-1,2**k,2**k+1])
    widths=[0,0]
    with localcontext() as ctx:
        ctx.prec=115
        for x in sorted(vals):
            a=Decimal(x).ln()
            lower=Fraction(a.next_minus());upper=Fraction(a.next_plus())
            for j,(f,scale) in enumerate(((gram.ln,gram.S),(wick.log,wick.T))):
                lo,hi=f(x)
                assert Fraction(lo,scale)<=lower<=upper<=Fraction(hi,scale),(x,j,lo,hi)
                widths[j]=max(widths[j],hi-lo)
    raw=2<<132;lo=isqrt(raw);approx=int(float(2)**0.5*(1<<66))
    assert lo*lo<=raw<(lo+1)**2 and approx-lo==7134
    return dict(evidence_class='CERTIFIED_FINITE',log_inputs=len(vals),reference_decimal_digits=115,
        maximum_interval_width_in_input_ticks=widths,log_fractional_bits=[190,176],
        exact_sqrt2_floor=lo,binary64_tick=approx,excess=approx-lo)
if __name__=='__main__':print(run())
