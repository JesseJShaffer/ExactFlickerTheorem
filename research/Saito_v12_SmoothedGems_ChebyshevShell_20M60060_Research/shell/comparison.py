"""Independent analytic comparison; discrete decisions use signed integer bounds."""
from functools import lru_cache
from mpmath import mp
from arithmetic import SCALE,LN2,log_interval


@lru_cache(maxsize=None)
def comparison_ticks(x):
    with mp.workdps(63):
        reference=mp.log(x,2)
        if x&(x-1)==0:
            val=(x.bit_length()-1)<<51
        else:
            val=int(mp.floor(reference*(1<<51)))
        lo,hi=log_interval(x)
        assert mp.mpf(lo)/LN2[1]-mp.mpf('1e-55')<=reference<=mp.mpf(hi)/LN2[0]+mp.mpf('1e-55')
        return val


def mp_anchor():
    return {'evidence_class':'CERTIFIED_FINITE','analytic_comparison_decimal_digits':63,'analytic_comparison_binary_tick_scale':1<<51,
            'arithmetic_log_tick_scale':SCALE,'each_individual_reference_within_directed_log_interval':True}
