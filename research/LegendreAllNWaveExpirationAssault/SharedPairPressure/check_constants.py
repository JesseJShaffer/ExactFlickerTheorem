"""Test the limiting constants of specific existing inequalities. No data extrapolation."""
from fractions import Fraction as Q


def constant_check():
    # All coefficients here use N / floor(log2 N) as the count unit.
    # Early comb k/log2 N -> 1/6 from below, Hz/N -> 0. See the note for the schedule.
    carrier_min = Q(3,5000000)
    carrier_max = Q(4*3)
    middle_limit = Q(7,24)
    early_gram = middle_limit*(4*6)**2
    middle_charge = Q(5,3)*early_gram
    cost_ratio_floor = middle_charge / (carrier_min*carrier_min)
    cost_ratio_best = middle_charge / (carrier_max*carrier_max)
    assert cost_ratio_floor > cost_ratio_best == Q(35,18) > 1
    # For the joint test itself, with no comb majorization.
    rate = Q(7,16)/3 + (Q(7,16)+middle_limit)/5
    assert 3*rate == Q(7,8)
    large = Q(3,10)
    toll = Q(1,40)
    miss = ((1-toll)**2/large-toll)/3
    assert miss == Q(503,480)
    assert Q(16729,10000)>1/(3*rate)>miss>1>Q(67,100)
    assert (1-toll-Q(1,45))**2 > large*(3+toll)
    assert (1-toll-Q(2,15))**2 > Q(7,30)*(3+toll)
    return dict(comb_admissible=False,early_gram=str(early_gram),
                middle_only_over_lower_carrier_sq=str(cost_ratio_floor),
                middle_only_over_upper_carrier_sq=str(cost_ratio_best),
                missed_shell_minimum=str(miss),limiting_required=str(1/(3*rate)),
                control_rounded="16729/10000",physical_rounded="67/100")


if __name__=="__main__":
    print(constant_check())
