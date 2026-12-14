"""Reprice every prospective incidence forecast input, including inherited zero laws."""
import json
from fractions import Fraction
from raw_refine import run as recompute
from heron_forecast import get_charge,SCALE
from verify import check,BASE
def main():
    for p in sorted((BASE/'witnesses').glob('*.json')):assert check(p.name)
    raw=json.loads((BASE/'heron_raw_budget.json').read_bytes())
    lo,hi=get_charge(32768,6)
    assert [Fraction(lo,SCALE),Fraction(hi,SCALE)]==list(map(Fraction,raw['B_safe_interval']))
    old=(BASE/'refined_raw_budget.json').read_bytes()
    recompute()
    assert old==(BASE/'refined_raw_budget.json').read_bytes()
if __name__=='__main__':main()
