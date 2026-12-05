"""Small, exhaustive oracles for inclusive residues, signs, periodicity and rounding."""
from itertools import product
from crest_fibers import envelope, prefix_table


def check():
    cases = phases = divisor_heads = 0
    for W in (6,30,42,70,210):
        ds = [d for d in range(1,W+1) if W%d==0]
        for x,y,z in product((-2,0,2),(-1,1),(0,3)):
            nums = {d: (x*(d%3)+y*(d%5)-z) for d in ds[:-1]}
            nums[W] = -sum(n*(W//d) for d,n in nums.items())
            bank=dict(period=W,numerators=nums,denominator=7)
            heights=[sum(n*(j//d) for d,n in nums.items()) for j in range(W)]
            for H in ds:
                data=envelope(bank,H)
                L,U=data['numerator_lower'],data['numerator_upper']
                assert L<=min(heights)<=max(heights)<=U
                if W//H==1 or sum(1 for k in ds if (W//H)%k==0)<=2:
                    assert [L,U]==[min(heights),max(heights)]
                table=prefix_table(bank,3*W+1,data)
                for j in range(1,3*W+2):
                    assert table[1][j]==7-heights[j%W]
                divisor_heads+=1
            cases+=1
            phases+=W
    for invalid in (0,-1,4):
        try:
            envelope({'period':6,'denominator':1,'numerators':{1:1,6:-6}},invalid)
        except ValueError:
            continue
        raise AssertionError('invalid head was accepted')
    return dict(banks_checked=cases,physical_oracle_positions=phases,head_checks=divisor_heads)


if __name__=='__main__':
    print(check())
