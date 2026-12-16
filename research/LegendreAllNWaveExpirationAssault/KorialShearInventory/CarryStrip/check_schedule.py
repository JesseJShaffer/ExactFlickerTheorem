"""Exact coefficient test for the two discarded prime strips and paid lag heads."""
from fractions import Fraction as Q

def check():
    # L=log2 N rounded down, k=L//8, j=L//64000000000000. For j>=1,
    # j+1<=2j, L+2<=8*(k+2). Two strips. Each rung costs at most 21 N/(k+2)^2.
    strips=Q(2*21*2*64*5000000,64000000000000)
    first=Q(1,40)*(Q(1,2)+Q(200000000*80000,64000000000000))
    assert 0<strips<Q(1,1000) and first==Q(3,160) and first+Q(1,1000)<Q(1,50)
    budget=Q(49,50)**2/Q(9,10)
    assert Q(67,100)<Q(169,160)<budget==Q(2401,2250)<Q(16729,10000)
    # Earlier worst-case comb allowance is still too large. Removing small
    # powers of the axes alone cannot justify plugging in the observed price.
    assert Q(35,18)>budget
    for m in (53,54,55,64,128,400,1024):
        L=1<<m
        B=L+2
        j,k=L//64000000000000,L//8
        assert j>=140 and k>=16 and (j+1+2*k)*3+2<=L
        assert 200000000*4*(80000*(j+(B*B).bit_length()-1+7)+5)<=3*B
        assert 1000*42*(j+1)*5000000*B<=(k+2)**2
    return dict(strips=str(strips),first=str(first),threshold=str(budget),
        former=str(Q(169,160)),control_descriptor="earlier rounded input, uncut",
        coarse_constant_suffices=False)

if __name__=="__main__":
    assert __debug__
    print(check())
