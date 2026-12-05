"""Exact minimax of a finite payoff table for common-phase convex mixtures."""
from fractions import Fraction as F


def equilibrium(bounds):
    """Rows are receivers, columns are common phases. Inputs are intervals for B/N."""
    phase_count=len(bounds[0])
    receiver_count=len(bounds)
    payoff=[[(l+h)/2 for l,h in row] for row in bounds]
    shift=1-min(min(row) for row in payoff)
    # Maximize sum(y_s) with (payoff+shift)y <= 1. Positive shifted
    # payoffs make this the usual finite matrix game after normalization.
    tab=[]
    for i,row in enumerate(payoff):
        tab.append([v+shift for v in row]+[F(i==k) for k in range(receiver_count)]+[F(1)])
    objective=[F(-1)]*phase_count+[F(0)]*(receiver_count+1)
    tab.append(objective)
    basis=list(range(phase_count,phase_count+receiver_count))
    while True:
        entering=next((j for j,v in enumerate(objective[:-1]) if v<0),None)
        if entering is None: break
        candidates=[i for i in range(receiver_count) if tab[i][entering]>0]
        leaving=min(candidates,key=lambda i:(tab[i][-1]/tab[i][entering],basis[i]))
        divisor=tab[leaving][entering]
        tab[leaving]=[v/divisor for v in tab[leaving]]
        pivot=tab[leaving]
        for i in range(len(tab)):
            if i!=leaving and tab[i][entering]:
                multiplier=tab[i][entering]
                tab[i][:]=[a-multiplier*b for a,b in zip(tab[i],pivot)]
        basis[leaving]=entering
    total=objective[-1]
    weights=[v/total for v in objective[phase_count:-1]]
    adversary=[F(0)]*phase_count
    for i,col in enumerate(basis):
        if col<phase_count: adversary[col]=tab[i][-1]/total
    assert sum(weights)==sum(adversary)==1 and min(weights+adversary)>=0
    vlo=min(sum(weights[i]*payoff[i][j] for i in range(receiver_count)) for j in range(phase_count))
    vhi=max(sum(weight*p for weight,p in zip(adversary,row)) for row in payoff)
    assert vlo==vhi==1/total-shift
    # Adversary distribution certifies the upper bound even after perturbing
    # all interval midpoints to the unknown real logarithmic values.
    lower=min(sum(weights[i]*bounds[i][j][0] for i in range(receiver_count)) for j in range(phase_count))
    upper=max(sum(t*hi for t,(lo,hi) in zip(adversary,row)) for row in bounds)
    return weights,[(i,v) for i,v in enumerate(adversary) if v],(lower,upper)
