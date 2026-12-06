"""Reproduce the parent standard finite-cut cap from legal divisibility sources."""
from budget import *
from joint_engine import Joint
def old_standard(n,b,discover=False):
    j=Joint(n,b);p=HERE/'parent_selectors'/f'std_{n}_{b}.dat'
    if not p.exists() and discover:
        j.train(j.stdv,2);(lo,hi),basis=j.solve(j.stdv);pack(p,{'g':basis})
    else:
        w=unpack(p)['g']
        for c in w['cuts']:j.add_square(c)
        lo,hi=j.price(j.stdv,w)
    return lo,hi
if __name__=='__main__':
    for n in [128,256,512,1024,2048,4096,8192,16384,32768]:
        for b in (1,2,6,30):
            lo,hi=old_standard(n,b,True);print(n,b,-ticks(-hi)-ticks(lo),flush=True)
