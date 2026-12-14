"""Search in integer units. The kernel checks every selected band and row."""
from bisect import bisect_right
from functools import cache
from make_prefix import bank, pulse

S = 1000000
M = S*S
ps, hs, rs = bank(50000)


@cache
def scales(x):
    # Match logRead in PrimeBracketCheck, rounding outwards.
    v = x
    for _ in range(9):
        v *= v
    k = v.bit_length()-1
    return k, k*693147//512, (k+1)*693148//512+1


def bonus(x):
    steps = (180000,560000,800000,1050000,1280000,1460000)
    return steps[bisect_right([50,100,256,1024,8192],x)]


def row(d,r):
    _, g, code = rs[d]
    if r == 4:
        g = max(17,50000//d,g)
    return d, g, bisect_right(ps,g), *scales(d), *scales(g), code


cores = [[row(d,r) for d in hs if pulse(r*rs[d][0],d) and (r==2 or d<=20000)]
         for r in (2,3,4)]


def simple(entry, a,b,h,u):
    d,_,i,_,f = entry[:5]
    if a < 17*d:
        return 0
    if b:
        c = bonus(a//d)
        if b >= 65536*d:
            c = min(c,800000)
        l = u-f
        gain = (957000*l+S*c)*u*S//(l*l*d)
    else:
        gain = 957000*S//d
    return max(0,gain-i*h*S//a-1)


def extra(entry, a,b,h,u,ka):
    if a <= 100000000:
        return 0
    d,g,i,k,_,_,_,_,gv,_ = entry
    r = (max(0,ka-k)*4+2304)//4608
    j = 1 << r
    il = 693147*r
    iu = 693148*r
    if il <= gv or j <= g or 17*j*d > a:
        return 0
    mass = max(0,1914000*(il-gv)//(il+gv)+957000*S//iu-i*S//g-1)
    # The switch is a lower bound for log(50000) in millionths.
    gain = (957000*mass*u//(u-10800000) if b else 957000*mass)//d
    cost = (1470000*j//il+1)*(1470000*j//il+2)*h*S//(2*a)+1
    return max(0,gain-cost)


def run(a,b):
    ka,l,h = scales(a)
    u = scales(b)[2] if b else 0
    x = sum(simple(q,a,b,h,u) for q in cores[0])
    y = sum(extra(q,a,b,h,u,ka) for q in cores[2])
    return 2*(x+y)-1043500*S-1340000*M//l-1,x,y
