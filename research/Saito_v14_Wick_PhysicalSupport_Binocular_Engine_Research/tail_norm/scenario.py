from fractions import Fraction
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
BASES = (20_000_000, 50_000_000)
OFFSETS = (0,1,2,4,6,8,10,17,19,455)
NATIVE=(-2,-1,1,2,1,-1)
BIT_SCALE=1<<20

def threshold(n):
    return isqrt(isqrt(isqrt(n**9)))

def encoded(value):
    return (json.dumps(value,sort_keys=True,separators=(',',':'))+'\n').encode()

def rays(rows):
    return sum(NATIVE[i%6]*v[0] for i,v in enumerate(rows)),sum((1 if i%2==0 else -1)*v[0] for i,v in enumerate(rows))

def optimized(vectors):
    # Native unit score = t*native +(1-t)*parity, t in [0,1].
    # The concave rational minimum of affine forms changes slope only at an intersection.
    points={Fraction(0),Fraction(1)}
    for a,b in vectors:
        for c,d in vectors:
            slope=(a-b)-(c-d)
            if slope:
                t=Fraction(d-b,slope)
                if 0<t<1:points.add(t)
    f=lambda t:min(t*x+(1-t)*y for x,y in vectors)
    val=max(f(t) for t in points)
    best=sorted(t for t in points if f(t)==val)
    return {'native_weight':str(best[0]),'optimal_interval':list(map(str,[best[0],best[-1]])),'objective':str(val),'active':[i for i,(x,y) in enumerate(vectors) if best[0]*x+(1-best[0])*y==val]}

def scores(rows,t):
    c=[t*NATIVE[i%6]+(1-t)*(1 if i%2==0 else -1) for i in range(len(rows))]
    a=sum(k*row[0] for k,row in zip(c,rows))
    bits=sum(k*row[1] for k,row in zip(c,rows))
    neg=sum(min(k,0)*row[2] for k,row in zip(c,rows))
    pos=sum(max(k,0)*row[2] for k,row in zip(c,rows))
    return a,(bits+neg)/BIT_SCALE,(bits+pos)/BIT_SCALE

def sampled(n0,delta):
    n=n0+delta
    return ('E%02d'% (n%12)) if n%2==0 else 'odd_shell_index'

def additional_fits(result):
    """Solve the logarithmic outward lower envelope on each coefficient-sign cell."""
    for fit in result['optimizers']:
        group={r['offset']:r['tail'] for r in result['shells'] if (r['base'],r['W'])==(fit['base'],fit['W'])}
        offsets=fit['input_offsets'];base=group[0]
        def intervals(b,t):
            a,l,h=scores(group[b],t);u,p,q=scores(base,t)
            return a-u,l-q,h-p
        knots={Fraction(0),Fraction(1)}
        for i in range(6):
            n=NATIVE[i];p=1 if i%2==0 else -1
            if n!=p:
                kink=Fraction(-p,n-p)
                if 0<kink<1:knots.add(kink)
        points=set(knots);cuts=sorted(knots)
        for left,right in zip(cuts,cuts[1:]):
            lvals={d:intervals(d,left)[1] for d in offsets}
            rvals={d:intervals(d,right)[1] for d in offsets}
            for d in offsets:
                for e in offsets:
                    f=lvals[d]-lvals[e];g=rvals[d]-rvals[e]
                    if f*g<0:points.add(left+(right-left)*f/(f-g))
        def objective(t):return min(intervals(d,t)[1] for d in offsets)
        bitval=max(map(objective,points));best=min(t for t in points if objective(t)==bitval)
        fit['bit_lower_maximin']={'native_weight':str(best),'minimum_directed_bits':str(bitval),'all_offsets':{str(d):list(map(str,intervals(d,best))) for d in offsets}}
        raw=rays(base);training=[d for d in offsets if d!=455]
        v=[tuple(a-b for a,b in zip(rays(group[d]),raw)) for d in training]
        out=optimized(v);q=Fraction(out['native_weight'])
        fit['omit455_unit_fit']={'training':training,**out,'held_out_455':list(map(str,intervals(455,q)))}
        q=Fraction(fit['native_weight']);fit['native_to_parity_lambda']=str(q/(1-q)) if q<1 else 'infinite'
    return result
