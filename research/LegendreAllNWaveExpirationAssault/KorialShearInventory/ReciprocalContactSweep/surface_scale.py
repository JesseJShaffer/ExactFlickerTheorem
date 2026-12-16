"""Rational enclosures of power-law model integrals. No claims on unsampled boards."""
from joint_scale import HERE, Q, json, ln_interval, ppm
from math import comb

def logbounds(x):
    if x==1:
        return (Q(),Q())
    assert 1<x<=3
    # Sum in fixed point with directed rounding after each nonnegative term.
    a=x.numerator-x.denominator
    b=x.numerator+x.denominator
    top,bot=a,b
    unit=10**16
    lo=0
    for j in range(26):
        lo+=2*unit*top//(bot*(2*j+1))
        top*=a*a
        bot*=b*b
    return Q(lo,unit),Q(lo+26,unit)+Q(2,53*2**53)*Q(4,3)

def surface(mu,steps=4096):
    # Integrand decreases, so endpoint rectangles are outward bounds.
    unit=10**14
    l=h=0
    for j in range(steps+1):
        a=Q(4*steps+2*j,9*steps)
        b=max(Q(2,3),min(1,2-2*a,2-a-mu))
        v,w=logbounds(b*Q(3,2))
        if j>0:
            l+=unit*v//a
        if j<steps:
            h+=unit*w//a+1
    return Q(2*l,9*steps*unit),Q(2*h,9*steps*unit)

def small_two(L):
    # Integral of v²(-log v)/((1+v)(L-1-v)), 0 < v < 1.
    # Geometric tail for 1/(L-1-v), alternating reciprocal squares for 1/(1+v).
    d=512
    alt=sum(Q((-1)**j,(3+j)**2) for j in range(d))
    u=1/(L-1)
    g=sum(u**(j+1)/(3+j)**2 for j in range(32))
    return (alt+g)/L,(alt+g+Q(1,(3+d)**2)+u**33/(1-u))/L

def quiet(delta):
    # a,b in units log_c, upper edge A=log_c y and full product L=log_c x.
    A=Q(4,9)/delta
    L=2/delta
    assert 1<=A<=2 and 2*A<L/2
    first=logbounds(L/(L-1))
    rest=logbounds(A*(L-1)/(L-A))
    z1=[L*v-1+w/L for v,w in zip(first,rest)]
    corner=small_two(L)
    z2=[]
    n=24
    for i,logA in enumerate(logbounds(A)):
        M=[logA]+[(A**j-1)/j for j in range(1,n)]
        # Mixed box and large box. The ratio of the geometric expansion
        # (a+b)/L never exceeds 4/9 on these two boxes.
        part=sum(sum(comb(j,h)*(Q(1,h+2)+M[h]/2)*M[j-h]
                     for h in range(j+1))/L**(j+1) for j in range(n))
        rem=(logA+logA**2)/2*(2*A/L)**n/(L-2*A) if i else 0
        z2.append(part+corner[i]+rem)
    return z1,z2

def box(v):
    return [ppm(v[0]),ppm(v[1])+1]

def run():
    cost=surface(0)
    assert Q(1,9)<cost[0]<cost[1]<Q(12,100)
    rate=ln_interval(9,4)
    table={}
    for cut in (Q(2,9),Q(6,25),Q(1,4),Q(4,9)):
        prime=cut/2
        active=surface(2*cut) if cut>Q(1,4) else cost
        if cut==Q(4,9):
            assert active==(0,Q(2,9*10**14))
        z1,z2=quiet(cut)
        partial=[a+b for a,b in zip(z1,z2)]
        # If grouped errors vanish at scale Q0, the dual inventory forces
        # this value of Z-X. This is a consistency calculation only.
        need=[1-rate[1]+cost[0]-prime,1-rate[0]+cost[1]-prime]
        row=dict(surface=box(cost),available_at_top_modulus=box(active),
                 doubled_gap=box([prime-2*v for v in reversed(cost)]),
                 centered_gap=box([prime-v for v in reversed(cost)]),Z2=box(z1),Z3=box(z2),
                 exterior_partial=box(partial),normalized_Z_minus_X_if_centered=box(need))
        table[str(cut)]=row
        print(cut,row)
    assert table['4/9']['doubled_gap'][1]<0
    assert table['6/25']['centered_gap'][0]>0
    assert table['1/4']['normalized_Z_minus_X_if_centered'][0]>171000
    assert table['1/4']['normalized_Z_minus_X_if_centered'][1]<182000
    data=dict(model_only=True,ppm=table,all_checks_ok=True,
              native_operator_receipts=dict(surface_rectangles=4096,quiet_model_cells=4))
    (HERE/'receipt_surface_scale.json').write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
if __name__=='__main__':
    assert __debug__
    run()
