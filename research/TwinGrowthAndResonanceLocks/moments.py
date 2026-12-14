"""Integer ticks for the survey grid and an independent multiplicative rational grid."""
from collections import Counter
from fractions import Fraction as Q
from geometry import strike

S = 10**40


def bases(t):
    assert 0 < t < 1
    term = total = Q(1)
    for i in range(1, 51):
        term *= t/i
        total += term
    lower = int(S*total)
    upper = S*(total + term*t/(51-t))
    return lower, -(-upper.numerator // upper.denominator)


def weights(t, width):
    a,_ = bases(t)
    ticks = S
    g = [0]
    for _ in range(width):
        ticks = a*ticks//S
        g.append(ticks-S)
    w = [v-u for u,v in zip(g,g[1:])]
    assert w[0] > 0 and sorted(w) == w
    return g


def geometric(t, width):
    a, b = (1+t).as_integer_ratio()
    unit = b**width
    vals = [unit]
    for _ in range(width):
        num, rem = divmod(a*vals[-1],b)
        assert not rem
        vals.append(num)
    return [v-unit for v in vals], unit


def center(X, g, unit):
    nx = sum(X.values())
    total = sum(n*g[x] for (x,_),n in X.items())
    assert total == sum(n*g[y] for (_,y),n in X.items())
    return Q(total,nx*unit), [v*nx-total for v in g], nx*unit


def cov(H, count, z, den):
    return Q(sum(n*z[x]*z[y] for (x,y),n in H.items()),count*den*den)


def triple(p, H, g, unit):
    X,_,_,_,tri,merged,lag2,_,_ = H
    nx = sum(X.values())
    mx,z,den = center(X,g,unit)
    scale = Q(4,p-2)
    first = cov(X,nx,z,den)
    lag = cov(lag2,nx,z,den)
    third = Q(sum(n*z[a]*z[b]*z[c] for (a,b,c),n in tri.items()),nx*den**3)
    # Measured independently of the three centered moments.
    errors = {(a,b): unit*(unit+g[a+b]) - (unit+g[a])*(unit+g[b]) for a,b in X}
    grid = Q(sum(n*errors[a,b]*z[c] for (a,b,c),n in tri.items()),nx*unit*unit*den)
    direct = cov(merged,nx,z,den)
    assert direct == (1+mx)*(first+lag)+third+grid
    return (scale*direct, lag, scale*(1+mx)*first, scale*(1+mx)*lag,
            scale*third, scale*grid, any(errors.values()))


def joint(Y):
    """Count all ordered rectangular threshold crossings by differencing the two axes."""
    k = max(max(a,b) for a,b in Y)
    table = [[0]*(k+2) for _ in range(k+2)]
    for (x,y),n in Y.items():
        table[x][y] += n
    for i in range(k,0,-1):
        for j in range(k,0,-1):
            table[i][j] += table[i+1][j]+table[i][j+1]-table[i+1][j+1]
    ny = sum(Y.values())
    assert table[1][1] == ny
    return [(i,j,table[i][j],ny*table[i][j]-table[i][1]*table[1][j])
            for i in range(1,k+1) for j in range(1,k+1)]


def tails(Y, table, g, CY, A, B, mu):
    ny = sum(Y.values())
    w = [0]+[v-u for u,v in zip(g,g[1:])]
    abel = pos = t0 = 0
    for i,j,count,delta in table:
        weight = w[i]*w[j]
        abel += weight*delta
        if i+j >= B:
            pos += weight*max(0,delta)
            t0 += weight*count
    assert Q(abel,(ny*S)**2) == CY
    ry = Q(pos,(ny*S)**2)
    den = ny*S*S
    pairs = Counter()
    for (x,y),n in Y.items():
        pairs[x+y] += n*g[x]*g[y]
    t0 = Q(t0,den)
    t1 = Q(sum(v for k,v in pairs.items() if k >= B),den)
    ta = Q(sum(v for k,v in pairs.items() if k >= A),den)
    assert ry <= t0 <= t1 <= ta
    # r = upper/S. Evaluate the exact polynomial by Horner, then divide by r^B.
    # Independently compute the outward-rounded v3.44A ratio for comparison.
    lower, upper = bases(Q(1,5)/mu)
    assert S < lower <= upper
    kmax = max(max(pairs), B)
    lo,hi = [S],[S]
    v, scale = 0,1
    for k in range(kmax,-1,-1):
        v = v*upper+pairs[k]*scale
        scale *= S
        if k:
            lo.append(lo[-1]*lower//S)
            hi.append(-(-hi[-1]*upper//S))
    exact = Q(v,den*(upper**B)*(S**(kmax-B)))
    enclosure = Q(sum(m*hi[k] for k,m in pairs.items()),den*lo[B])
    assert t1 <= exact <= enclosure
    return ry,t0,t1,ta,exact,enclosure


def wake(p,A,B,mu):
    """Use the actual two-rail pulses before folding the one-period sum."""
    r = 1-1/mu
    z = [2-p*strike(p,i) for i in range(1,2*p+1)]
    assert sum(z[:p]) == 0 and z[:p] == z[p:]
    series = Q(0)
    for h in range(p,0,-1):
        series = r*(series+Q(sum(z[i]*z[i+h] for i in range(p)),p**3))
    value = series/(1-r**p)
    assert value == -4*r/(p*p*(1-r))+(r**A+r**B+2*r**p)/(p*(1-r**p))
    assert value < 0
    return value


def cell(p,H,table,mu,theta):
    X,Y,channels,excess,_,merged,_,A,B = H
    nx,ny = sum(X.values()),sum(Y.values())
    assert ny == (p-2)*nx
    t = theta/mu
    width = max(max(max(x,y) for x,y in h) for h in (Y,merged))
    g = weights(t,width)
    mx,z,den = center(X,g,S)
    my,zy,dy = center(Y,g,S)
    EX, EY = mx*mx, my*my
    CX,CY = cov(X,nx,z,den),cov(Y,ny,zy,dy)
    old = [cov(h,ny,z,den) for h in channels]
    gamma = Q((p-2)**2,p*p)
    ms = (my-mx)**2
    delta = my-Q(p,p-2)*mx
    assert delta >= 0 and EX <= gamma*EY
    assert EY-EX/gamma == 2*Q(p,p-2)*mx*delta+delta*delta
    assert ms == (Q(2,p-2)*mx+delta)**2 and sum(old)-ms == CY
    res = cov(excess,ny,z,den)
    bulk = -Q(12*p-8,p*p*(p-2))*CX
    assert bulk == (Q(p-6,p-2)-gamma)*CX
    assert old[0]-gamma*CX == bulk+res
    ch1,lag,term1,term2,kappa,corr,rounded = triple(p,H,g,S)
    *_,error,broken = triple(p,H,*geometric(t,width))
    assert error == 0 and not broken
    ry,t0,t1,ta,power,enclosure = tails(Y,table,g,CY,A,B,mu)
    D = gamma*CX+ry-old[0]-old[1]
    cushion = Q(2,13)*(1-gamma*gamma)*EY
    sink, growth, tail = old[2]+old[3] <= ms, EX <= gamma*EY, ry <= cushion
    cost = None
    F = wake(p,A,B,mu)
    if A > 2:
        cost = -EY*(F/8-Q(4,(p-2)**2)/5)
        assert cost > 0
        if D > 0:
            scale = D/(1+cost)
            assert 0 < scale and scale*cost <= D
    dem = channels[0]+channels[2]+channels[3]
    dm,dz,dd = center(dem,g,S)
    dc = cov(dem,sum(dem.values()),dz,dd)
    exact = dict(C_X=CX,C_Y=CY,E_X=EX,E_Y=EY,D=D,bulk_term=bulk,delta_sup=delta,
                 mshift_sq=ms,res_e_total=res,zoneRPos=ry,
                 **{f"oldCh{i}":v for i,v in enumerate(old)})
    return dict(exact=exact, ch1=ch1, lag=lag, term1=term1, term2=term2, kappa=kappa,
                corr=corr,rounded=rounded,t0=t0,t1=t1,ta=ta,power=power,enclosure=enclosure,ratio=Q(bases(Q(1,5)/mu)[1],S),
                cushion=cushion,gamma=gamma,shift=my-mx,mx=mx,my=my,cost=cost,F=F,dc=dc,dm=dm,
                passes=[sink,D>0,growth,tail])
