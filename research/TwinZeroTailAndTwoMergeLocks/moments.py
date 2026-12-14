"""Discrete gap algebra. No floating-point or survey inputs."""
from fractions import Fraction as Q

SCALE = int("1"+"0"*40)
TILTS = (Q(1,100),) + tuple(Q(i,20) for i in range(1,14))
SEVEN = (Q(1,100), Q(1,10), Q(1,4), Q(2,5), Q(1,2), Q(3,5), Q(13,20))
THREE = (SEVEN[0], SEVEN[1], SEVEN[-1])


def square(x):
    return x*x


def ticks(lam,width):
    """Exact order-50 grid using forward rational terms and a floor after each multiply."""
    term = total = Q(1)
    for k in range(1,51):
        term = term*lam/k
        total += term
    factor = int(total*SCALE)
    g = [0]
    for _ in range(width):
        g.append((g[-1]+SCALE)*factor//SCALE-SCALE)
    diff = [y-x for x,y in zip(g,g[1:])]
    assert diff[0]>0 and diff==sorted(diff)
    return g


def mean(hist,g):
    return Q(sum(g[x]*n for (x,y),n in hist.items()),sum(hist.values())*SCALE)


def centered(hist,g,m,count):
    d = m.denominator
    b = m.numerator*SCALE
    z = [x*d-b for x in g]
    return Q(sum(n*z[x]*z[y] for (x,y),n in hist.items()),count*square(d*SCALE))


def tables(Y):
    """Accumulate joint survivor rectangles by inclusion at the corners."""
    k = max(max(t) for t in Y)
    counts = [[0]*(k+2) for _ in range(k+2)]
    for (x,y),n in Y.items():
        counts[x][y] += n
    for a in range(k,0,-1):
        for b in range(k,0,-1):
            counts[a][b] += counts[a+1][b]+counts[a][b+1]-counts[a+1][b+1]
    assert counts[1][1]==sum(Y.values())
    assert counts[1][1:k+1]==[counts[a][1] for a in range(1,k+1)]
    return counts


def zones(table,g,bp,cy):
    n = table[1][1]
    width = len(table)-2
    w = [0]+[g[i]-g[i-1] for i in range(1,width+1)]
    joint = det = signed = plus = total = 0
    for a in range(1,width+1):
        for b in range(1,width+1):
            both = table[a][b]
            left = table[a][1]-both
            right = table[1][b]-both
            neither = n-left-right-both
            assert min(left,right,neither,both)>=0
            d = both*neither-left*right
            assert d==n*both-table[a][1]*table[1][b]
            W = w[a]*w[b]
            total += W*d
            if a+b>=bp:
                joint += W*n*both
                det += W*both*neither
                signed += W*d
                plus += W*max(d,0)
    denom = square(n*SCALE)
    assert Q(total,denom)==cy and 0<=plus<=det<=joint
    return dict(zoneR_signed=Q(signed,denom), zoneRPos=Q(plus,denom),
                zoneRNeg=Q(signed-plus,denom),T0=Q(joint,denom),T0_q00=Q(det,denom))


def parent(X,p,read,g):
    c0,e,c2,two = read
    nx = sum(X.values())
    ny = nx*(p-2)
    mx = mean(X,g)
    cx = centered(X,g,mx,nx)
    bulk = -Q(12*p-8,p*p*(p-2))*cx
    res = centered(e,g,mx,ny)
    old0 = centered(c0,g,mx,ny)
    gamma = Q(square(p-2),square(p))
    assert old0-gamma*cx==bulk+res
    term = Q(4,p-2)*(1+mx)*cx
    combined = bulk+term
    assert combined==(4*p*p*(1+mx)-12*p+8)/(p*p*(p-2))*cx
    assert combined<=Q(4*(p-1),p*p)*cx<0
    ds = Q(sum(n*(g[x+y]-g[x]-g[y]) for (x,y),n in two.items()),ny*SCALE)
    ideal = Q(sum(n*g[x]*g[y] for (x,y),n in two.items()),ny*SCALE*SCALE)
    inner = square(1+mx)*Q(sum(n*g[x]*g[y] for (x,y),n in c2.items()),ny*SCALE*SCALE)
    reference = square(Q(2,p-2)*(1+mx)*mx)
    ratio = Q(p-2,4)*Q(sum(n*g[x]*g[y] for (x,y),n in c2.items()),nx*SCALE*SCALE)/square(mx)
    assert ratio==inner/reference
    assert ds>=0
    return dict(CX=cx,EX=square(mx),oldCh0=old0,bulk_term=bulk,res_e=res,
                term_lag1=term,bulk_plus_lag1=combined,delta_sup_2merge=ds,
                ms_2merge_lb=square(Q(2,p-2)*mx+ds),oldCh2_inner=inner,
                R_Ch2_MX_cancelled=ratio,grid_minus_product=ds-ideal)


def cell(p,X,Y,cols,read,table,bp,g):
    nx,ny = sum(X.values()),sum(Y.values())
    mx,my = mean(X,g),mean(Y,g)
    vals = parent(X,p,read,g)
    gamma = Q(square(p-2),p*p)
    cy = centered(Y,g,my,ny)
    ey = square(my)
    old = [centered(h,g,mx,ny) for h in cols]
    assert vals["oldCh0"]==old[0]
    shift = square(my-mx)
    delta = my-Q(p,p-2)*mx
    assert shift==square(Q(2,p-2)*mx+delta)
    assert vals["delta_sup_2merge"]<=delta and vals["ms_2merge_lb"]<=shift
    assert ny==(p-2)*nx and sum(old)-shift==cy and square(mx)<=gamma*ey
    margin = gamma*vals["CX"]-old[0]-old[1]
    sink = vals["ms_2merge_lb"]-old[2]-old[3]
    assert gamma*vals["CX"]-cy==margin+sink+shift-vals["ms_2merge_lb"]
    cushion = Q(2,13)*(1-square(gamma))*ey
    vals.update(CY=cy,EY=ey,delta_sup=delta,mshift_sq=shift,cush_2_13=cushion,
                dilution=square(Q(2,p-2)*mx),D_no_tail=margin,sink_room=sink,
                oldCh1=old[1],oldCh2=old[2],oldCh3=old[3])
    vals.update(zones(table,g,bp,cy))
    return vals


def lag(p,X,Y,lagX,lagY,buckets,g):
    nx,ny = sum(X.values()),sum(Y.values())
    mx,my = mean(X,g),mean(Y,g)
    c2 = centered(lagY,g,my,ny)
    c2x,c3x = (centered(h,g,mx,nx) for h in lagX)
    shift = square(my-mx)
    old = [centered(h,g,mx,ny) for h in buckets]
    err = sum(old)-shift-c2
    assert not err
    pred = (p-8+4*(1+mx))/(p-2)*c2x-shift
    return dict(C2X=c2x,C3X=c3x,C2Y=c2,bkt0_unchanged=old[0],bkt1_mid_hit=old[1],
                bkt2_outer_hit=old[2],bkt3_bilat=old[3],bkt4_multi=old[4],
                minus_mshift_sq=-shift,pred_2var_C3zero=pred,
                pred_3var_with_C3=pred+(2+4*(1+mx))/(p-2)*c3x,identity_error=err)

