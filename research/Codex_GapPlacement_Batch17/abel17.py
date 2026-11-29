"""Independent whole-real-interval check by Abel summation and a second derivative pincer."""
from core17 import *
from balls16 import *

def evaluate(ch,h):
    d=len(ch);A=ch.cumsum(dtype=np.int64)
    assert A[-1]==0 and int(A.sum())==d*h
    # Bounded primitive after subtracting the period mean. Include whole extra
    # periods for the small conductor, where the first tail estimate is coarse.
    T=d*(32 if d<1000 else 4)
    B=int(np.abs(np.cumsum(A-h)).max())
    B0=int(np.abs(A).max())
    vals=np.tile(A,T//d)
    edges=[1]
    while edges[-1]<T:edges.append(min(T,edges[-1]+max(1,edges[-1]//512)))
    sizes=np.diff(edges).astype(object);sums=[];errors=[]
    for l,u in zip(edges,edges[1:]):
        a=vals[l:u];m=int(a.sum())
        # Max of the exact primitive inside this bin, times bin width.
        errors.append(int(np.abs((u-l)*np.cumsum(a)-m*np.arange(1,u-l+1,dtype=np.int64)).max()))
        sums.append(m)
    # Fixed-point powers and outward exact accumulation. For each bin, integrate its
    # constant mean exactly, enclose weighted residual by the primitive times variation.
    scale=10**26
    log=[iv.ln(I(v)) for v in edges]
    y0=np.array([outer(iv.exp(-v/2),scale) for v in log],object)
    steps=128
    mult=np.array([outer(iv.exp(-v/(2*steps)),scale) for v in log],object)
    M=I(0)
    for l,u in zip(edges,edges[1:]):
        M+=int(np.abs(vals[l:u]).sum())*iv.ln(I(u))**2/(l*iv.sqrt(I(l)))
    M+=B0*(2*iv.ln(I(T))**2+8*iv.ln(I(T))+16)/iv.sqrt(I(T))
    interpolation=math.ceil(ends(M)[1]*scale/(8*(2*steps)**2))
    pts=[]
    for j in range(steps+1):
        s=Q(steps+j,2*steps)
        down,up=0,0
        for i,(m,b,l,u) in enumerate(zip(sums,errors,edges,edges[1:])):
            l0,l1=y0[i];u0,u1=y0[i+1];den=(u-l)*s.numerator
            v=m*(l0-u1)*s.denominator;w=m*(l1-u0)*s.denominator
            err=-(-(b*(l1*u-u0*l))//((u-l)*l*u))
            down+=min(v,w)//den-err;up+=-((-max(v,w))//den)+err
        err=-((-B*y0[-1,1])//T)
        down+=h*y0[-1,0]*s.denominator//s.numerator-err
        up+=-((-h*y0[-1,1]*s.denominator)//s.numerator)+err
        pts.append([down,up])
        y0[:,0]=y0[:,0]*mult[:,0]//scale;y0[:,1]=-((-y0[:,1]*mult[:,1])//scale)
    cells=[[str(Q(steps+j,2*steps)),str(Q(steps+j+1,2*steps)),
            (min(pts[j][0],pts[j+1][0])-interpolation)*10**9//scale,
            -((-(max(pts[j][1],pts[j+1][1])+interpolation)*10**9)//scale)] for j in range(steps)]
    return dict(cells=cells,cert=all(v[2]>0 for v in cells),period=d,truncation=T,
                primitive=B,second_derivative=outer(M),interpolation_nano=-((-interpolation*10**9)//scale))

