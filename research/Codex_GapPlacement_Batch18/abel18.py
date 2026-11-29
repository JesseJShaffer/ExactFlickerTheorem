"""Same-function Abel pincers before and after finite Euler-factor removal."""
from core18 import *
from interval18 import *
from screen18 import character

def weights(edges,steps):
    log=logints(edges);wp=1/sqrtbox(Box(edges));step=expneg(-log/(2*steps))
    out=[]
    for j in range(steps+1):
        s=Q(steps+j,2*steps)
        w=(wp[:-1]-wp[1:])/rational(s.numerator,s.denominator)
        variation=wp[:-1]/Box(edges[:-1])-wp[1:]/Box(edges[1:])
        out.append((w,variation,wp[-1],s));wp=wp*step
    return out,log

def test(row,periods=1):
    D0=row['D'];chi=character(-D0,np.arange(D0,dtype=np.int64))
    A=np.cumsum(chi,dtype=np.int32);mu=Q(2*row['h'],row['w'])
    assert A[-1]==0 and int(A.sum(dtype=np.int64))==mu*D0
    # Only exceptional unit groups can give a fractional mean.
    B=int(abs(np.cumsum(mu.denominator*A.astype(np.int64)-mu.numerator)).max())
    B=Q(B,mu.denominator);T=periods*D0
    edges=[1]
    while edges[-1]<T:edges.append(min(T,edges[-1]+max(1,edges[-1]//(1536 if periods>4 else 384))))
    edges=np.array(edges,np.int64);cnt=len(edges)-1;steps=384 if periods>4 else 96
    ops,lg=weights(edges,steps);span=Box(np.diff(edges))
    fun=kernel('b18_abel').bins;i=ctypes.c_int;p=ctypes.c_void_p
    fun.argtypes=[p,i,i,i,p,i,p];fun.restype=None
    t=Box(T);tailM=float(np.abs(A).max())*(2*lg[-1]**2+8*lg[-1]+16)/sqrtbox(t)
    plans=[('ordinary',1,0),('dehydrate_2',2,int(chi[2])),('2free_at_2',4,int(chi[2])**2),('square_twist_at_2',4,2*int(chi[2])**2)]
    data={};M=None
    for name,m,c in plans:
        o=np.zeros((cnt,3),np.int64);fun(A.ctypes.data,D0,m,c,edges.ctypes.data,cnt,o.ctypes.data)
        assert int(np.abs(o).max())<2**53
        mean=Box(o[:,0])/span;osc=Box(o[:,1])/span
        if M is None:
            M=(Box(o[:,2])*lg[1:]**2/(Box(edges[:-1])*sqrtbox(Box(edges[:-1])))).total()+tailM
        # Primitive tail bounds at a whole period and at a possibly shifted phase.
        Btail=B*(1+abs(c)*m*(1 if T%(m*D0)==0 else 2))
        points=[]
        for w,var,powT,s in ops:
            v=(w*mean).total()
            err=(var*osc).total()+rational(Btail.numerator,Btail.denominator)*powT/t
            v=v.widen(float(err.u))+rational(mu.numerator*(1-c)*s.denominator,mu.denominator*s.numerator)*powT
            den=1-c*expneg(-rational(s.numerator,s.denominator)*exactiv(iv.ln(I(m))))
            points.append((v/den).ints(10**9) if den.l>0 else None)
        remainder=math.ceil(Q(float(M.u))*10**9/(8*(2*steps)**2))
        cells=[min(a[0],b[0])-remainder if a is not None and b is not None else None for a,b in zip(points,points[1:])]
        data[name]=dict(cells=cells,floor=min(cells) if None not in cells else None,den_exceptions=cells.count(None))
    combined=[max(a['cells'][j] for a in data.values() if a['cells'][j] is not None) for j in range(steps)]
    if min(combined)<=0 and periods<16:return test(row,4*periods)
    return dict(T=T,steps=steps,B=str(B),interpolation=remainder,methods=data,combined=min(combined),positive=min(combined)>0)

