"""Least signed zero-tail horizons; verify every earlier cutoff by a nonzero column."""
from common20 import *
from interval18 import Box,box,exactiv,pt,iv,I,select
from weil import atoms,HS,DS,SHAPES,coeff,r0,UNIT
def edge_shape(name,t):
    v=t.abs();u=(1-v).pos()
    if name=='Hann':
        # Stable expansion at the outer edge. The first nonzero term has degree five.
        pi=exactiv(iv.pi);y=2*pi*u;y2=y*y
        c=[pt(F((-1)**j*(2*j-2),8*(2*j+1)*math.factorial(2*j))) for j in range(2,17)]
        f=exactiv(c[-1])
        for z in c[-2::-1]:f=exactiv(z)+f*y2
        # At u<=.51 the omitted convergent alternating tail is smaller than its first term.
        err=exactiv(pt(F(1,8*math.factorial(34))))*y**30
        ans=u*y**4*(f+Box(-err.u,err.u))
        return select(v.l>=.5,ans,r0(name,t))
    if name=='Sonine':
        return (8*u**3/15)*(5-5*u+u*u)
    return r0(name,t)
def entries(shape,z,j,cc):
    def side(y):
        ans=Box(np.zeros_like(y.l))
        for i,c in zip(range(-2,3),cc):
            t=y-i;m=t.abs().l<1
            if np.any(m):
                a=ans.l.copy();b=ans.u.copy()
                v=ans[m]+c*edge_shape(shape,t[m]);a[m]=v.l;b[m]=v.u;ans=Box(a,b)
        return ans
    return side(z) if j==0 else (side(z-j)+side(z+j))/2
def suffix(y):
    # Absolute error majorant for each ordinary sequential suffix sum.
    N=len(y.l);A=np.cumsum(np.maximum(abs(y.l),abs(y.u))[::-1])[::-1]
    err=4*N*2.**-52*A+1e-300
    return np.cumsum(y.l[::-1])[::-1]-err,np.cumsum(y.u[::-1])[::-1]+err
def run():
    ns,p,e,logs,wt,chi=atoms();frames=read(HERE/'t3_weil_columns.json')
    rows=[]
    for f in frames:
        label=f['frame'];shape=f['shape'];mf=f['M']
        w=Box(.0625) if label=='fixed' else exactiv(iv.ln(I(label))/(mf+2))
        cc=coeff(w)
        for M in ((4,8,16,32,64,128) if label=='fixed' else (mf,)):
            end=int(ns.searchsorted(label,'right')) if label!='fixed' else int(logs.l.searchsorted(((M+2)*w).u,'right'))
            if label!='fixed' and ns[end-1]==label:end-=1 # support boundary is exactly zero
            ans={d:np.ones(end,dtype=bool) for d in DS};maxes={}
            for j in reversed(range(M)):
                if len(maxes)==len(DS) and all(not a.any() for a in ans.values()):break
                l=int(logs.u[:end].searchsorted(max(0,((j-3)*w).l)))
                u=int(logs.l[:end].searchsorted(((j+3)*w).u,'right'))
                if l==u:continue
                base=entries(shape,logs[l:u]/w,j,cc)*w*wt[l:u]
                for d in DS:
                    atom=base*chi[d][l:u];left,right=suffix(atom)
                    if d not in maxes:
                        nz=np.flatnonzero((atom.l>0)|(atom.u<0))
                        if not len(nz):continue
                        last=l+int(nz[-1])
                        if np.any(chi[d][last+1:end]!=0):raise AssertionError(('unresolved outermost atom',d,label,M,last))
                        maxes[d]=last;ans[d][last+1:]=False
                    # state i is the tail starting with atom i, i.e. cutoff immediately before n_i.
                    ok=(left>0)|(right<0)
                    if ok[0]:ans[d][:l]=False
                    ans[d][l:u]&=~ok
                    candidates=np.flatnonzero(ans[d])
                    if len(candidates)<=128:
                        for i in candidates:
                            if i>=u:continue
                            exact=atom[max(0,i-l):].total()
                            if exact.l>0 or exact.u<0:ans[d][i]=False
            for d in DS:
                last=maxes.get(d,-1)
                if last<0:
                    assert end==0 or np.all(chi[d][:end]==0)
                    idx=np.array([],int)
                else:idx=np.flatnonzero(ans[d])
                horizon=int(ns[last]) if last>=0 else 1
                earliest=int(ns[idx[0]-1]) if len(idx) and idx[0] else 1 if len(idx) else horizon
                rows.append(dict(frame=label,M=M,shape=shape,d=d,permanent_H=horizon,min_H=[earliest,horizon],
                    unresolved_earlier_atomic_cuts=len(idx),atoms=end))
    return rows
if __name__=='__main__':save('t3_horizons.json',run())
