"""Depth-resolved signed continuation on each compact Pven and k-free backbone."""
from common20 import *
from weil import atoms,DS,SHAPES,coeff,eig,UNIT
from horizons import entries
from interval18 import Box,exactiv,iv,I
def run():
    n,p,e,logs,weights,chi=atoms()
    frames=read(HERE/'t3_weil_columns.json');out=[];books=[]
    for f in frames:
        label=f['frame'];M=f['M'];shape=f['shape']
        w=Box(.0625) if label=='fixed' else exactiv(iv.ln(I(label))/(M+2))
        cc=coeff(w);parts={d:[] for d in DS}
        for j in range(M):
            l=int(logs.u.searchsorted(max(0,((j-3)*w).l)));u=int(logs.l.searchsorted(((j+3)*w).u,'right'));dep=e[l:u]
            val=entries(shape,logs[l:u]/w,j,cc)*w*weights[l:u] if l<u else Box(np.array([]))
            for d in DS:
                a=val*chi[d][l:u]
                depths=[a[m].total().ints() for m in (dep==1,dep%2==0,(dep>1)&(dep%2==1))]
                corrections=[a[dep>=k].total().ints() for k in (2,3,4)]
                old=f['cols'][str(d)][j]
                assert sum(v[0] for v in depths)<=sum(v[1] for v in old[2]) and sum(v[0] for v in old[2])<=sum(v[1] for v in depths)
                parts[d].append([depths,corrections])
        books.append(dict(frame=label,M=M,shape=shape,signed=parts))
        for d in DS:
          for m in ((4,8,16,32,64,128) if label=='fixed' else (M,)):
            col=f['cols'][str(d)][:m];full=np.array([v[0] for v in col]);gram=np.asarray(f['gram'][:m])
            iy=np.abs(np.subtract.outer(np.arange(m),np.arange(m)));rec=[]
            for count in range(1,8):
                if count<5:
                    # Explicit overlaid columns owned by the peeled base primes.
                    corr=np.sum([v[2][:count] for v in col],axis=1)
                else:
                    corr=np.array([v[1][count-5] for v in parts[d][:m]])
                prefix=full+corr # full=prefix-correction in the signed explicit formula
                raw=eig(prefix,gram)
                norm=int(np.max(np.max(abs(corr),axis=1)[iy].sum(axis=1)))
                rec.append([raw,norm])
            # Rational #085 angles plus the missing antipode test |z|=1. No sign inference from samples.
            ray=[]
            for t in (F(0),F(1,2),F(1),None):
                x,y=(F(-1),F(0)) if t is None else ((1-t*t)/(1+t*t),2*t/(1+t*t))
                assert x*x+y*y==1;lo=int(full[0,0])*m;hi=int(full[0,1])*m
                z,im=F(1),F(0)
                for j in range(1,m):
                    z,im=z*x-im*y,z*y+im*x
                    a,b=2*(m-j)*z*full[j,0].item(),2*(m-j)*z*full[j,1].item()
                    lo+=min(a,b);hi+=max(a,b)
                ray.append([math.floor(lo/m),math.ceil(hi/m)])
            out.append(dict(frame=label,M=m,shape=shape,d=d,comparisons=rec,cayley=ray))
    save('t3_depth_columns.json',books)
    return dict(order=['W2','W6','W30','W210','k2','k3','k4'],rows=out)
if __name__=='__main__':save('t3_continuation.json',run())
