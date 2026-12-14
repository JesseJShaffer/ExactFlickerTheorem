"""Prune impossible atoms using nested equal-count moment events, with an exact dual lift."""
from budget import *
def reduced(data):
    defs,rhs,A,ids,rails=data;q=max(d for d,m,r in defs);groups=defaultdict(list)
    for i,(d,m,r)in enumerate(defs):groups[d].append((i,m,r))
    y=[0]*len(rhs)
    for i,(d,m,r)in enumerate(defs):
        if rhs[i]==0:y[i]-=1;continue
        for e in range(d,q+1,d):
            for j,mm,rr in groups[e]:
                if i!=j and rhs[j]==rhs[i] and mm%m==0 and rr%m==r:
                    y[i]-=1;y[j]+=1
    null=np.asarray(A.T@np.array(y,dtype='int64')).ravel()
    assert max(null)<=0 and sum(t*int(v)for t,v in zip(y,rhs))==0
    keep=np.flatnonzero(null==0)
    return keep,y
def discover(n,b,kind,mods,data,red):
    defs,rhs,A,ids,rails=data
    file=HERE/'seeds'/f"{n}_{b}_{kind}_{'-'.join(map(str,mods)) or '0'}.bin"
    lo,hi,H,_=budget_cost(n,b,ids)
    if file.exists():
        wt=witness(A,rhs,lo,file,False);_,_,out,_=certify(A,rhs,lo,hi,wt,H)
        if out[1]-out[0]<=1:return out[1]-out[0]
    keep,zero=red;av=A[:,keep].tocsc()
    rr,cc=propose(av,rhs,[lo[j]for j in keep],method='ipm');cc=keep[cc].tolist()
    BB=A[rr,:][:,cc];qd=[lo[j]for j in cc]
    from lift import lift_primal,lift_dual
    xd,xi=lift_primal(BB,rhs[rr]);z=lift_dual(BB.T,qd)
    di=gcd(xd,*xi);xd//=di;xi=[x//di for x in xi]
    y=[0]*A.shape[0]
    for r,v in zip(rr,z):y[r]=v
    link=A.indices.tolist();ptr=A.indptr.tolist();violate=max(0,max(sum(y[i]for i in link[ptr[j]:ptr[j+1]])-lo[j]for j in range(len(ids))))
    y=[v+violate*w for v,w in zip(y,zero)]
    x=[(i,t)for i,t in zip(cc,xi)if t];z=[(i,t)for i,t in enumerate(y)if t]
    _,_,out,_=certify(A,rhs,lo,hi,(xd,x,z),H)
    if out[1]-out[0]<=1:pack(file,[format(xd,'x'),[[j,format(v,'x')]for j,v in x],[[r,format(v,'x')]for r,v in z]])
    return out[1]-out[0]
