"""Compress equivalent mixed-head rail allocations by exact transportation."""
import numpy as np
from scipy import sparse
from fractions import Fraction as F
def compress(data):
    A,b,c,keys,rails,rows,_=data
    ncols=A.shape[1];num=int(np.searchsorted(keys>=0,True))
    # First head's consecutive rail copies reveal the number of top rails.
    nr=int(np.count_nonzero(keys[:num]==keys[0]))
    H=num//nr
    if nr<=1:return None
    phase=(rows[:,1]>0)
    representative={};buckets=[];groups=[]
    for h in range(H):
        j=h*nr;cs=A.indices[A.indptr[j]:A.indptr[j+1]]
        tag=cs[phase[cs]].tobytes()
        if tag not in representative:
            representative[tag]=len(buckets);buckets.append([])
        g=representative[tag];buckets[g].append(h);groups.append(g)
    G=len(buckets)
    head=A[:,:num:nr].multiply((~phase)[:,None]).tocsc();head.eliminate_zeros()
    smooth=A[:,num:]
    ids=(np.array([bs[0] for bs in buckets])[:,None]*nr+np.arange(nr)).ravel()
    gate=A[:,ids].multiply(phase[:,None]).tocsc();gate.eliminate_zeros()
    C=sparse.csc_matrix((np.ones(H,'b'),(np.asarray(groups),np.arange(H))),shape=(G,H))
    Z=sparse.csc_matrix((-np.ones(G*nr,'b'),(np.repeat(np.arange(G),nr),np.arange(G*nr))),shape=(G,G*nr))
    K=sparse.bmat([[head,gate,smooth],[C,Z,None]],format='csc')
    d=np.concatenate((c[:num:nr],np.zeros(G*nr,dtype=c.dtype),c[num:]))
    rhs=np.concatenate((b,np.zeros(G,dtype=b.dtype)))
    return K,rhs,d,(H,nr,G,num,buckets)
def lift(x,meta):
    H,nr,G,num,buckets=meta
    real={j-H-G*nr+num:v for j,v in x.items() if j>=H+G*nr}
    for t,hs in enumerate(buckets):
        rr=[[h,x[h]] for h in hs if x.get(h,0)!=0]
        cc=[[r,x[j]] for r in range(nr) if x.get(j:=H+t*nr+r,0)!=0]
        i=j=0
        while i<len(rr) and j<len(cc):
            h,a=rr[i];r,b=cc[j];v=min(a,b);real[h*nr+r]=v
            rr[i][1]-=v;cc[j][1]-=v
            if rr[i][1]==0:i+=1
            if cc[j][1]==0:j+=1
        assert i==len(rr) and j==len(cc)
    return real

def approximate_lift(v,meta):
    H,nr,G,num,buckets=meta
    out=np.zeros(num+len(v)-H-G*nr)
    out[num:]=v[H+G*nr:]
    for g,hs in enumerate(buckets):
        heads=[[h,v[h]] for h in hs if v[h]>1e-10]
        gates=[[r,v[H+g*nr+r]] for r in range(nr) if v[H+g*nr+r]>1e-10]
        i=j=0
        while i<len(heads) and j<len(gates):
            h,a=heads[i];r,b=gates[j];q=min(a,b);out[h*nr+r]=q
            heads[i][1]-=q;gates[j][1]-=q
            if heads[i][1]<1e-8:i+=1
            if gates[j][1]<1e-8:j+=1
        assert sum(a for _,a in heads[i:])+sum(a for _,a in gates[j:])<1e-6
    return out

def solve(case):
    from discover import geom,linprog,reconstruct,packcert,sealed_file
    from time import monotonic
    if sealed_file(case).exists():return
    t=monotonic();data=geom(case);A,b,c,meta=compress(data)
    res=linprog(c,A_eq=A,b_eq=b,bounds=(0,None),method='highs-ipm',options={'threads':1})
    assert res.success,(case,res.message)
    x,y=reconstruct(case,data,approximate_lift(res.x,meta),res.eqlin.marginals[:data[0].shape[0]])
    packcert(case,x,y)
    print('transport',case,res.fun,round(monotonic()-t,1),flush=True)
if __name__=='__main__':
    import sys
    from pathlib import Path
    from concurrent.futures import ProcessPoolExecutor,as_completed
    cases=[tuple(map(int,line.split()))for line in Path(sys.argv[1]).read_text().splitlines()]
    with ProcessPoolExecutor(int(sys.argv[2])) as ex:
        tasks={ex.submit(solve,c):c for c in cases}
        for f in as_completed(tasks):
            try:f.result()
            except Exception as e:print('transport error',tasks[f],repr(e),flush=True)
