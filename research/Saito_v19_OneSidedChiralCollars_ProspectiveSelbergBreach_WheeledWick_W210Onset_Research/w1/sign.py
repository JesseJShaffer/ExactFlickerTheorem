"""Optional positive lower certificates for a first-zero predecessor."""
from discover import *
from reuse import embed_dual,read,bounds,release
from functools import cache
from collections import defaultdict
def signfile(c):return HERE/'signs'/('_'.join(map(str,c))+'.gz')
def validate(data,y):
    A,b,c,*_=data;p,den=apply(A,y,True)
    assert np.all(p<=c.astype(object if den>=2**60 else 'i8')*den)
    v=sum((z*int(b[i])for i,z in y.items()),F())
    assert v>0
    return v
def solve(case):
    if sealed_file(case).exists() or signfile(case).exists():return
    n,w,g,l,o,k,m=case;D=geom(case);A,b,c,keys,rails,rows,_=D;t=time.monotonic()
    Y=set();options=[]
    for level in range(l+1):
        avail=[]
        for p in sorted(WIT.glob(f'{n}_{w}_{g}_{level}_{o}_*_0.gz')):
            src=tuple(map(int,p.stem.split('_')))
            if src[5]==k and src[3]==l:continue
            avail.append((abs(src[5]-k),src))
        for _,src in sorted(avail)[:2]:
            x,ys=read(release(src))
            if not ys:continue
            y=ys if src[3]==l else embed_dual(D,src,ys);Y.update(y)
            try:validate(D,y);options.append(y);break
            except AssertionError:pass
        if options:break
    if not options and Y:
        indices=np.array(sorted(Y),dtype='i');m=A[indices,:].T.tocsr()
        # Sparse row support fixes all omitted dual variables to zero. Dropping
        # an inactive dual variable never changes a feasibility claim.
        tr=linprog(-b[indices].astype(float),A_ub=m,b_ub=c,bounds=(None,None),method='highs-ipm',options={'threads':1,'time_limit':45})
        if tr.success and -tr.fun>1e-3:
            grid=1<<28;y={int(i):F(round(z*grid),grid)for i,z in zip(indices,tr.x)if abs(z)>1e-13}
            p,u=apply(A,y,True);bad=max(0,max(p-c.astype(object)*u))
            if bad:
                mm=next(int(M) for d,M,r in rows if d==1)
                for i,(d,M,r) in enumerate(rows):
                    if d==1 and M==mm:y[i]=y.get(i,F())-F(bad,u)
            if sum(z*int(b[i])for i,z in y.items())>0:validate(D,y);options.append(y)
    if options:
        y=options[0];p=signfile(case);p.parent.mkdir(exist_ok=True);p.write_bytes(gzip.compress(json.dumps([[i,str(v)] for i,v in sorted(y.items()) if v],separators=(',',':')).encode(),mtime=0))
        print('positive lower',case,str(validate(D,y)),round(time.monotonic()-t,1),flush=True)
    else:print('no sign',case,len(Y),round(time.monotonic()-t,1),flush=True)
if __name__=='__main__':
    for line in Path(sys.argv[1]).read_text().splitlines():
        try:solve(tuple(map(int,line.split())))
        except Exception as e:print('sign failed',line,repr(e),flush=True)
