"""Repair a candidate dual downward on nonnegative incidence rows."""
from sign import *
def repair(data,y):
    A,b,c,*_=data
    unit=1<<24
    ys={i:F(round(v*unit),unit) for i,v in y.items() if v}
    prices,den=apply(A,ys,True);assert unit%den==0;prices*=unit//den
    need=prices-c.astype('i8')*unit
    js=np.flatnonzero(need>0)
    if len(js):
        touched=np.unique(A[:,js].indices);M=A[touched,:][:,js]
        res=linprog(b[touched].astype(float),A_ub=-M.T.astype(float),b_ub=-need[js].astype(float)/unit,bounds=(0,None),method='highs',options={'threads':1,'time_limit':8})
        if not res.success:return None
        for i,z in zip(touched.tolist(),res.x):
            if z>0:ys[i]=ys.get(i,F())-F(math.ceil(z*unit),unit)
    p,q=apply(A,ys,True);assert unit%q==0
    rem=p*(unit//q)-c.astype('i8')*unit
    if rem.max()>0:
        for j in np.flatnonzero(rem>0):
            rs=A.indices[A.indptr[j]:A.indptr[j+1]];i=int(min(rs,key=lambda i:b[i]))
            ys[i]=ys.get(i,F())-F(int(rem[j]),unit)
    try:v=validate(data,ys)
    except AssertionError:return None
    return ys
def run(case):
    if sealed_file(case).exists()or signfile(case).exists():return
    n,w,g,l,o,k,_=case;D=geom(case)
    for level in range(l,-1,-1):
        cs=[]
        for p in WIT.glob(f'{n}_{w}_{g}_{level}_{o}_*_0.gz'):
            c=tuple(map(int,p.stem.split('_')))
            if c!=case:cs.append((abs(c[5]-k),c))
        for _,c in sorted(cs)[:2]:
            x,y=read(release(c))
            if not y:continue
            y=y if l==level else embed_dual(D,c,y)
            z=repair(D,y)
            if z:
                p=signfile(case);p.parent.mkdir(exist_ok=True);p.write_bytes(gzip.compress(json.dumps([[i,str(v)]for i,v in sorted(z.items()) if v],separators=(',',':')).encode(),mtime=0))
                print('positive repaired',case,str(validate(D,z)),flush=True);return
    print('no repaired lower',case,flush=True)
if __name__=='__main__':
    for s in Path(sys.argv[1]).read_text().splitlines():run(tuple(map(int,s.split())))
