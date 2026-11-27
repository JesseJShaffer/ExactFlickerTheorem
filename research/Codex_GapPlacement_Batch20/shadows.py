"""Project physical all-strike, least-owner and greatest-factor ledgers on every folded aperture."""
from common20 import *
from gold19 import unpack
from collections import Counter
def arm(z):
    p,e,s=unpack(z);n=z['first']+2*np.arange(len(e),dtype=np.int64)
    hit=(e>0)&(p<=n[:,None]//p);m=hit.sum(axis=1).astype(np.int64)
    first=p[:,0];last=p[np.arange(len(p)),(e>0).sum(axis=1)-1]
    assert np.all((m==0)==(s==1))
    assert np.all((first==last)==((e>0).sum(axis=1)==1))
    assert np.all((first[s!=1]<=n[s!=1]//first[s!=1]))
    return m,first,last,s
def run():
    r4=read(HERE/'t4.json');s18=read(B18/'t4_fibres.json')['segments'];s19=read(B19/'t4.json')['segments18']
    s20=read(HERE/'t4_factor_extension.json');out=[];cache={}
    for r in r4['rows']:
        n=r['n'];A=r['A'];E=r['E']+r['d'];d=r['d']
        seg=s18 if n<18 else s19 if n==18 else s20
        def view(name):
            key=(n,name)
            if key not in cache:cache[key]=arm(seg[name])
            return seg[name]['first'],cache[key]
        start=10081+(n-1)*(n-2);a=np.arange(start,start+r['width'],2,dtype=np.int64)
        l,lower=view('lower');u,upper=view(f'{n}-{d}')
        i=(a-l)//2;j=(E-a-u)//2
        left,lf,lg,ls=[col[i] for col in lower];right,uf,ug,us=[col[j] for col in upper]
        t,rem=np.divmod(a,A);te,re=divmod(E,A);borrow=rem>re
        assert np.all((te-t-borrow)*A+(re+A*borrow-rem)==E-a)
        l0=left==0;u0=right==0;w=int((l0&u0).sum());lp=int(l0.sum());up=int(u0.sum());N=len(a)
        assert r['omc'][1]==[N,lp,up,lp-w,N-lp-up+w,w]
        lane=a%4//2;tag=(left*32+right)*2+lane
        keys,counts=np.unique(tag,return_counts=True)
        poly=[[int(key//64),int(key//2%32),int(key%2),int(v)] for key,v in zip(keys,counts)]
        assert sum(k for l,u,s,k in poly if l==u==0)==w
        # Separate ownership at the two extremes; the greatest factor can be above sqrt.
        def owned(first,last,s):
            comp=s!=1;hist=[]
            for v in (first[comp],last[comp]):
                q,count=np.unique(v,return_counts=True);assert int(count.sum())==int(comp.sum())
                hist.append(hashlib.sha256(np.column_stack([q,count]).astype('<i8').tobytes()).hexdigest())
            return [int(comp.sum()),int(((first==last)&comp).sum()),hist]
        whole=np.column_stack([t,rem,te-t-borrow,re+A*borrow-rem,lf,lg,uf,ug,left,right,lane])
        out.append(dict(n=n,E=E,d=d,A=A,poly=poly,borrows=int(borrow.sum()),owners=[owned(lf,lg,ls),owned(uf,ug,us)],
            physical_grid_digest=hashlib.sha256(whole.astype('<i8').tobytes()).hexdigest()))
    return out
if __name__=='__main__':save('t4_shadows.json',run())
