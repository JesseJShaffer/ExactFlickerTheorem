"""Add deeply priced Ω3 columns. Approximate pricing is a search aid only."""
from post_budget import *
from cap_check import fac
from ladder import write
def run(n,w):
    f=BASE/f'post/{n}_{w}_OMEGA3_0.json'
    if f.exists():return
    l=n*n;U=l+2*n;bl,bh=Bint(n,w);src=json.loads((BASE/'witnesses'/f'{n}_{w}_OMEGA3_0.json').read_text())
    law={int(s):Fraction(t) for s,t in src['x'].items()};low=sum(t*logprice(n,s)[1] for s,t in law.items())
    assert low<bl
    rr=list(rows(n,w));b=np.array(list(rows(n,w).values()));ids={d:i for i,d in enumerate(rr)}
    # Seed with already proved rational law and legal donors spanning two size ranges.
    seed=set(law)|{-d for d in rr if 2<=d<=n}
    for bounds in [(1,30*n,3),(l-12*n,U,3)]:
        _,_,_,ks,_=matrix(n,w,'OMEGA3',0,bounds);seed.update(map(int,ks))
    seed.discard(-1)
    exe=Path(tempfile.gettempdir())/'v17_collar_price'
    subprocess.run(['g++','-O3','-std=c++17',str(BASE/'price_search.cpp'),'-o',str(exe)],check=True)
    def matrix_seed(keys):
        idx=[];ptr=[0]
        for d in keys:
            idx.extend(ids[i] for i in fac(abs(d),n)[1]);ptr.append(len(idx))
        return sparse.csc_matrix((np.ones(len(idx),dtype=np.int8),np.array(idx,dtype='i'),np.array(ptr,dtype='i')),shape=(len(rr),len(keys)))
    for it in range(12):
        keys=sorted(seed);a=matrix_seed(keys);c=np.array([-logprice(n,k)[1]/SCALE for k in keys])
        r=linprog(c,A_eq=a,b_eq=b,bounds=(0,None),method='highs-ipm',options={'time_limit':80,'threads':1})
        if not r.success:print(n,w,'stop',r.status,flush=True);return
        print(n,w,it,'charge',-r.fun,'needed',bh/SCALE,flush=True)
        if -r.fun>bh/SCALE:
            xx=exact_active(a,b,r.x)
            if xx is not None and incidence(a,b,xx):
                hi=sum(t*logprice(n,keys[j])[0] for j,t in xx.items())
                if hi>bh:
                    save={str(keys[j]):str(t) for j,t in xx.items() if t}
                    write(f,{'N':n,'W':w,'universe':'OMEGA3','parameter':0,'lower':'0','upper':'0','evidence_class':'RETROSPECTIVE_CONTROL','low_incidence_source':f'{n}_{w}_OMEGA3_0.json','direct_high_primal':save});return
        with tempfile.NamedTemporaryFile(mode='w') as fp:
            fp.writelines(f'{d} {z}\n' for d,z in zip(rr,r.eqlin.marginals));fp.flush()
            zz=subprocess.run([str(exe),str(n),str(w),'1',str(U),'3','12000',fp.name],capture_output=True,text=True,check=True)
        add=set(map(int,zz.stdout.split()))-seed
        if not add:return
        seed.update(add)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
