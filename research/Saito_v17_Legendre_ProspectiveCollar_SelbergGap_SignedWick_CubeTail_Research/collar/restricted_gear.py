"""Proposal-only column generation, seeded with independently certified laws."""
import gear_optimum as go
from gear_optimum import *
from affine_gear import projected
def prep(n,w,kind,p,family):
    original=go.proposal
    root=BASE/'gear_optimum_witnesses'
    refs=[root/f'{n}_{w}_BUF_4_Heron3.json']
    for name in [f'{n}_{w}_BUF_4_{family}.json',f'{n}_{w}_BUF_16_{family}.json']:
        if (root/name).exists():refs.append(root/name)
    seed=set()
    for ref in refs:
        z=json.loads(ref.read_text())
        seed.update(map(int,z['law_lo']));seed.update(map(int,z['law_hi']))
    def prop(a,b,keys,g,hs,pr,B):
        sel={j for j,k in enumerate(keys) if int(k) in seed or k<0}
        for iteration in range(12):
            which=sorted(sel);aa=a[:,which]
            x,y,eta,z,c=original(aa,b,keys[which],[g[j] for j in which],hs,[pr[j] for j in which],B)
            excess=np.asarray(a.T@y)
            new=np.flatnonzero((keys>0)&(excess>1e-13))
            print('restricted',n,w,p,family,iteration,len(which),len(new),c,flush=True)
            if not len(new):
                xx=np.zeros(len(keys));xx[which]=x;return xx,y,eta,z,c
            ranked=new[np.argsort(excess[new])[-1500:]]
            prior=len(sel);sel.update(map(int,ranked))
            if len(sel)==prior:
                xx=np.zeros(len(keys));xx[which]=x;return xx,y,eta,z,c
        xx=np.zeros(len(keys));xx[which]=x;return xx,y,eta,z,c
    return prop
if __name__=='__main__':
    n,w,p,f=sys.argv[1:];n=int(n);w=int(w);p=int(p)
    go.proposal=prep(n,w,'BUF',p,f);go.get_primal=projected
    go.solve(n,w,'BUF',p,f)
