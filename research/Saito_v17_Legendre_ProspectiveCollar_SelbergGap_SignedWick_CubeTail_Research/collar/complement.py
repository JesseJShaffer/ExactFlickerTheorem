"""Prospective Ω≥3 zero law on the 2-pillar by adjoining a raw 3-divisible rail."""
from receiver import *
from ladder import write
def build():
    n=32768;w=2;l=n*n
    lim=(l-2*n,l+2*n,3)
    a,b,rr,keys,base=matrix(n,w,'OMEGA3',0,lim)
    # Every W6 law column has factors coprime to 3, so moments on divisors
    # divisible by 3 vanish and the others are the raw W6 frequencies.
    b6=rows(n,6);res=np.array([int(v)-b6.get(int(d),0) for v,d in zip(b,rr)])
    keep=np.flatnonzero(keys%3==0);c=np.zeros(keep.size)
    aa=a[:,keep].tocsc()
    r=linprog(c,A_eq=aa,b_eq=res,bounds=(0,None),method='highs-ipm',options={'time_limit':70,'threads':1})
    print('complement',r.status,flush=True)
    if not r.success:return
    x=exact_active(aa,res,r.x)
    if x is None:return
    from post_budget import incidence
    if not incidence(aa,res,x):return
    out={str(int(keys[keep[j]])):str(v) for j,v in x.items() if v}
    src=json.loads((BASE/'witnesses/32768_6_OMEGA3_0.json').read_text())
    assert len(set(src['x'])&set(out))==0
    full={**out,**src['x']}
    rec={'N':n,'W':w,'universe':'OMEGA3','parameter':0,'status':'EXACT','minimum':'0','target_label_queries':0}
    write(BASE/'witnesses/32768_2_OMEGA3_0.json',{'receipt':rec,'x':full,'y':{},'direct_zero':True})
if __name__=='__main__':build()
