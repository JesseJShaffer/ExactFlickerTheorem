"""Verify global robust extrema using common feasible BUF(1) and mixed laws."""
from saddle import *
SAFE=WIT/'safe_saddle'
U=1<<133

def direct(j,h,v):
    lower=ln(j.n*j.n)[0];den=S*v[0]**2
    return [U*(lower-lg[1])*sum(v[i]for i,e in enumerate(j.es)if t%e==0)**2//den if gcd(t,j.b)==1 else 0 for t,lg in zip(h.ids,h.logs)]

def head_prices(j,h,v,wt):
    cols=wt['cols'];rows=wt['rows'];x=list(map(F,wt['x']));y=wt['y']
    assert len(cols)==len(x) and len(rows)==len(y) and min(x)>=0
    assert len(set(cols))==len(cols) and len(set(rows))==len(rows)
    den=1
    for t in x:den=lcm(den,t.denominator)
    rhs=[0]*len(h.rhs);du=[0]*len(h.rhs);law={}
    for c,t in zip(cols,x):
        mass=int(t*den)
        for r in h.A.indices[h.A.indptr[c]:h.A.indptr[c+1]]:rhs[int(r)]+=mass
        if mass:law[h.ids[c]]=mass
    assert rhs==[den*int(z)for z in h.rhs]
    for r,t in zip(rows,y):du[r]=t
    fix=0
    for c,cost in enumerate(direct(j,h,v)):
        indices=h.A.indices[h.A.indptr[c]:h.A.indptr[c+1]]
        fix=max(fix,sum(du[int(i)]for i in indices)-cost)
    du[0]-=fix
    return F(sum(int(h.rhs[r])*p for r,p in enumerate(du)),U),law_matrix(j.n,j.b,j.es,den,law)

def check(n,b,wt):
    j=Joint(n,b);v=wt['v'];g=wt['g']
    for c in g['cuts']:j.add_square(c)
    h=Heads(n,b,j);low,B=head_prices(j,h,v,wt['head'])
    _,gh=j.price(v,g);tt=ticks(low/gh)
    xi,den=recover(j,g)
    assert den>0 and all(0<=z<=c*den for z,c in zip(xi,j.cap))
    assert all(sum(c*xi[i]for i,c in co.items())<=r*den for _,r,co in j.raw)
    raw=matrix_sum(j,xi,[1]*len(xi));slack=[[a*den-z for a,z in zip(rr,ss)]for rr,ss in zip(j.M,raw)]
    assert psd(slack)
    G=matrix_sum(j,xi,[lo for lo,hi in j.lens]);assert pd(G)
    assert pd([[(tt+1)*g-T*den*z for g,z in zip(r,s)]for r,s in zip(G,B)]),'not one tick'
    return dict(N=n,base=b,basis=j.es,safe_global_interval_tick66=[tt,tt+1],positive_head_masses=sum(F(x)>0 for x in wt['head']['x']),positive_mixed_slices=sum(x>0 for x in xi),gram_equality=all(not any(r)for r in slack),upper_all_gram_directions=True,target_label_queries_in_certificate=0)
def find(n,b,w):
    j=Joint(n,b);h=Heads(n,b,j)
    r=read_wit(WIT/f'case_{n}_{b}.dat')
    for c in r['g']['cuts']:j.add_square(c)
    I=j.J;rates=np.array([lo/S for lo,_ in j.lens])
    for _ in range(8):
        v=vector(w);j.train(v,15)
        x=j.numeric(v)[0];G=I.T@(I*(x*rates)[:,None]);B=h.b_numeric(np.array(v,dtype=float)/v[0])[1]
        ev,V=eigh(B,G);near=V[:,-1]/V[0,-1]
        if np.linalg.norm(w-near)<1e-5:
            v=vector(near);j.train(v,10);cost=direct(j,h,v)
            rows,cols=proposal(h.A,h.rhs,np.array([f/U for f in cost]),np.flatnonzero(h.mask))
            A=h.A[rows,:][:,cols];xx=linear(A,h.rhs[rows]);du=linear(A.T,[cost[c]for c in cols])
            head=dict(rows=rows,cols=cols,x=list(map(str,xx)),y=[v.numerator//v.denominator for v in du])
            _,g=j.solve(v);wt=dict(head=head,g=g,v=v);ret=check(n,b,wt)
            write_wit(SAFE/f'{n}_{b}.dat',wt);return ret
        w=near
    return None
def run():
    seal()
    rows=[check(*map(int,p.stem.split('_')),read_wit(p))for p in sorted(SAFE.glob('*.dat'))]
    assert rows
    dump(ROOT/'receipts/selberg_safe_saddle.json',dict(evidence_class='CERTIFIED_FINITE',rows=rows,scope='Post-seal robust global extrema, admissible head and mixed laws, full supported Gram. Direction proposals may use post-seal information.'))
if __name__=='__main__':run()
