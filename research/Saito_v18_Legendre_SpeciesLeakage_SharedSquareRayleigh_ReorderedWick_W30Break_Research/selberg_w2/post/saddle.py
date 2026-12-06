"""Global projective saddle certificate from a common feasible mixed allocation.
Floating generalized eigenvectors only propose an integral selector and active
bases. The two delivered bounds require rational feasibility and directed logs.
"""
from endpoint import *
from uniform import pd
from scipy.linalg import eigh
import argparse

SADDLE=WIT/'saddle'
def psd(a):
    """Full PSD, including singular faces. Exact integer symmetric elimination."""
    a=[list(r)for r in a]
    old=1
    while a:
        if a[0][0]<0:return False
        if a[0][0]==0:
            if any(a[0]):return False
            a=[r[1:] for r in a[1:]]
            continue
        p=a[0][0]
        nxt=[]
        for i in range(1,len(a)):
            row=[]
            for k in range(1,len(a)):
                val=p*a[i][k]-a[i][0]*a[0][k]
                if val%old:raise ArithmeticError('inexact Schur elimination')
                row.append(val//old)
            nxt.append(row)
        old=p;a=nxt
    return True

def vector(w):
    if w[0]==0:raise ValueError('zero affine component')
    return list(comp([int(round(2**60*float(z/w[0])))for z in w]))

def verify_case(n,b,wt):
    j=Joint(n,b);v=wt['v'];g=wt['mixed']
    assert v[0]>0 and len(v)==len(j.es)
    for c in g['cuts']:j.add_square(c)
    lo,hi=matrix(n,b,j.es)
    _,gh=j.price(v,g)
    lb=F(bil(v,lo),S*v[0]**2)/gh
    xi,den=recover(j,g) if 'upper' not in wt else (list(map(int,wt['upper'][0])),int(wt['upper'][1]))
    assert den>0 and all(0<=x<=den*cap for x,cap in zip(xi,j.cap))
    for _,r,co in j.raw:
        assert sum(num*xi[k]for k,num in co.items())<=den*r
    raw=matrix_sum(j,xi,[1]*len(j.ds))
    slack=[[den*a-c for a,c in zip(row,r)] for row,r in zip(j.M,raw)]
    assert psd(slack),'full Gram feasibility'
    G=matrix_sum(j,xi,[l for l,h in j.lens])
    assert pd(G)
    tt=ticks(lb)
    def exceeds(t):return pd([[t*g-T*den*a for g,a in zip(r,s)]for r,s in zip(G,hi)])
    ub=tt+1
    if not exceeds(ub):
        if not wt.get('extra_width'):raise ArithmeticError('not a one-grid saddle')
        while not exceeds(ub):ub=tt+2*(ub-tt)
        l=tt
        while l+1<ub:
            m=(l+ub)//2
            if exceeds(m):ub=m
            else:l=m
    return dict(N=n,base=b,basis=j.es,physical_global_interval_tick66=[tt,ub],
                positive_mixed_slices=sum(x>0 for x in xi),gram_equality=all(not any(r)for r in slack),
                affine_selector_numerators=list(map(str,v)),affine_selector_denominator=str(v[0]),
                upper_all_gram_directions=True)

def discover(n,b):
    j=Joint(n,b);raw=read_wit(WIT/f'case_{n}_{b}.dat')
    for c in raw['g']['cuts']:j.add_square(c)
    B=np.array(matrix(n,b,j.es)[0],dtype=float)/S;w=np.array(raw['v'],dtype=float)
    rates=np.array([lo/S for lo,hi in j.lens]);I=j.J
    for it in range(30):
        v=vector(w);j.train(v,2)
        (gl,gh),g=j.solve(v);wt=dict(v=v,mixed=g)
        try:
            row=verify_case(n,b,wt)
            write_wit(SADDLE/f'{n}_{b}.dat',wt);return row
        except (ArithmeticError,AssertionError):pass
        x=j.numeric(v)[0];G=I.T@(I*(rates*x)[:,None])
        vals,V=eigh(B,G)
        near=V[:,-1]/V[0,-1];current=w/w[0]
        w=(near+current)/2 if it>=4 else near
    return None
def run():
    seal()
    rows=[verify_case(*map(int,p.stem.split('_')),read_wit(p))for p in sorted(SADDLE.glob('*.dat'))]
    assert rows
    dump(ROOT/'receipts/selberg_saddle.json',dict(evidence_class='RETROSPECTIVE_CONTROL',rows=rows,scope='Global physical projective min-max with every supported Gram direction. A feasible mixed law bounds every selector and a rational selector attains the neighboring lower tick.'))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--discover',nargs=2,type=int);a=p.parse_args();seal()
    if a.discover:print(discover(*a.discover))
    else:run()
