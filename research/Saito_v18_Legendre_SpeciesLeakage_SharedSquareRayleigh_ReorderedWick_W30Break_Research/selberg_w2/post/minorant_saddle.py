"""Sharpen the global ratio for the certified common numerator minorant."""
from saddle import *
from uniform import groupwise,P

def case(n,b):
    j=Joint(n,b);head=Heads(n,b,j)
    u=read_wit(ROOT/'selberg_w2/witness'/f'uniform_{n}_{b}.dat')
    M,_,_=groupwise(j,head,u['y'])
    if n==128:
        v=[1,-1];j.add_square(v);j.add_square([0,1])
        w=read_wit(END/f'{n}_{b}.dat');g=w['primary'];upper=w['tie']
    else:
        w=read_wit(WIT/f'uniform_saddle_{n}_{b}.dat');v=w['v'];g=upper=w['g']
    for c in g['cuts']:j.add_square(c)
    _,gh=j.price(v,g);xi,den=recover(j,upper)
    assert den>0 and all(0<=x<=den*c for x,c in zip(xi,j.cap))
    assert all(sum(c*xi[i]for i,c in co.items())<=r*den for _,r,co in j.raw)
    raw=matrix_sum(j,xi,[1]*len(xi));assert psd([[den*a-c for a,c in zip(r,s)]for r,s in zip(j.M,raw)])
    G=matrix_sum(j,xi,[l for l,h in j.lens]);assert pd(G)
    lb=ticks(F(bil(v,M),P*v[0]**2)/gh)
    assert pd([[(lb+1)*q*P-T*den*S*m for q,m in zip(r,s)]for r,s in zip(G,M)])
    return dict(N=n,base=b,global_uniform_ratio_interval_tick66=[lb,lb+1],affine_selector_numerators=list(map(str,v)),affine_selector_denominator=str(v[0]))
def run():
    seal()
    dump(ROOT/'receipts/selberg_minorant_saddle.json',dict(evidence_class='CERTIFIED_FINITE',rows=[case(128,6),case(256,6)],source='Certified pattern-wise numerator matrices, full-Gram admissible mixed witnesses.'))
if __name__=='__main__':run()
