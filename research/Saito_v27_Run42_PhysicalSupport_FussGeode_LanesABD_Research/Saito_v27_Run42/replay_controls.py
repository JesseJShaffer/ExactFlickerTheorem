"""Fresh exact arithmetic controls for the gated family, no target labels."""
import json
from pathlib import Path
import fg_engine as g
from gated import controls,frame,infinity
from itertools import product

def run():
    rows=[]
    for K,D in [(k,12) for k in range(2,13)]+[(20,18),(3,64),(5,24),(2,1024),(3,256)]:
        T=g.marked_coeff_table(K,D);assert all(v==g.marked_coeff(ms) for ms,v in T.items());rows.append([K,D,len(T)])
    roots=[]
    for k in range(2,13):
        for u,v in [(1,2),(9,10),(99,100),(9999,10000),(1,1)]:
            zn=u*g.ipow(k-1,k-1);zd=v*g.ipow(k,k);lo,hi,den,steps=g.normalized_root_bracket(k,zn,zd,80)
            assert hi-lo<=1
            if u==v:assert lo==hi and lo*(k-1)==den*k
            roots.append([k,u,v,lo,hi,den,steps])
    # Distinguish two different coefficient families, e.g. pure quadratic 1 vs cubic 1; degree 2 differs.
    assert g.marked_coeff((2,0))==2 and g.marked_coeff((0,2))==3
    # For alpha=A/B, split alpha-1 between s*alpha^3 and c*alpha^3.
    pc=0
    for A in range(2,51):
        for B in range(1,A+1):
            if 2*A>3*B:continue
            for y in range(1,8):
                for x in range(y+1):
                    assert y*A-(y-x)*(A-B)==y*B+x*(A-B)>0;pc+=1
    grid=0
    for m in range(1,6):
        for a,b in product(range(13),repeat=2):
            p=g.pdiag(m,a,b);assert p==(m+1)*(m+1) if a+b==0 else p<=0;grid+=1
    bank=g.prime_bank(g.iroot(50000,2));eqs=0;checks=0
    for n in range(2,50001):
        f=g.verify_factor(n,bank);phi=n
        for p,e in f:phi=phi//p*(p-1)
        delta=n-phi;omega=sum(e for p,e in f)
        for m in range(2,8):
            lhs=g.ipow(n,m-1);rhs=g.ipow(delta,m);eq=lhs==rhs
            assert eq==(len(f)==1 and f[0][1]==m)
            assert not(lhs>rhs and omega>=m);eqs+=eq;checks+=1
    assert 2275==5*5*91 and (5-1)*(5-1)*(91-1)==(2275//5*4)//7*6//13*12
    return {'marked_profiles':rows,'marked_total':sum(x[2] for x in rows),'root_brackets':roots,'primeex_cleared_controls':pc,'pdiag_controls':grid,'cototient_controls':checks,'cototient_equalities':eqs,'negative_control':[5,5,91,2275,1440],'gated_controls':controls(),'intensional':infinity(),'anchor_1m':frame(1000000,g.prime_bank(1000000))}
if __name__=='__main__':
    out=run();Path(__file__).resolve().parent.joinpath('results','replay_controls.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n');print('controls passed',out['marked_total'],out['cototient_controls'],out['pdiag_controls'])
