"""Independently price standard weights on both sides of the permitted shell comparison."""
from physical import *
from pathlib import Path
POST=Path(__file__).resolve().parent/'witness'

def enclose(lo,hi):
    return [ticks(lo),-ticks(-hi)]

def main(discover):
    seal()
    rows=[]
    for budget in json.loads((ROOT/'forecasts/F2.json').read_bytes())['rows']:
        n,b=budget['N'],budget['base']
        j=Joint(n,b)
        den,_,_,_,raw=standard(j.s,b)
        H=raw/den**2
        a=ROOT/'selberg_w2/witness'/f'std_{n}_{b}.dat'
        if a.exists():
            w=read_wit(a)['g']
        else:
            a=POST/f'standard_{n}_{b}.dat'
            if discover:
                j.train(j.stdv,2)
                _,w=j.solve(j.stdv)
                write_wit(a,w)
            w=read_wit(a)
        for c in w['cuts']:
            j.add_square(c)
        gl,gu=j.price(j.stdv,w)
        v=j.stdv
        lo,hi=matrix(n,b,j.es)
        pl=F(bil(v,lo),S*v[0]**2)/H
        pu=F(bil(v,hi),S*v[0]**2)/H
        sl=F(budget['lo'],T)
        su=F(budget['hi'],T)
        rows.append(dict(N=n,base=b,B_safe_over_H=[budget['lo'],budget['hi']],
                     G_joint_over_H=enclose(gl/H,gu/H),B_physical_over_H=enclose(pl,pu),
                     G_minus_safe_over_H=enclose(gl/H-su,gu/H-sl),physical_minus_safe_over_H=enclose(pl-su,pu-sl)))
        print(n,b,flush=True)
    dump(ROOT/'receipts/selberg_standard_comparison.json',dict(evidence_class='RETROSPECTIVE_CONTROL',rows=rows,units='outward ticks of 2^-66; full vector of both signed differences'))
if __name__=='__main__':main('--discover' in sys.argv)
