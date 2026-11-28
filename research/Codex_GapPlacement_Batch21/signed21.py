"""Signed physical restoration columns and rational Cayley test vectors."""
from shared import *
from fractions import Fraction as F
from itertools import product
import numpy as np
import weil
from horizons import entries
from balls16 import iv,I
from interval18 import Box
from spectral import fixed,SCALE,DS

def run():
    weil.HS=[360360];ns,p,e,logs,wt,chi=weil.atoms();out=[]
    for H,M,name in product((27720,360360),(128,192,256),weil.SHAPES):
        source=read(HERE/f'weil_{H}_{M}_{name}.json');parts={d:[] for d in DS}
        w=weil.exactiv(iv.ln(I(H))/(M+2));cc=weil.coeff(w);end=ns.searchsorted(H)
        for j in range(M):
            l=int(logs.u[:end].searchsorted(max(0,((j-3)*w).l)));u=int(logs.l[:end].searchsorted(((j+3)*w).u,'right'))
            val=entries(name,logs[l:u]/w,j,cc)*w*wt[l:u] if l<u else Box(np.array([]))
            exp=e[l:u];src=p[l:u]
            masks=[exp==1,exp%2==0,(exp>1)&(exp%2==1)]
            for d in DS:
                v=val*chi[d][l:u];total=v.total()
                dep=[v[m].total() for m in masks]
                same=sum(dep,Box(0))-total
                assert same.l<=0<=same.u
                corr=[]
                for keep in (exp==1,exp<3,exp<4,~np.isin(src,[2,3,5]),~np.isin(src,[2,3,5,7])):
                    retained=v[keep].total();rest=v[~keep].total()
                    chk=retained+rest-total;assert chk.l<=0<=chk.u
                    corr.append(fixed(rest))
                parts[d].append([list(map(fixed,dep)),corr])
        records={}
        for d in DS:
            cols=source['rows'][str(d)]['columns'];rays=[]
            for v in (F(0),F(1,2),F(1),None):
                x,y=(F(-1),F(0)) if v is None else ((1-v*v)/(1+v*v),2*v/(1+v*v))
                assert x*x+y*y==1
                co,si=F(1),F(0);lo,hi=cols[0]
                for j in range(1,M):
                    co,si=co*x-si*y,co*y+si*x
                    weight=2*F(M-j,M)*co
                    a,b=[weight*s for s in cols[j]]
                    lo+=min(a,b);hi+=max(a,b)
                rays.append([math.floor(lo),math.ceil(hi)])
            records[d]=dict(per_lag=parts[d],rays=rays)
        out.append(dict(H=H,M=M,shape=name,rows=records))
    return dict(scale=SCALE,rows=out)
if __name__=='__main__':emit('signed',run())

