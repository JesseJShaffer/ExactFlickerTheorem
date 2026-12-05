"""Fit prices for simultaneous dilates of factorial identities and check them exactly.

Only 'fit' imports SciPy/NumPy. 'check' uses integer/rational arithmetic.
"""
from fractions import Fraction as F
from math import gcd
from pathlib import Path
import argparse, json
from block_frontier import load_banks,source_penalty,core,construct_prices,check_prices

HERE=Path(__file__).resolve().parent
S=10**8
C=10**7
QN=10**10

def prepare(c,J,mode,models,specs,thresholds):
    base=core.baseline();lam=c*c
    # Right endpoints are included. Index zero at a template's unused positive axis.
    cuts=sorted({F(0)}|{scale/j for scale in (F(1),lam) for j in range(1,J+2)})
    limits=[]
    index=[]
    for a,b in zip(cuts,cuts[1:]):
        mid=(a+b)/2
        src=(1//mid,lam//mid)
        # A J+1 breakpoint suffices even when a scaled template sees only j/d.
        # For each scale evaluate its true extrema on intervals whose index has
        # not been resolved by the union grid.  Midpoint is only used on exact cells.
        src=[]
        for scale in (F(1),lam):
            vlo=scale//b
            vhi=None if a==0 else (scale/a).__ceil__()-1
            src.append((vlo,vhi))
        index.append(src)
        if mode=='bt':
            cap=(2*(b-a)*QN/base[0]).__ceil__()
        else:
            cap=core.entropy_cap(a,b,base[0])
        limits.append((b,cap,0,None,(thresholds[0]*b).__floor__(),(thresholds[1]*b).__ceil__()))
    tables={}
    for w in {x[0] for x in specs}:
        bank=models[w];d=bank['denominator']
        num={int(k):v for k,v in bank['numerators'].items()}
        gd={g:sum(v for k,v in num.items() if g%k==0) for g in {gcd(w,j) for j in range(1,int(lam*(J+1))+4)}}
        tab=[0];h=0
        for j in range(1,int(lam*(J+1))+4):
            h+=gd[gcd(w,j)]
            tab.append(h)
        tables[w]=([h*S//d for h in tab],[-((-h*S)//d) for h in tab],
                   (S*F(*bank['min_height'])).__floor__(),(S*F(*bank['max_height'])).__ceil__())
    reg={}
    for w,side,divisor in specs:
        lo,hi,e1,e2=tables[w]
        l=[];u=[]
        for src in index:
            v0,v1=src[side];j=v0//divisor;k=None if v1==None else v1//divisor
            if k is None or k>=len(lo):
                l.append(min(e1,lo[j]) if j<len(lo) else e1)
                u.append(max(e2,hi[j]) if j<len(lo) else e2)
            else:
                l.append(min(lo[j:k+1]));u.append(max(hi[j:k+1]))
        b=models[w];a,d=b['drift_floor_ceil_trillionths'];sc=(F(1),lam)[side]/divisor
        # Exact factorial constraint, calibrated within a directed rational enclosure.
        cal0=sc*F(a,10**12)/base[1];cal1=sc*F(d,10**12)/base[0]
        reg[(w,side,divisor)]=(l,u,cal0,cal1)
    block=[int(1<t<=lam) for t in cuts[1:]]
    return limits,reg,block

def fit(rows,reg,block,signs):
    import numpy as np
    from scipy.optimize import linprog
    import scipy.sparse as sp
    # LP variables are ordered cumulative masses. Convert m_i=P_i-P_{i-1}.
    def diff(x):
        v=np.asarray(x,dtype=float)
        return v-np.append(v[1:],0.)
    L=len(block);diffmat=sp.eye(L,format='csr')-sp.eye(L,k=-1,format='csr')
    bounds=[(r[4]/QN,r[5]/QN) for r in rows]
    caps=[(r[1] if r[1]!=None else r[5])/QN for r in rows]
    mats=[diffmat,-diffmat]
    rhs=caps+[0.]*L
    aa=[];keys=list(reg)
    for key in keys:
        l,u,t0,t1=reg[key]
        aa.extend((diff(l)/S,-diff(u)/S));rhs.extend((float(t1),-float(t0)))
    mats.append(sp.csr_matrix(np.array(aa)))
    h=sp.vstack(mats,format='csr')
    results=[]
    for sign in signs:
        res=linprog(sign*diff(block),A_ub=h,b_ub=rhs,bounds=bounds,method='highs')
        if not res.success:raise RuntimeError(res.message)
        y=res.ineqlin.marginals[2*L:];signed=[round(C*(a-b)) for a,b in zip(y[::2],y[1::2])]
        result=[[list(x),int(z)] for x,z in zip(keys,signed) if z]
        results.append(result)
    return results

def certify(rows,reg,block,sign,weights):
    base=F(0);den=C*S;obj=[sign*v*den for v in block]
    for (w,side,d),z in weights:
        l,u,cal_l,cal_u=reg[w,side,d]
        base+=F(z,C)*(cal_l if z>=0 else cal_u)*QN
        v=u if z>=0 else l
        for i,k in enumerate(v):
            obj[i]-=z*k
    prices=construct_prices(rows,obj)
    dual=check_prices(rows,obj,prices)
    return (base+F(dual,den)).__floor__()

def process(c,jfit,jtest,mode,specs,env,out):
    models=load_banks()
    r0,g0,b0=prepare(c,jfit,mode,models,specs,env)
    weights=fit(r0,g0,b0,(1,-1))
    r1,g1,b1=prepare(c,jtest,mode,models,specs,env)
    result=[certify(r1,g1,b1,s,z) for s,z in zip((1,-1),weights)]
    lo,up=result[0],-result[1]
    data={'ratio':str(c),'cap':mode,'fit_J':jfit,'cert_J':jtest,'prefix':env,'price_scale':C,
          'log_drift_scale':10**12,'weight_tick':S,'projection_tick':QN,
          'multipliers':weights,'lower':lo,'upper':up,'net_lower':(lo-source_penalty()*up).__floor__(),
          'starting_prefix_source':'finite refinements documented in companion scan or elementary [1,6/5]'}
    print(str(c),lo,up,data['net_lower'],list(map(len,weights)),flush=True)
    Path(out).write_text(json.dumps(data,indent=2)+'\n')

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('mode',choices=['fit','check']);p.add_argument('path')
    p.add_argument('--c',type=F,default=F(253,250));p.add_argument('--fit',type=int,default=200)
    p.add_argument('--check',type=int,default=6720);p.add_argument('--dilations',default='1,2,3,4,5,6,7,10')
    p.add_argument('--banks',default='30,30030,510510,9699690,223092870')
    p.add_argument('--cap',choices=['bt','binomial'],default='binomial')
    p.add_argument('--prior',type=Path)
    args=p.parse_args()
    if args.mode=='fit':
        specs=[(w,s,d) for w in map(int,args.banks.split(',')) for s in (0,1) for d in map(int,args.dilations.split(','))]
        env=json.loads(args.prior.read_text())['prefix_history'][-1] if args.prior else [QN,6*QN//5]
        process(args.c,args.fit,args.check,args.cap,specs,env,args.path)
    else:
        r=json.loads(Path(args.path).read_text());weights=r['multipliers']
        models=load_banks();specs={tuple(x) for row in weights for x,_ in row}
        limits,reg,block=prepare(F(r['ratio']),r['cert_J'],r['cap'],models,specs,r['prefix'])
        lo=certify(limits,reg,block,1,weights[0]);up=-certify(limits,reg,block,-1,weights[1])
        assert [lo,up,(lo-source_penalty()*up).__floor__()]==[r['lower'],r['upper'],r['net_lower']]
        print('Exact Abel duals verified',lo,up,r['net_lower'])
if __name__=='__main__':main()
