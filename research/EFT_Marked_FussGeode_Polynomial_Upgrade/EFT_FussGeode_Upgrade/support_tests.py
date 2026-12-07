#!/usr/bin/env python3
"""Direct set-face moment receiver and sparse repeated-triprime generation.
No target labels or rank histogram used in direct moment assembly.
"""
import sys,json,ast
from pathlib import Path
from collections import defaultdict
import engine as g
ROOT=Path(__file__).resolve().parent
if not sys.dont_write_bytecode:raise RuntimeError('python3 -B required')

def faces(src,live):
    A=list(src.values());B=[];probes=0
    for i,S in enumerate(A):
        for j in range(i+1,len(A)):
            probes+=1;T=S&A[j]
            if T:B.append(T)
    return [[live],A,B],probes

def direct_cell(lo,hi,z,E,bank):
    live=g.live_carrier(lo,hi,z,bank,E)
    r,Q,src,_=g.proper_support(lo,hi,z,bank,live)
    t,V,sru,_=g.proper_support(lo,hi,z,bank,live,E)
    A,p=faces(src,live);B,q=faces(sru,live)
    M={};checks=0
    for i in range(3):
        for j in range(3):
            v=0
            for S in A[i]:
                for T in B[j]:v+=len(S&T);checks+=1
            M[i,j]=v
    L=[sum(len(Q&S) for S in B[i]) for i in range(3)]
    U=[sum(len(V&S) for S in A[i]) for i in range(3)]
    QQ=len(Q&V);c=[3,-3,2]
    num=sum(c[i]*c[j]*M[i,j] for i in range(3) for j in range(3))+sum(c[i]*(L[i]+U[i]) for i in range(3))+QQ
    assert num%9==0
    # Independent histogram control computed only after the polynomial receiver.
    W=sum(x not in r and x not in t for x in live)
    assert num==9*W
    return {'lo':lo,'hi':hi,'E':E,'z':z,'M':{str(k):v for k,v in M.items()},'LQ':L,'UQ':U,'QQ':QQ,'degree4_count':num//9,'intersection_checks':checks+p+q,'face_sizes':[[len(s) for s in A],[len(s) for s in B]],'live':len(live)}

def sparse_Q(E):
    """Construct only typed p²r supports (no full carrier or prime-pair query).
    Cube and diagonal excluded by the quotient guard. Q sources disjoint on U<u^4.
    """
    z=g.iroot(E-1,4);u=g.next_prime(z);assert E-1<g.ipow(u,4)
    # Any repeated triprime p²r has u<=p,r and r<=U/u².
    pmax=g.iroot((E-1)//u,2);rmax=(E-1)//(u*u)
    bank=g.prime_bank(max(z,pmax,rmax));head=[p for p in bank if p<=z]
    lower={};upper={};offers=0;both=0;A,_=g.anchor_for(z,E//2)
    for p in bank:
        if p<u:continue
        if p>pmax:break
        for r in bank:
            if r<u:continue
            if p*p*r>=E:break
            if r==p:continue
            x=p*p*r;y=E-x;offers+=1
            if y<=z or any(y%q==0 for q in head):continue
            both+=1
            if x<=y:
                assert x not in lower;lower[x]=(p,r,g.witness(x,A,p*p))
            if y<=x:
                assert y not in upper;upper[y]=(p,r,g.witness(x,A,p*p))
    inter=sorted(lower.keys()&upper.keys())
    return {'E':E,'z':z,'next_prime':u,'anchor':A,'pmax':pmax,'rmax':rmax,'source_offers':offers,'bilaterally_clear_repeated_offers':both,'Q_L':len(lower),'Q_U':len(upper),'QQ':len(inter),'p5_rounding_loss':len(inter)//9,'witnesses':[{'x':x,'y':E-x,'lower':lower[x],'upper':upper[x]} for x in inter[:12]]}

if __name__=='__main__':
    rows=[]
    for E in (720,30030,518400):
        z=g.iroot(E-1,4);bank=g.prime_bank(g.iroot(E-1,2));lo=max(3,z+1);hi=E//2+1
        # All cells at small E; one fixed-width prefix at large E.
        b=hi if E<=30030 else min(hi,lo+720*16)
        rows.append(direct_cell(lo,b,z,E,bank));print('direct set faces',E,rows[-1]['degree4_count'],rows[-1]['intersection_checks'],flush=True)
    S=[sparse_Q(E) for E in (720,30030,518400,9699690,77597520,223092870,6469693230)]
    old=json.loads(ROOT.joinpath('results','cells.json').read_text())
    for r in old['paired']:
        if r['head_degree']==4:
            s=next(x for x in S if x['E']==r['E']);h=r['paired_hist']
            assert s['Q_L']==r['Q'] and s['Q_U']==sum(v for k,v in h.items() if k.split(',')[1]=='2') and s['QQ']==r['typed_QQ']
    for s in S:print('sparse Q',s['E'],s['Q_L'],s['Q_U'],s['QQ'],s['p5_rounding_loss'],flush=True)
    ROOT.joinpath('results','support.json').write_text(json.dumps({'direct_faces':rows,'sparse_Q':S},sort_keys=True,indent=2)+'\n')
