#!/usr/bin/env python3
"""Unresolved-only coarse rank ladder, then guarded owner refunds.
Uses frozen reconstructed acquisition history. No new cells, no raw products,
no upper PA identities for the adaptive certificate."""
from hull_newton import *

def refund(G,rec,cut,z):
    S,counts,hulls,stats=rec;c=counts.copy();X=set();P=[p for p in G.P if z<p<=cut]
    for p in P:
        for b in S-X:
            if p*p>b or not pulse(b,p):continue
            q=b//p;assert q>=p
            es=(2,) if q==p else (1,1);ra,rb=ranks(es);lb=band(p);gb=band(q);key=('+'.join(map(str,es)),ra,rb,lb,gb,-1,-1,lb,lb) if q==p else ('1+1',ra,rb,lb,gb,lb,gb,-1,-1)
            assert c[key]>0;c[key]-=1;X.add(b)
    return (S-X,+c,hulls,stats),X

def main():
    H=math.factorial(12);B=H+5760;G=Grid(B,5);z=root(B,3);recs={};targets=load('hull_targets.csv');base={int(x['E']):x for x in load('targets.csv')};rows=[];stats=Counter();ledger=[]
    for r in load('receipts.csv'):
        if int(r['k'])==3:recs[int(r['block']),int(r['rail'])]=int(r['first_E'])
    # Explicit read of acquisition chronology. Earlier rank results already frozen.
    for x in targets:
        E=int(x['E']);floors=[int(x[f'k{k}_pseudo']) for k in (5,4,3)];f=0;stage='unresolved'
        for k,v in zip((5,4,3),floors):
            stats[f'k{k}_targets']+=1
            if v:stage=f'k{k}';f=v;break
        if not f:
            U=int(base[E]['U']);A=np.flatnonzero(G.bits[720:U])+720;D=A[np.isin(A%12,RAILS)&np.isin((E-A)%12,RAILS)];T=groups(E,D,1440)
            for cut in (2*z,4*z):
                total=0
                for key,bs in T.items():
                    if key not in recs or recs[key]>E:continue
                    l=key[0]*1440;h=min((key[0]+1)*1440-1,B);r0=hull_receipt(G,l,h,key[1],3);r1,X=refund(G,r0,cut,z);v=floor_hull(r1,bs)[-1];total+=v
                    n=len(r0[0]&bs);c=sum(r0[1].values());x0=len(X&bs);rho=len(X);assert sum(r1[1].values())==c-rho;assert len(r1[0]&bs)==n-x0;assert v>=max(0,n-c+rho-x0)
                    ledger.append(dict(E=E,block=key[0],rail=key[1],cut=cut,clear=n,capacity=c,new_composites=rho,on_donor=x0,off_refund=rho-x0,floor=v));stats['refund_cells']+=1
                stats['extra_cut_targets']+=1
                if total:stage=f'head{cut}';f=total;break
        assert 0<=f<=int(x['W']);rows.append(dict(E=E,family=x['family'],frame=x['frame'],stage=stage,floor=f,actual=x['W']));stats['certified']+=bool(f)
    write('adaptive_targets.csv',rows);write('adaptive_refunds.csv',ledger)
    print(Counter(x['stage'] for x in rows),stats,flush=True);print([x for x in rows if x['stage'].startswith('head')],flush=True)
    (ROOT/'adaptive_audit.json').write_text(json.dumps(dict(stages=Counter(x['stage'] for x in rows),stats=stats),indent=2))
if __name__=='__main__':main()
