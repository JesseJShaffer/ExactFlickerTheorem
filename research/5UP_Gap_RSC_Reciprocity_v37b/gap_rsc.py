#!/usr/bin/env python3
"""Gap-adapted coarse RSC cells. Keep old acquisition chronology; count child
capacities from canonical reciprocal prefix intervals, not final product bits."""
from refine import *

def child_receipt(G,rec,r,k,block,width):
    S,rows=rec;z=root(G.B,k);data={};counts=Counter();hh={};check=Counter()
    for m,e,a,b,c,qr,word,es,R,S0,C in rows:
        for j in range(1440//width):
            l=block*1440+j*width;h=min(l+width-1,G.B)
            lo=max(a,root((l+m-1)//m-1,e)+1);hi=min(b,root(h//m,e));a1=lo+(qr-lo)%12;b1=hi-(hi-qr)%12
            if a1>b1:continue
            arr=G.qrail_list[qr];n=bisect.bisect_right(arr,hi)-bisect.bisect_left(arr,lo)
            if not n:continue
            # preserve RSC history, but intentionally aggregate into LPF owner
            # and ordered exponent profile. Pure power uses q band as owner.
            key=(es,word[0] if word else 0,band(a1) if not word else 0)
            k1=j,key;counts[k1]+=n
            L=m*a1**e;H=m*b1**e
            if k1 in hh:L,H=min(L,hh[k1][0]),max(H,hh[k1][1])
            hh[k1]=L,H;check['rows']+=1;check['singleton']+=a1==b1
    assert sum(counts.values())==sum(x[4] for x in rows)
    for (j,key),n in counts.items():
        l,h=hh[j,key];assert l//width==h//width
        if key[1]:assert n<=1 # width < 12p, one rail
        data.setdefault(j,[]).append((key,n,l,h))
    return S,data,check

def main():
    B=math.factorial(12)+5760;G=Grid(B,5);out=[];R={};stats=Counter();width=240;gap=120;assert gap<width<12*next(p for p in G.P if p>root(B,5));base={int(t['E']):t for t in load('targets.csv')};H=load('hull_targets.csv')
    for r in load('receipts.csv'):
        if int(r['k'])!=5:continue
        key=int(r['block']),int(r['rail']);rec=rows_for(G,key[0]*1440,(key[0]+1)*1440-1,key[1],5);s,rr,check=child_receipt(G,rec,key[1],5,key[0],width);stats.update(check);R[key]=int(r['first_E']),s,rr
    for t in H:
        E=int(t['E']);A=np.flatnonzero(G.bits[720:int(base[E]['U'])])+720;D=A[np.isin(A%12,RAILS)&np.isin((E-A)%12,RAILS)];T=groups(E,D,1440);floor=0;ambient=0
        for key,bs in T.items():
            if key not in R or R[key][0]>E:continue
            _,S,rr=R[key];bs=bs&S
            for j in range(1440//width):
                L=key[0]*1440+j*width;U={b for b in bs if L<=b<L+width};rows=rr.get(j,[]);c=sum(n for _,n,_,_ in rows);cap=sum(min(n,sum(l<=b<=h for b in U)) for _,n,l,h in rows)
                # Merge by owner, cap at 1 for actual distinct physical owner.
                d=defaultdict(list)
                for (es,p,g),n,l,h in rows:
                    if p:d[p].append((n,l,h))
                for p,v in d.items():assert sum(x[0] for x in v)<=1
                ambient+=max(0,len(U)-c);floor+=max(0,len(U)-min(c,cap));stats['child_checks']+=1
        assert 0<=ambient<=floor<=int(t['W']);out.append(dict(E=E,family=t['family'],v37=int(t['k5_pseudo']),gap_child_cell=ambient,gap_child_owner=floor,actual=int(t['W'])))
    write('gap_rsc_targets.csv',out);summary=[]
    for e in ('ALL','E00','E02','E04','E06','E08','E10'):
        rr=[t for t in out if e=='ALL' or e==t['family']];summary.append(dict(family=e,targets=len(rr),**{m+'_positive':sum(t[m]>0 for t in rr) for m in ('v37','gap_child_cell','gap_child_owner')},min_owner=min(t['gap_child_owner'] for t in rr)))
    write('gap_rsc_summary.csv',summary);(ROOT/'gap_rsc_audit.json').write_text(json.dumps(stats,indent=2));print(summary,stats,flush=True)
if __name__=='__main__':main()
