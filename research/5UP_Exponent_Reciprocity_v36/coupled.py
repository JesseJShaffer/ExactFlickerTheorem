#!/usr/bin/env python3
"""At same E and immutable cell, compose source refund and new donor admission.
All ranks use original guarded source grid. No upper PA labels in producer."""
from reciprocity import *
def main():
    B=math.factorial(12)+6*720+1440;G=Grid(B,5);z=root(B,3);cuts=[z,2*z,4*z];R={};rows=[];count=Counter()
    for r in load('coarseness_receipts.csv'):
        if r['case']!='width1440_novel_growth':continue
        key=int(r['block']),int(r['rail']);states=[]
        for k in (5,4,3):
            _,s,c,K,N,_=G.cell(*key,1440,k);states.append((f'k{k}',set(map(int,s)),c))
        for h,(s,c) in G.ladder(*key,1440,cuts).items():states.append((f'head{h}',set(map(int,s)),c))
        for (_,s,c),(_,s1,c1) in zip(states,states[1:]):assert s1<=s and c-c1==len(s-s1)
        R[key]=int(r['first_E']),states
    for r in load('coarseness_targets.csv'):
        if r['case']!='width1440_novel_growth':continue
        E,L,U,novel,frame=map(int,(r['E'],r['L'],r['U'],r['newlo'],r['frame']));a=np.flatnonzero(G.bits[L:U])+L;a=a[np.isin(a%12,[x for x,y in lanes(E%12)])];O=set(map(int,E-a[a<novel]));V=set(map(int,E-a[a>=novel]));assert not O&V
        # Initial frame all donor addresses declared as new; later frames split by newly admitted band.
        floors=defaultdict(lambda:[0,0,0]);mixed=0
        for key,(first,states) in R.items():
            if first>E:continue
            for name,S,c in states:
                u=len(S&O);v=len(S&V);floors[name][0]+=max(0,u-c);floors[name][1]+=max(0,v-c);floors[name][2]+=max(0,u+v-c)
            for (_,S,c),(_,S1,c1) in zip(states,states[1:]):
                u=len(S&O);v=len(S&V);X=S-S1;rho=len(X);x=len(X&O);y=len(X&V);assert c1==c-rho
                F=max(0,u-c);F1=max(0,len(S1&(O|V))-c1)
                assert F1-F==max(0,v+rho-x-y-max(0,c-u));count['joint_refund_promotion']+=1
        names=['k5','k4','k3',f'head{z}',f'head{2*z}',f'head{4*z}'];assert all(floors[names[i]][2]<=floors[names[i+1]][2] for i in range(len(names)-1));assert floors[f'head{z}'][2]==int(r['floor']);assert floors[names[-1]][2]<=int(r['actual'])
        b=floors[f'head{z}'];f=floors[names[-1]];mixed=frame>0 and not b[2] and not f[0] and f[2]>0
        rows.append(dict(E=E,frame=frame,family=r['family'],**{f'{name}_{kind}':floors[name][i] for name in names for i,kind in enumerate(('old','novel','both'))},old_and_refund_insufficient=int(mixed)))
    write('coupled_targets.csv',rows)
    out=[]
    for name in names:
        for scope in ('ALL','later_frames'):
            rr=[r for r in rows if scope=='ALL' or r['frame']>0]
            out.append(dict(stage=name,scope=scope,targets=len(rr),old_positive=sum(r[name+'_old']>0 for r in rr),novel_positive=sum(r[name+'_novel']>0 for r in rr),combined_positive=sum(r[name+'_both']>0 for r in rr),mixed_only=sum(r[name+'_both']>0 and r[name+'_old']==r[name+'_novel']==0 for r in rr)))
    write('coupled_summary.csv',out);count['later_refund_and_novel_needed']=sum(r['old_and_refund_insufficient'] for r in rows);(ROOT/'coupled_audit.json').write_text(json.dumps(count,indent=2));print(count);print(out)
if __name__=='__main__':main()
