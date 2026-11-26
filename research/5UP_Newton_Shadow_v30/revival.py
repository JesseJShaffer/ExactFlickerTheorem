#!/usr/bin/env python3
"""Multi-lag exact ancestry, prime-gap notch class and marker support audit.
All witness positions use the existing fixed physical v29 arm clips.
A replay classification is not a claim of future existence.
"""
from shadow import *
from collections import defaultdict,Counter

def marker_audit():
    P=seed(1000006);S=set(P);rows=[]
    for U in (1000,10000,100000,1000000):
        F={p for p in P if 7<=p<=U};birth={p for p in F if p-6 not in F};exp={p+6 for p in F if p+6 not in F};assert not birth&exp and len(birth)==len(exp)
        assert len(birth)==len(F)-sum(p+6 in F for p in F)
        pos=neg=0
        if U==1000:
            for p in birth:pos+=int(1000-p in birth);neg+=int(1000-p in exp)
            for p in exp:pos+=int(1000-p in exp);neg+=int(1000-p in birth)
            C=lambda E:sum(E-p in F for p in F)
            assert pos-neg==C(1000)-2*C(994)+C(988)
        rows.append(dict(U=U,primes=len(F),runs=len(birth),markers=2*len(birth),ratio_num=2*len(birth),ratio_den=len(F),clipped_expiration_at_prime=sum(p in S for p in exp),positive_coeff_1000=pos,negative_coeff_1000=neg))
    save('marker_support.csv',rows);return rows

def main():
    g=defaultdict(dict)
    for r in csv.DictReader(gzip.open(ROOT/'rsc_grid.csv.gz','rt')):
        g[r['clip']][int(r['x'])]=(r['kind'],r['support'])
    cases=defaultdict(list)
    for r in csv.DictReader((ROOT/'v29_targets.csv').open()):cases[r['case']].append(r)
    summaries=defaultdict(Counter);rows=[];binding=[];notches=[];H=12;checks=Counter();histo=Counter()
    for name,rr in cases.items():
        F=g[name+':L'];G=g[name+':U'];A={x for x,(k,s) in F.items() if k=='P'};B={x for x,(k,s) in G.items() if k=='P'}
        # Known target history only; lower/upper orientation retained, but earlier
        # unordered pairs can flip at the midpoint when both arms share the clip.
        by={int(r['E']):{(a,int(r['E'])-a) for a in A if a<=int(r['E'])//2 and int(r['E'])-a in B} for r in rr}
        for r in rr:
            E=int(r['E']);pairs=by[E];assert len(pairs)==int(r['W']);c=Counter();earliest_hist=Counter();avail=min(H,(E-min(by))//6)
            # Mark shortest ancestor among monotone endpoint shifts with total h.
            # Do not infer absence of ancestors outside this finite history.
            for a,b in pairs:
                earliest=0;one=0;anc=None
                for h in range(1,avail+1):
                    earlier=by[E-6*h]
                    for i in range(h+1):
                        aa=a-6*i;bb=b-6*(h-i);key=(min(aa,bb),max(aa,bb))
                        if key in earlier:
                            if not earliest:earliest=h;anc=(h,i,aa,bb)
                            if i in (0,h) and not one:one=h
                    if earliest and one:break
                c['immediate']+=earliest==1;c['revival_12']+=earliest==2;c['revival_18_72']+=earliest>=3;c['unresolved']+=earliest==0;c['one_arm_12']+=one==2 and earliest!=1;c['one_arm_18_72']+=one>=3 and earliest!=1
                earliest_hist[earliest]+=1;histo[(r['family'],earliest)]+=1
                if name=='ext_25316040_120' and E in (25316048,25316054,25316060):
                    binding.append(dict(E=E,a=a,b=b,earliest_lag=earliest,one_arm_lag=one,ancestor='' if anc is None else str(anc)))
                # For first ancestor exactly 2 steps earlier, examine actual
                # intermediate monotone paths. No available immediate ancestor
                # => every legal intermediate candidate fails. Distinguish
                # composite notch from clip boundary / midpoint orientation.
                if earliest==2:
                    h,i,aa,bb=anc
                    for lstep in (0,1):
                        if lstep>i or 1-lstep>h-i:continue
                        x=aa+6*lstep;y=bb+6*(1-lstep);key=(min(x,y),max(x,y));assert key not in by[E-6]
                        x,y=key
                        kx=F.get(x,('edge',''))[0];ky=G.get(y,('edge',''))[0]
                        assert (kx,ky)!=('P','P')
                        checks['notch_paths']+=1
                        if 'edge' in (kx,ky):checks['notch_clip_edge']+=1
                        elif 'N' in (kx,ky):checks['notch_powered']+=1
                        elif 'C' in (kx,ky):checks['notch_combinatorial_only']+=1
                        else:raise AssertionError((x,y,kx,ky))
                        if name=='ext_25316040_120' and E==25316060:
                            notches.append(dict(E=E,a=a,b=b,old_a=aa,old_b=bb,notch_a=x,notch_b=y,kind_a=kx,kind_b=ky,support_a=F.get(x,('',''))[1],support_b=G.get(y,('',''))[1]))
            assert sum(c[k] for k in ('immediate','revival_12','revival_18_72','unresolved'))==len(pairs)
            z=summaries[(name,r['family'])];z.update(c);z['targets']+=1;z['W']+=len(pairs);z['full_history_targets']+=avail==H
            if avail==H:
                z['full_history_W']+=len(pairs);z['full_history_unresolved']+=c['unresolved'];z['full_history_nonimmediate']+=len(pairs)-c['immediate']
            rows.append(dict(case=name,E=E,family=r['family'],history_steps=avail,W=len(pairs),**{k:c[k] for k in ('immediate','revival_12','revival_18_72','unresolved','one_arm_12','one_arm_18_72')}))
            checks['targets']+=1;checks['pairs']+=len(pairs)
    save('revival_targets.csv',rows);save('revival_species.csv',[dict(case=n,family=f,**{k:v[k] for k in ('targets','W','immediate','revival_12','revival_18_72','unresolved','one_arm_12','one_arm_18_72','full_history_targets','full_history_W','full_history_unresolved','full_history_nonimmediate')}) for (n,f),v in sorted(summaries.items())]);save('revival_lag_histogram.csv',[dict(family=f,lag=h,pairs=v) for (f,h),v in sorted(histo.items())]);save('binding_revival.csv',binding);save('binding_notches.csv',notches)
    mk=marker_audit();(ROOT/'revival_audit.json').write_text(json.dumps(dict(checks,history_limit=H),indent=2)+'\n');print(dict(checks));print(mk)
    for k in ('W','immediate','revival_12','revival_18_72','unresolved','full_history_W','full_history_unresolved','full_history_nonimmediate'): print(k,sum(v[k] for v in summaries.values()))
    print('binding',binding);print('notches',notches)
if __name__=='__main__':main()
