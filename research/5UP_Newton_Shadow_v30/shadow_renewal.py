#!/usr/bin/env python3
"""Exact +6 transfer of C/N composite shadows on the retained lower PA bank."""
from shadow import *

def main():
    g=defaultdict(dict)
    for r in csv.DictReader(gzip.open(ROOT/'rsc_grid.csv.gz','rt')):g[r['clip']][int(r['x'])]=(r['kind'],tuple((int(s.split('^')[0]),int(s.split('^')[1])) for s in r['support'].split(';') if s))
    pairs=defaultdict(dict)
    for r in csv.DictReader((ROOT/'v29_targets.csv').open()):pairs[r['case']][int(r['E'])]=r
    rows=[];sums=defaultdict(Counter);cnt=Counter()
    for name,rr in pairs.items():
        F=g[name+':L'];G=g[name+':U'];A={x for x,(k,s) in F.items() if k=='P' and x%12 in (1,5,7,11)}
        def bank(E):return {a:E-a for a in A if a<=E//2 and E-a in G and (E-a)%12 in (1,5,7,11)}
        for E,r in rr.items():
            if E+6 not in rr:continue
            old=bank(E);new=bank(E+6);common=old.keys()&new.keys();o=Counter(G[b][0] for b in old.values());n=Counter(G[b][0] for b in new.values());t=Counter();ent=Counter(G[new[a]][0] for a in new.keys()-old.keys());ext=Counter(G[old[a]][0] for a in old.keys()-new.keys())
            for a in common:
                k,fs=G[old[a]];l,gs=G[new[a]];t[k+l]+=1
                assert not set(p for p,e in fs)&set(p for p,e in gs) # unit mod12 rails, +6
                cnt['full_source_disjointness']+=1
            for k in 'PCN':assert n[k]-o[k]==sum(t[x+k]-t[k+x] for x in 'PCN')+ent[k]-ext[k]
            assert n['P']-o['P']==len(new)-len(old)-(n['C']-o['C'])-(n['N']-o['N'])
            row=dict(case=name,E=E,E_next=E+6,family=r['family'],old_donors=len(old),new_donors=len(new),old_W=o['P'],new_W=n['P'],delta_W=n['P']-o['P'],**{f't_{x}{y}':t[x+y] for x in 'PCN' for y in 'PCN'},**{f'enter_{k}':ent[k] for k in 'PCN'},**{f'exit_{k}':ext[k] for k in 'PCN'})
            rows.append(row);sums[(name,r['family'])].update({k:v for k,v in row.items() if k not in ('case','E','E_next','family')});cnt['transitions']+=1
    save('shadow_renewal.csv',rows);save('shadow_renewal_species.csv',[dict(case=n,family=f,**v) for (n,f),v in sorted(sums.items())]);(ROOT/'shadow_renewal_audit.json').write_text(json.dumps(dict(cnt),indent=2)+'\n');print(cnt);print({k:sum(r[k] for r in rows) for k in ('t_PP','t_PC','t_PN','t_CP','t_CC','t_CN','t_NP','t_NC','t_NN','enter_P','exit_P')})
if __name__=='__main__':main()
