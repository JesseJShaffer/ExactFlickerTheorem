"""Exact model-inclusion bounds on the complete standard-weight collar grid."""
from exact import *
def main():
    R=ROOT/'receipts'
    mr=json.loads((R/'selberg_majorants.json').read_text())['rows']
    pr={(r['N'],r['base']):int(r['valid_optimum_upper_all_7_collars_ticks66']) for r in json.loads((R/'selberg_physical_primal.json').read_text())['rows']}
    sh={(r['N'],r['base'],r['collar']):r for r in json.loads((R/'selberg_sharp_bounds.json').read_text())['rows']}
    cross={(r['N'],r['base'],r['collar']):r for r in json.loads((R/'selberg_cross_weight.json').read_text())['rows']}
    by={}
    for row in mr:
        n,b,k=row['N'],row['base'],row['collar'];lo=row['collar_open_low'];hi=row['collar_closed_high']
        low=int(row['B_safe_over_H_lower_ticks_2^-66']);high=pr[n,b];ls='aggregate dual';us='physical feasible head law'
        direct=row['B_safe_over_H_LP_optimum_upper_ticks_2^-66']
        if direct is not None and int(direct)<high:high=int(direct);us='direct rational primal'
        if (n,b,k) in sh:
            sharp=sh[n,b,k];a,h=int(sharp['lower_tick66']),int(sharp['upper_tick66'])
            if low<a:low,ls=a,'exact basis dual'
            if h<high:high,us=h,'exact basis primal'
        tr=cross.get((n,b,k))
        if tr is not None and int(tr['upper_tick66'])<high:
            high=int(tr['upper_tick66'])
            us=f"rational primal repriced from base {tr['source_base']}, collar {tr['source_collar']}"
        assert low<=high
        by.setdefault((n,b),[]).append((k,lo,hi,low,high,ls,us))
    result=[]
    for (n,b),co in sorted(by.items()):
        for k,lo,hi,_,_,_,_ in co:
            wide=[c for c in co if c[1]<=lo and c[2]>=hi]
            nar=[c for c in co if c[1]>=lo and c[2]<=hi]
            l=max(wide,key=lambda c:(c[3],c[0]==k));h=min(nar,key=lambda c:(c[4],c[0]!=k))
            assert l[3]<=h[4]
            result.append({'N':n,'base':b,'collar':k,'B_optimum_over_H_ticks_2^-66':[str(l[3]),str(h[4])],
                           'lower_source':[l[0],l[5]],'upper_source':[h[0],h[6]],'one_tick':h[4]-l[3]==1})
    dump(R/'selberg_nested_bounds.json',{'evidence_class':'CERTIFIED_FINITE','contains_retrospective_feasible_primals':True,
        'rows':result,'width_one_tick':sum(r['one_tick'] for r in result)})
if __name__=='__main__':main()
