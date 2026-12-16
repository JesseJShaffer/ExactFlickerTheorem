"""Compare fixed physical shells and controls using exact integer cutoffs."""
from check_inventory import (Counter, PARENT, json, record_rows, ppm, endpoint,
                             signatures, short_pairs, lag_scan, band)


from check_transfer import pool, terminal_controls


def check(r,o,tally):
    n=r["n"]
    data=record_rows(n,tally)
    b,s,z,T,cols,early,h,twin,bank,by_owner,by_slot,credit=data
    A=T['b_rows']
    a2=A*A
    D,H,edges,trans,grid=endpoint(n,data,tally)
    table=signatures(n,data,D,H,edges,tally)
    pair=short_pairs(n,data,D,tally)
    lag=lag_scan(n,data,H,tally)
    left=band([p for p in D if p<=s],table,trans,A)
    right=band([p for p in D if p>s],table,trans,A)
    sums={key:left[key]+right[key] for key in ('on','off','row','col','vector','cross')}
    assert 5*sums["on"]+3*lag["price"]==r['on']['terminal']['charge']
    assert 5*sums["off"]+3*lag["price"]==r['off']['terminal']['charge']
    assert grid['edges']==sum(len(v) for v in edges.values())
    assert left['B']+right['B']==sum(i==2 for i in h)
    tally['transpose_price']+=grid['edges']
    hOK=25*lag["price"]<=12*a2
    tests=dict(high=hOK)
    output=dict(high=ppm(lag["price"],a2))
    for key,cost in [('signed',5*sums['on']),('absolute',5*sums['off']),
                     ('row',sums['row']),('transpose',sums['col']),('vector',sums['vector']),
                     ('short_only',5*(left['on']+right['off']))]:
        output[key]=ppm(cost,3*a2)
        tests[key]=2*cost<=3*a2
        tests[key+'_split']=hOK and tests[key]
        tests[key+'_total']=100*(cost+3*lag['price'])<=294*a2
    assert not (tests['row'] and not tests['transpose'])
    shared=pool(n,data,D,H,trans,table,A,r['on'],tally)
    controls=terminal_controls(n,data,r,o,shared,tally)
    tests.update(pool4=100*shared["caps"][4]["joint"]<=294*a2,
        pooled_gain=shared["caps"][4]["joint"]<shared["caps"][4]["split"],
        above_after_refund=controls['floors'][1]>0,
        covered_after_refund=controls['floors'][2]>0,
        strict_col=sums['col']<sums['row'],deleted_prime_rejected=controls['safe_on_deleted'])
    return dict(n=n,A=A,shared=shared,controls=controls,b=b,s=s,z=z,grid=grid,short=left,middle=right,
                short_pairs=pair,lag=lag,tests=tests,ratios_ppm=output,
                twin_ppm=r["twin"]["terminal"]["ratio_ppm"],
                short_cross_ppm=ppm(left['cross'],sums['cross']) if sums['cross'] else None)


if __name__=="__main__":
    assert __debug__
    tally=Counter()
    src=json.loads((PARENT/"receipt_pairs.json").read_bytes())
    ctrl=json.loads((PARENT/"Controls/receipt_controls.json").read_bytes())
    controls={r["n"]:r for r in ctrl["rows"]}
    rows=[check(r,controls[r["n"]],tally) for r in src['rows']]
    assert len(rows)==263
    s={k:sum(r['tests'][k] for r in rows) for k in rows[0]['tests']}
    s['boundary']=[r['n'] for r in rows if r['lag']['k_eq_b']]
    assert all(r["controls"]["safe_on_deleted"] and min(r["controls"]["floors"])>0
               and r["tests"]["pool4"] for r in rows)
    assert next(r["lag"]["boundary"] for r in rows if r["n"]==96)==dict(
        q=23,k=4,x=9223,y=9407,u=401,v=409)
    s["joint_levels"]={k:sum(100*r["shared"]["caps"][k]["joint"]<=294*r["A"]**2
                         for r in rows) for k in rows[0]["shared"]["caps"]}
    print(json.dumps(dict(all_checks_ok=True,native_operator_receipts=tally,
          summary=s,rows=rows),sort_keys=True,indent=2))
