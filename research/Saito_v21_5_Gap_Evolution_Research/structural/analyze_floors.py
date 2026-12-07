"""Post-opening comparisons. No target data are passed to either C++ floor producer."""
import argparse
import csv
from io import StringIO
import json
from pathlib import Path
from zipfile import ZipFile


def read_rows(bundle, suffix):
    with ZipFile(bundle) as archive:
        paths=[name for name in archive.namelist() if name.endswith(suffix)]
        assert len(paths)==1
        return archive.read(paths[0]).decode()


def run(folder, suite, previous):
    first={int(r['g']):int(r['p1_str']) for r in csv.DictReader(StringIO(read_rows(suite,'/first_incidence_map.csv')))}
    j1=json.loads(read_rows(previous,'receipt_r39a_j1_first_incidence_prime_gaps.json'))
    rec=j1['results']['sub_j1a_deterministic_lower_floor']['records_50_deterministic_floors']
    s=json.loads(read_rows(previous,'/receipts/w1_records.json'))['records_50']
    start={r['g']:r['p_first'] for r in rec}
    earlier={r['g']:max(r['L_min_det'],b['L_min_det']) for r,b in zip(rec,s)}
    assert all(r['g']==b['g'] and r['p_first']==b['p_first'] for r,b in zip(rec,s))
    truth={**first, **start}
    assert all(first[g]==a for g,a in start.items() if g!=1) and len(first)==820 and len(start)==50
    result={'evidence_class':'POST_OPENING_FINITE_COMPARISON','historical_widths':len(first),'strict_record_widths':len(start),'joined':[],'singleton':[]}
    def stats(floors):
        assert min(floors.values())>=2
        bad=[g for g,q in truth.items() if floors[g]>q]
        assert not bad,bad
        return dict(known_firsts_tight=sum(floors[g]==x for g,x in first.items()),
                    strict_records_tight=sum(floors[g]==x for g,x in start.items()),
                    strict_improve_previous=sum(floors[g]>v for g,v in earlier.items()),
                    strict_equal_previous=sum(floors[g]==v for g,v in earlier.items()),
                    strict_below_previous=sum(floors[g]<v for g,v in earlier.items()),
                    known_first_violations=len(bad))
    singles={}
    for x in csv.DictReader((folder/'ray_floor.csv').read_text().splitlines()):
        singles.setdefault(int(x['W']),{})[int(x['g'])]=int(x['endpoint_guarded_floor'])
    for w, floors in sorted(singles.items()):
        result['singleton'].append(dict(W=w,**stats(floors)))
    case={}
    for head in (13,17,19):
        by_k={}
        for x in csv.DictReader((folder/f'join{head}.csv').read_text().splitlines()):
            w,horizon,waves=int(x['W']),int(x['source_product_horizon']),int(x['complete_source_waves'])
            by_k.setdefault(int(x['k_max']),{})[int(x['g'])]=int(x['floor'])
        assert by_k[1]==singles[w]
        for g in by_k[1]:
            col=[by_k[k][g] for k in sorted(by_k)]
            assert col==sorted(col)
        for k, floors in sorted(by_k.items()):
            result['joined'].append(dict(W=w,k=k,source_product_horizon=horizon,complete_source_waves=waves,**stats(floors)))
            for g in (154,210,282,540,1586):
                rr=case.setdefault(g,{})
                rr.setdefault(str(w),{})[str(k)]=floors[g]
    result['landmarks']=case
    result['strict_records']=[dict(g=g,physical=x,prior_max=earlier[g],singleton_19_primorial=singles[9699690][g],joined_19_primorial_32=by_k[32][g]) for g,x in sorted(start.items())]
    return result


if __name__=='__main__':
    p=argparse.ArgumentParser()
    for name in ('folder','suite','prior_receipts'): p.add_argument(name,type=Path)
    args=p.parse_args()
    print(json.dumps(run(args.folder,args.suite,args.prior_receipts),sort_keys=True,indent=2))
