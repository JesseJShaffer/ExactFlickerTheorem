import argparse, csv, io, json, zipfile
from pathlib import Path

def score(stretch, summary, suite):
    official=json.loads(summary.read_text())
    old={r['g']:(r['physical'],r['prior_max']) for r in official['strict_records']}
    with zipfile.ZipFile(suite) as z:
        addr={int(r['g']):int(r['p1_str']) for r in csv.DictReader(io.StringIO(z.read('first_incidence_norm_lab/first_incidence_map.csv').decode()))}
    full={}
    for r in csv.DictReader(stretch.read_text().splitlines()):
        full.setdefault(int(r['k_max']),{})[int(r['g'])]=int(r['floor'])
    assert len(full)==6 and len(old)==50 and len(addr)==820
    tiers=[]
    for k,fs in sorted(full.items()):
        assert all(fs[g]<=x for g,x in addr.items())
        assert all(fs[g]<=x for g,(x,b) in old.items())
        if k>1: assert all(v>=full[k//2][g] for g,v in fs.items())
        tiers.append(dict(k=k,strict_tight=sum(fs[g]==x for g,(x,b) in old.items()),
                          all_820_tight=sum(fs[g]==x for g,x in addr.items()),strict_improved=sum(fs[g]>b for g,(x,b) in old.items()),
                          strict_tied=sum(fs[g]==b for g,(x,b) in old.items()), violations=0))
    return dict(wheel=9699690,complete_source_waves=128,source_product_horizon=1251260009,tiers=tiers,
                strict_records=[dict(g=g,physical_start=x,prior_max=b,joined=[full[k][g] for k in sorted(full)]) for g,(x,b) in sorted(old.items())],
                target_1586_by_k=[full[k][1586] for k in sorted(full)])
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for name in ('table','summary','suite'):p.add_argument(name,type=Path)
    a=p.parse_args();print(json.dumps(score(a.table,a.summary,a.suite),sort_keys=True,indent=2))
