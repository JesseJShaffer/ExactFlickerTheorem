from common import *
import hashlib
from concurrent.futures import ThreadPoolExecutor
def prefix(row):
    n,w,k=(row[x] for x in ('N','W','K'))
    out=subprocess.check_output([binary('independent'),'prefix',str(n),str(w),str(k)],text=True)
    h=hashlib.sha256();cnt=0
    for l in out.splitlines():
        p,*v=map(int,l.split())
        for j,y in enumerate(v):h.update(f'{p},{j},{y}\n'.encode());cnt+=1
    assert h.hexdigest()==row['prefix_sha256'] and row['prefix_scores_checked']==cnt,(n,w,k)
    return [n,w,k,cnt,h.hexdigest()]
def complete():
    f=json.loads((ROOT/'forecasts/F5.json').read_bytes())
    cases={(r['N'],r['W'],r['K']):r for r in [*f['ablations'],*[s for pair in f['rows'] for s in pair.values()]]}
    allscores=[prefix(r)for _,r in sorted(cases.items())]
    chains=json.loads((ROOT/'forecasts/F6.json').read_bytes())['rows']
    def checkchain(r):
        rows=r['all_integer_M'];n,w=r['N'],r['W']
        out=subprocess.check_output([binary('independent'),'chain',str(n),str(w),'1',str(rows[-1][0])],text=True)
        assert [list(map(int,line.split()))for line in out.splitlines()]==rows
        return dict(N=n,W=w,matched_chain_scores=3*len(rows))
    with ThreadPoolExecutor(2) as pool: chainchecks=list(pool.map(checkchain,chains))
    dump(ROOT/'receipts/wick_prefix_parity.json',dict(evidence_class='CERTIFIED_FINITE',target_label_queries=0,
        rows=allscores,num_prefix_scores=sum(r[3]for r in allscores),chain_rows=chainchecks,
        comparisons='separate seed recurrence, distinct reverse prime traversal and directly summed internal square offsets; all three shapes'))
if __name__=='__main__':complete()
