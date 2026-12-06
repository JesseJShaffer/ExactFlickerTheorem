from chain_forecast import run
from common import *
from concurrent.futures import ThreadPoolExecutor
def main():
    def receiver(w):
        row=run(65536,w)
        starts=[x['M'] for x in row['first'].values()]
        ms=row['all_integer_M'];boundaries=[]
        for m in sorted(set(j for v in starts for j in (v-1,v))):
            out=subprocess.check_output([binary('independent'),'chain','65536',str(w),str(m),str(m)],text=True)
            exact=list(map(int,out.split()))
            assert exact==ms[m-1];boundaries.append(exact)
        row['independent_boundary_scores']=boundaries
        return row
    with ThreadPoolExecutor(2) as pool: rows=list(pool.map(receiver,(1,6)))
    dump(ROOT/'receipts/wick_chain_65536.json',dict(evidence_class='CERTIFIED_FINITE',target_label_queries=0,
        scope='MULTI_SHELL_CHAIN(M)',rows=rows))
if __name__=='__main__':main()
