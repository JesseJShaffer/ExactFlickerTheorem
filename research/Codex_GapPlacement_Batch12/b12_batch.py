"""Two-pass custody and deterministic research runner."""
import argparse,sys,time,importlib,json
sys.dont_write_bytecode=True
from b12_common import D,encoded,sig,store
TOPICS={'t1':'twin','t2a':'quantile','t2b':'legendre','t3':'wave','t4':'gold'}
def path(t,suffix):return D/(t+'_'+suffix+'.json')
def stage(t,freeze):
    start=time.monotonic();m=importlib.import_module('b12_'+TOPICS[t])
    raw=encoded(m.build());sha=sig(raw);f=path(t,'prospective')
    if f.exists():
        assert f.read_bytes()==raw and f.with_suffix('.sha256').read_text().strip()==sha
    else:
        assert freeze
        store(f,raw);store(f.with_suffix('.sha256'),(sha+'\n').encode())
    record=dict(sha256=sha,seconds=round(time.monotonic()-start,6))
    kind='freeze' if freeze else 'rebuild'
    store(path(t,kind),encoded(record));print(t,kind,record,flush=True)
    return sha
def main():
    p=argparse.ArgumentParser()
    g=p.add_mutually_exclusive_group(required=True)
    for name in ('prospective-only','audit','summarize','execute'):g.add_argument('--'+name,action='store_true')
    p.add_argument('--topic',nargs='+',choices=TOPICS,help='Select prospective envelopes. Audit rebuilds every envelope first.')
    args=p.parse_args()
    if args.topic and not args.prospective_only:p.error('--topic requires --prospective-only')
    if args.prospective_only or args.execute:
        for t in args.topic or TOPICS:
            if not path(t,'prospective').exists():stage(t,True)
    if args.audit or args.execute:
        seals={t:stage(t,False) for t in TOPICS}
        for t,sha in seals.items():
            start=time.monotonic();raw=path(t,'prospective').read_bytes()
            assert sha==sig(raw)
            obj=importlib.import_module('b12_'+TOPICS[t]).audit(json.loads(raw))
            assert obj['soundness_violations']==0
            obj.update(sha256=sha,byte_identical=True,seconds=round(time.monotonic()-start,6))
            store(path(t,'audit'),encoded(obj));print(t,'audit',{k:v for k,v in obj.items() if k!='rows'},flush=True)
    if args.summarize or args.execute:
        from b12_report import summarize
        summarize()
if __name__=='__main__':main()

