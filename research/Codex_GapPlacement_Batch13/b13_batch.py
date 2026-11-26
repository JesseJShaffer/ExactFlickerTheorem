"""Freeze all prospective receipts, replay their bytes, then open audit-only code."""
import argparse,sys,importlib,time
sys.dont_write_bytecode=True
from b13_common import D,store,sig,encoded,json
TOPICS={'t1':'legendre','t2':'twin','t3':'residue','t4':'gold'}
def path(t,kind):return D/(t+'_'+kind+'.json')
def stage(t,freeze):
    start=time.monotonic();mod=importlib.import_module('b13_'+('depth' if t=='t1depth' else TOPICS[t]))
    data=encoded(mod.build());sha=sig(data);f=path(t,'prospective');seal=f.with_suffix('.sha256')
    if f.exists():assert data==f.read_bytes() and seal.read_text().strip()==sha
    else:
        assert freeze
        store(f,data);store(seal,(sha+'\n').encode())
    kind='freeze' if freeze else 'rebuild'
    store(path(t,kind),encoded(dict(sha256=sha,seconds=time.monotonic()-start)))
    print(t,kind,sha,flush=True)
    return sha
def audit_topic(t,digest):
    start=time.monotonic()
    raw=path(t,'prospective').read_bytes()
    assert sig(raw)==digest==json.loads(path(t,'rebuild').read_bytes())['sha256']
    result=importlib.import_module('b13_'+TOPICS[t]).audit(json.loads(raw))
    assert result['soundness_violations']==0
    result.update(sha256=digest,byte_identical=True,seconds=time.monotonic()-start)
    store(path(t,'audit'),encoded(result))
    print(t,'audit',result['seconds'],flush=True)

def main():
    p=argparse.ArgumentParser()
    mode=p.add_mutually_exclusive_group(required=True)
    for option in ('prospective-only','audit','execute','summarize'):mode.add_argument('--'+option,action='store_true')
    p.add_argument('--topic',nargs='+',choices=TOPICS)
    args=p.parse_args()
    if args.topic and not args.prospective_only:p.error('--topic selects prospective runs only')
    if args.prospective_only or args.execute:
        for t in args.topic or TOPICS:
            if not path(t,'prospective').exists():stage(t,True)
            if t=='t1' and not path('t1depth','prospective').exists():stage('t1depth',True)
    if args.audit or args.execute:
        for t in (*TOPICS,'t1depth'):
            f=path(t,'prospective')
            assert sig(f.read_bytes())==f.with_suffix('.sha256').read_text().strip()
        seals={t:stage(t,False) for t in TOPICS}
        stage('t1depth',False)
        for t,digest in seals.items():audit_topic(t,digest)
    if args.summarize or args.execute:
        from b13_report import summarize
        summarize()
if __name__=='__main__':main()
