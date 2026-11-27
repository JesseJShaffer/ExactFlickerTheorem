"""Prospective freeze, byte-exact rebuild, and independent audit."""
import argparse,importlib,time,resource
from b14_common import D,path,encoded,store,sig,json
TOPICS={'t1':'legendre','t2':'twin','t3':'cofactor','t4':'gold'}
def stage(t,freeze):
    start=time.monotonic_ns()
    raw=encoded(importlib.import_module('b14_'+TOPICS[t]).build())
    digest=sig(raw);f=path(t,'prospective');sha=f.with_suffix('.sha256')
    assert len(raw)<25_000_000
    if f.exists():assert f.read_bytes()==raw and sha.read_text().strip()==digest
    else:
        assert freeze
        store(f,raw);store(sha,(digest+'\n').encode())
    kind='freeze' if freeze else 'rebuild'
    store(path(t,kind),encoded(dict(sha256=digest,elapsed_ns=time.monotonic_ns()-start)))
    print(t,kind,digest,flush=True)
    return digest
def audit_topic(t,digest):
    start=time.monotonic_ns()
    raw=path(t,'prospective').read_bytes()
    assert sig(raw)==digest
    outcome=importlib.import_module('b14_'+TOPICS[t]).audit(json.loads(raw))
    assert outcome['soundness_violations']==0
    outcome.update(sha256=digest,byte_identical=True,elapsed_ns=time.monotonic_ns()-start,
                   peak_process_rss_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    assert outcome['peak_process_rss_KiB']<8_000_000
    raw=encoded(outcome);assert len(raw)<25_000_000
    store(path(t,'audit'),raw);print(t,'audit',outcome['elapsed_ns'],flush=True)
def main():
    p=argparse.ArgumentParser()
    mode=p.add_mutually_exclusive_group(required=True)
    for k in ('execute','prospective-only','audit','summarize'):mode.add_argument('--'+k,action='store_true')
    p.add_argument('--topic',nargs='+',choices=TOPICS)
    p.add_argument('--workers',type=int,choices=[6],default=6)
    args=p.parse_args()
    if args.topic and not args.prospective_only:p.error('--topic requires --prospective-only')
    if args.execute or args.prospective_only:
        for t in args.topic or TOPICS:
            if not path(t,'prospective').exists():stage(t,True)
    if args.execute or args.audit:
        for t in TOPICS:
            f=path(t,'prospective')
            assert sig(f.read_bytes())==f.with_suffix('.sha256').read_text().strip()
        digests={t:stage(t,False) for t in TOPICS}
        for t,digest in digests.items():audit_topic(t,digest)
    if args.execute or args.summarize:
        from b14_report import summarize
        summarize()
if __name__=='__main__':main()

