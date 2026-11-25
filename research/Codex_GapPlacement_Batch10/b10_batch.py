#!/usr/bin/env python3
import sys,argparse,importlib,time
sys.dont_write_bytecode=True
from b10_common import D,encoded,store,sig,read,json
TOPICS=('t1','t2a','t2b','t3','t3bounds')
def phase(name,freeze):
    lib=importlib.import_module('b10_'+name);t=time.monotonic()
    data=encoded(lib.build());digest=sig(data);p=D/(name+'_prospective.json');h=p.with_suffix('.sha256')
    if freeze:
        if p.exists() and p.read_bytes()!=data:raise ValueError('Frozen bytes differ for '+name)
        store(p,data);store(h,(digest+'\n').encode())
    else:
        assert p.read_bytes()==data and h.read_text().strip()==digest
    return digest,round(time.monotonic()-t,3)
def main():
    p=argparse.ArgumentParser()
    g=p.add_mutually_exclusive_group(required=True)
    for arg in ['execute','prospective-only','audit','summarize']:g.add_argument('--'+arg,action='store_true')
    p.add_argument('--topic',choices=TOPICS,nargs='+')
    a=p.parse_args();names=[x for x in TOPICS if not a.topic or x in a.topic]
    if a.execute or a.prospective_only:
        for x in names:
            h,t=phase(x,True);store(D/(x+'_run.json'),encoded(dict(sha256=h,seconds=t)));print('freeze',x,t,h,flush=True)
    if a.execute or a.audit:
        verified={}
        for x in names:
            verified[x]=phase(x,False);print('rebuild',x,verified[x],flush=True)
        for x,(h,t) in verified.items():
            start=time.monotonic();p=D/(x+'_prospective.json')
            data=p.read_bytes();assert sig(data)==h
            stats=importlib.import_module('b10_'+x).audit(json.loads(data));del data
            assert stats['soundness_violations']==0
            store(D/(x+'_audit.json'),encoded(dict(**stats,prospective_sha256=h,byte_identical=True,rebuild_seconds=t,
                                                     audit_seconds=round(time.monotonic()-start,3))))
            print('audit',x,stats,flush=True)
    if (a.execute or a.audit) and not a.topic:
        from b10_verify import extra
        extra()
    if a.summarize or (a.execute and not a.topic):
        from b10_report import summarize
        summarize()
if __name__=='__main__':main()
