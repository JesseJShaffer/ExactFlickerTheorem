"""Verify the frozen receipts and rebuild the fast stages before independent audits."""
import sys, time, importlib, argparse, json
sys.dont_write_bytecode=True
from b11_common import D,encoded,store,sig
TOPICS={'t1a':'anatomy','t1b':'cross','t2a':'cofactor','t2b':'legendre','t4':'fullwave','t3':'slide'}
def phase(t,stage):
    module=importlib.import_module('b11_'+TOPICS[t]);path=D/(t+'_prospective.json')
    before=time.monotonic()
    if stage in ('freeze','rebuild'):
        data=encoded(module.build());h=sig(data)
        if stage=='freeze':
            if path.exists() and path.read_bytes()!=data:raise ValueError(f'Existing {t} receipt differs')
            store(path,data);store(path.with_suffix('.sha256'),(h+'\n').encode())
        else:assert path.read_bytes()==data and path.with_suffix('.sha256').read_text().strip()==h
        result=dict(sha256=h)
    else:
        raise ValueError(stage)
    result['seconds']=round(time.monotonic()-before,6)
    store(D/(t+'_'+stage+'.json'),encoded(result))
    print(stage,t,result,flush=True)
    return h
def main():
    p=argparse.ArgumentParser();g=p.add_mutually_exclusive_group(required=True)
    for name in ('execute','prospective-only','audit','summarize'):g.add_argument('--'+name,action='store_true')
    p.add_argument('--topic',choices=TOPICS,nargs='+',help='Select topics to freeze or audit on a verified batch resume')
    args=p.parse_args();topics=args.topic or list(TOPICS)
    if args.topic and not (args.prospective_only or args.audit):p.error('--topic applies to prospective-only or audit')
    if args.execute or args.prospective_only:
        for t in topics:
            if not (D/(t+'_prospective.json')).exists():phase(t,'freeze')
    if args.execute or args.audit:
        if args.topic:
            for t in set(TOPICS)-set(topics):
                data=(D/(t+'_prospective.json')).read_bytes()
                audited=json.loads((D/(t+'_audit.json')).read_bytes())
                assert sig(data)==audited['sha256']==(D/(t+'_prospective.sha256')).read_text().strip()
                assert audited['soundness_violations']==0 and (t=='t2b' or audited['byte_identical'])
        reused='t2b'
        h=sig((D/(reused+'_prospective.json')).read_bytes())
        assert h==(D/(reused+'_prospective.sha256')).read_text().strip()
        assert h==json.loads((D/(reused+'_freeze.json')).read_bytes())['sha256']
        rebuilt={t:(h if t==reused else phase(t,'rebuild')) for t in topics}
        for t,h in rebuilt.items():
            before=time.monotonic();data=(D/(t+'_prospective.json')).read_bytes()
            assert sig(data)==h==(D/(t+'_prospective.sha256')).read_text().strip()
            out=importlib.import_module('b11_'+TOPICS[t]).audit(json.loads(data))
            assert out['soundness_violations']==0
            out.update(sha256=h,byte_identical=t!=reused,verification=('frozen_sha256_and_independent_replay' if t==reused else 'byte_exact_rebuild'),seconds=round(time.monotonic()-before,6))
            store(D/(t+'_audit.json'),encoded(out));print('audit',t,out,flush=True)
    if args.execute or args.summarize:
        from b11_report import summarize
        summarize()
if __name__=='__main__':main()

