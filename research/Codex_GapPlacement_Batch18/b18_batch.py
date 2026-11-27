"""Run an accepted track or compare its canonical bytes in a fresh interpreter."""
from core18 import *
import importlib,resource,time
def cpu():
    c=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+c.ru_utime+c.ru_stime
def run(track,mode):
    assert __debug__ and track in ('t1','t2','t3','t4') and mode in ('first','replay')
    digest=sha((D/'prospective_batch18_spec.json').read_bytes())
    assert digest==(D/'prospective_batch18_spec.sha256').read_text().split()[0]
    start=time.time();wall=time.monotonic();pc=cpu()
    module=importlib.import_module(track)
    result=enc(module.run())
    dst=D/(track+'.json')
    if mode=='first':dst.write_bytes(result)
    else:assert dst.read_bytes()==result
    paths={Path(__file__).resolve()}
    for m in tuple(sys.modules.values()):
        p=getattr(m,'__file__',None)
        if p:
            path=Path(p).resolve()
            if path.is_relative_to(R) and path.suffix=='.py':paths.add(path)
    # Explicit paths for nonstandard imports and dynamically compiled owners.
    for p in getattr(module,'DEPENDENCIES',[]):paths.add(p)
    for p in D.glob('*.cpp'): 
        if p.stem in getattr(module,'NATIVE',[]):paths.add(p)
    for name in ('b8_t3_kernel',*getattr(module,'NATIVE',[])):
        p=D/(name+'.cpp')
        if not p.exists():p=next(D.parent.glob('Codex_GapPlacement_Batch*/'+name+'.cpp'))
        paths.add(p)
    receipt=dict(sha256=sha(result),start=start,end=time.time(),wall=time.monotonic()-wall,cpu=cpu()-pc,spec=digest,
                 sources={str(p.relative_to(R)):sha(p.read_bytes()) for p in sorted(paths)})
    (D/f'{track}_{mode}.json').write_bytes(enc(receipt))
if __name__=='__main__':run(*sys.argv[1:])

