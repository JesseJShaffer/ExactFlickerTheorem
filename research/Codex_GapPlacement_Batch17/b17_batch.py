"""Run each frozen track in a fresh process. From this folder use: b17_batch.py t1 first."""
import sys
import time
import resource
import importlib
from pathlib import Path
from core17 import D,R,enc,read,sha

def stage(track,attempt):
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    assert track in ('t1','t2','t3','t4') and attempt in ('first','replay')
    spec=D/'prospective_batch17_spec.json'
    assert sha(spec.read_bytes())==(D/'prospective_batch17_spec.sha256').read_text().split()[0]
    def cpu():
        r=resource.getrusage(resource.RUSAGE_CHILDREN)
        return time.process_time()+r.ru_utime+r.ru_stime
    start=time.time(); clock=time.monotonic(); c=cpu()
    payload=enc(importlib.import_module(track+'run').run())
    sources={Path(__file__).resolve()}
    for module in tuple(sys.modules.values()):
        path=getattr(module,'__file__',None)
        if path:
            path=Path(path).resolve()
            if path.is_relative_to(R) and path.suffix=='.py':sources.add(path)
    for binary in D.glob('*.so'):
        # Local builds may be present from another run. Including their source
        # is a deterministic conservative superset of native dependencies.
        src=D/(binary.stem+'.cpp')
        if not src.exists():src=next(D.parent.glob('Codex_GapPlacement_Batch*/'+binary.stem+'.cpp'))
        sources.add(src)
    source_hashes={str(path.relative_to(R)):sha(path.read_bytes()) for path in sorted(sources)}
    dst=D/(track+'.json')
    if attempt=='first':dst.write_bytes(payload)
    else:assert payload==dst.read_bytes()
    (D/f'{track}_{attempt}.json').write_bytes(enc(dict(start=start,end=time.time(),wall=time.monotonic()-clock,cpu=cpu()-c,sha256=sha(payload),sources=source_hashes)))
if __name__=='__main__':stage(*sys.argv[1:])
