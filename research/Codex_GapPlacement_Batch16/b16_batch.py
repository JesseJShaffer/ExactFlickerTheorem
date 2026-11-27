"""Run each frozen track in a fresh process. From this folder use: b16_batch.py t1 first."""
import sys
import time
import resource
import importlib
from core16 import D,enc,read,sha

def stage(track,attempt):
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    assert track in ('t1','t2','t3','t4') and attempt in ('first','replay')
    spec=D/'prospective_batch16_spec.json'
    assert sha(spec.read_bytes())==(D/'prospective_batch16_spec.sha256').read_text().split()[0]
    def cpu():
        r=resource.getrusage(resource.RUSAGE_CHILDREN)
        return time.process_time()+r.ru_utime+r.ru_stime
    start=time.time(); clock=time.monotonic(); c=cpu()
    payload=enc(importlib.import_module(track+'gen').run())
    dst=D/(track+'.json')
    if attempt=='first':dst.write_bytes(payload)
    else:assert payload==dst.read_bytes()
    (D/f'{track}_{attempt}.json').write_bytes(enc(dict(start=start,end=time.time(),wall=time.monotonic()-clock,cpu=cpu()-c,sha256=sha(payload))))
if __name__=='__main__':stage(*sys.argv[1:])
