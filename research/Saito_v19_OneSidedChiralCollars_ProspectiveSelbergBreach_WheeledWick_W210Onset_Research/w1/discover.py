"""Discover rational witnesses before the commitment, optionally in parallel."""
from solver import *
import gzip,traceback,time
from concurrent.futures import ProcessPoolExecutor,as_completed
WIT=HERE/'certificates'
def token(key):return '_'.join(map(str,key))
def sealed_file(key):return WIT/(token(key)+'.gz')
def packcert(case,x,y):
    p=sealed_file(case);p.parent.mkdir(exist_ok=True)
    def arr(v):
        return [[int(i),str(z)] for i,z in sorted(v.items()) if z]
    c=json.dumps([arr(x),arr(y)],separators=(',',':')).encode()
    tmp=p.with_suffix('.tmp'+str(os.getpid()));tmp.write_bytes(gzip.compress(c,3,mtime=0))
    try:os.link(tmp,p)
    except FileExistsError:pass
    finally:tmp.unlink()
def proc(c):
    t=time.monotonic()
    if sealed_file(c).exists():return
    data=geom(c);x,y=propose(c,data);packcert(c,x,y)
    print('cert',*c,str(sum(z*int(data[2][i]) for i,z in x.items())),round(time.monotonic()-t,2),flush=True)
def grids():
    for n in [128,256,512,1024,2048,4096,8192,16384,32768]:
        for g in (0,1):
            if g and n>4096: continue
            for w in (2,6):
                for l in range(4):
                    for o,ks in ((0,(1,2,4) if g else (1,2,3,4)),(1,(2,3,4) if g else (2,3,4,5))):
                        for k in ks:yield (n,w,g,l,o,k,0)
if __name__=='__main__':
    from argparse import ArgumentParser
    p=ArgumentParser();p.add_argument('--min',type=int,default=128);p.add_argument('--max',type=int,default=32768);p.add_argument('--procs',type=int,default=3);p.add_argument('--list')
    args=p.parse_args();cases=[tuple(map(int,l.split())) for l in Path(args.list).read_text().splitlines()] if args.list else list(grids())
    cases=[c for c in cases if args.min<=c[0]<=args.max and not sealed_file(c).exists()]
    with ProcessPoolExecutor(max_workers=args.procs) as ex:
        tasks={ex.submit(proc,c):c for c in cases}
        for j in as_completed(tasks):
            try:j.result()
            except Exception as e:print('FAILED',tasks[j],repr(e),flush=True)
