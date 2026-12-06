"""Search nested source-only collar polytopes for exact first-zero widths."""
from discover import *
from functools import cache
def readvec(p):
    return tuple({i:F(f) for i,f in v} for v in json.loads(gzip.decompress(p.read_bytes())))
@cache
def objective(case):
    try:xs,ys=readvec(sealed_file(case))
    except FileNotFoundError:
        data=geom(case);xs,ys=propose(case,data);packcert(case,xs,ys)
        return sum(z*int(data[2][i]) for i,z in xs.items())
    data=geom(case);return sum(z*int(data[2][i])for i,z in xs.items())
def search(c):
    n,w,l,o=c
    case=lambda k:(n,w,0,l,o,k,0)
    a=2 if o else 1;b=a
    if not objective(case(a)):return c,a
    while objective(case(b)):
        a=b;b=b*2
        if b>2**13: return c,('greater than',a)
    while b>a+1:
        k=(a+b)//2
        if objective(case(k)):a=k
        else:b=k
    return c,b
if __name__=='__main__':
    args=sys.argv[1:];jobs=[tuple(map(int,l.split()))for l in Path(args[0]).read_text().splitlines()]
    with ProcessPoolExecutor(max_workers=int(args[1])) as ex:
        fs={ex.submit(search,t):t for t in jobs}
        for f in as_completed(fs):
            try:print('firstzero',f.result(),flush=True)
            except Exception as e:print('FAILED',fs[f],str(e),flush=True)
