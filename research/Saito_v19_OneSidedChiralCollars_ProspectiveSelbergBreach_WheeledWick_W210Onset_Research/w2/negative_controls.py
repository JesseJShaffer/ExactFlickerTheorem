"""Reject over-horizon moments, misnormalized selectors and removed priced Gram rows."""
from frontier import *
def independent_log(n):
    def segment(a,b):
        t=F(a-b,a+b);power=t;value=F(0)
        for k in range(105):
            value+=2*power/(2*k+1);power*=t*t
        return value,value+2*power/(211*(1-t*t))
    k=n.bit_length()-1;a,b=segment(n,1<<k);c,d=segment(2,1)
    return a+k*c,b+k*d
def arithmetic_checks():
    ns=(1,2,3,5,7,127,128,129,32767,32768,32769,32768**2-1,32768**2,32768**2+1,32768**2+65536)
    for n in ns:
        a,b=independent_log(n);l,u=ln(n)
        if not F(l,S)<=a<=b<=F(u,S):raise ArithmeticError('directed logarithm containment')
    samples=0
    for n in (128,512,4096):
        for m in (1,4,8,9,12):
            for d in (1,2,3,7,12,16,31,63):
                p=lcm(d,m)
                if p>2*n:continue
                for r in range(m):
                    a=progression(n,d,m,r)
                    direct=sum(((n*n+i)%d==0 and (n*n+i)%m==r)for i in range(1,2*n+1))
                    if a!=direct:raise ArithmeticError('direct RASTER mismatch')
                    samples+=1
    from rail_transport import reduce_pair,discover_pair
    sizes=[]
    for n in (128,256):
        d=design(n,'p2',(4,8,9));reduced=reduce_pair(n,d)
        cells=discover_pair(n,1,d,reduced,write=False,return_enclosure=True)
        ref,proof=solve(n,1,'p2',(4,8,9),d,False)
        if cells!=ref['ticks']:raise ArithmeticError('CRT transportation mismatch')
        sizes.append([n,d[2].shape[1],reduced[0].shape[1],cells[1]-cells[0]])
    return len(ns),samples,sizes
def run():
    logs,rows,crt=arithmetic_checks();emitted=[]
    try:progression(128,257,1,0);emitted.append('horizon')
    except ValueError:pass
    try:normed([3,1],2);emitted.append('normalization')
    except ValueError:pass
    attempted=0
    for n in (128,256,512):
        for b in BASE:
            j=Mixed(n,b);path=HERE/'seeds'/f'G{n}_{b}.bin';cuts,seed=unpack(path)
            for m,r,es,vec in cuts:j.square(m,r,vec,es)
            x,lo,hi=j.compact(j.stdv,seed,path.with_suffix('.compact'),False)
            if -ticks(-hi)-ticks(lo)>1:raise ArithmeticError('invalid original certificate')
            _,priced=unpack(path.with_suffix('.compact'))
            binds=[i for i,charge in priced if int(charge,16)>0 and j.tags[i][0]=='gram' and j.tags[i][1]>1]
            for i in binds:
                n0,unit,co=j.raw[i]
                # The exact original upper used a positive price on this row.
                # Replace by a redundant cap expansion, then demand equal precision.
                redundant=sum(a*j.cap[k]for k,a in co.items())
                if redundant<=n0:continue
                attempted+=1
                j.raw[i]=(redundant,unit,co)
                try:
                    xx,ll,uu=j.compact(j.stdv,seed,path.with_suffix('.compact'),False)
                    if -ticks(-uu)-ticks(ll)<=1:emitted.append('missing_gram')
                except ValueError:pass
                if emitted:raise ValueError(emitted)
                return dict(target_label_queries=0,over_horizon='rejected',misnormalized='rejected',dropped_binding_gram='rejected',tested_row=i,directed_logs=logs,direct_period_rows=rows,CRT_transport=crt,N=n,base=b,emitted_certificates=0)
    raise ArithmeticError(('no effective binding row',attempted))
if __name__=='__main__':print(json.dumps(run(),sort_keys=True))
