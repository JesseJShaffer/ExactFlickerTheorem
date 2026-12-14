from ladder import *
from receiver import *
from pathlib import Path
import sys
def quick(n,w,k,p):
    f=BASE/'witnesses'/f'{n}_{w}_{k}_{p}.json'
    if f.exists():return
    lim=(1,10*n,3) if k=='OMEGA3' else None
    for limits in ([lim,(n*n-16*n,n*n+2*n,3),(1,100*n,3)] if lim else [None]):
        rec,obj=solve(n,w,k,p,32,limits,'highs-ipm')
        if not obj:continue
        if limits is not None and rec['minimum']!='0':continue
        out={'receipt':rec,**obj}
        if limits:out['restricted_generator']=list(limits)
        write(f,out);print(n,w,k,p,rec['minimum'],flush=True);return
if __name__=='__main__':
    for n in [128,216,256,512,1024,2048,4096,8192,16384,32768]:
        for w in ([2,6,30] if n<=4096 else [2,6]):
            if sys.argv[1]=='omega':quick(n,w,'OMEGA3',0)
            else:
                for k,ps in [('BUF',[1,2,4,8,16,32]),('SYM',[128,64,32,16,8,4,2])]:
                    for p in ps:quick(n,w,k,p)
