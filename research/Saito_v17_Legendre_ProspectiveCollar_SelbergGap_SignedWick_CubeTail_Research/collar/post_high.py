from post_budget import *
from post_extend import ext
if __name__=='__main__':
    seal()
    for n in (32768,16384,8192,4096,2048):
        for w in ([2,6,30] if n<=4096 else [2,6]):
            for k,p in [('BUF',1),('BUF',2),('BUF',4),('BUF',8)]:
                one(n,w,k,p);ext()
