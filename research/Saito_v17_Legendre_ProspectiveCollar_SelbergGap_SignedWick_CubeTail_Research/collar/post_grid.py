from post_budget import *
ns=[128,216,256,512,1024,2048,4096,8192,16384,32768]
if __name__=='__main__':
    seal()
    for n in ns:
        for w in ([2,6,30] if n<=4096 else [2,6]):
            for k,p in ([('T2b',0)] if sys.argv[1]=='physical' else [('BUF',i) for i in [1,2,4,8,16,32]]+[('SYM',i) for i in [128,64,32,16,8,4,2]]+[('OMEGA3',0)]):
                # Broad models can require millions of columns. Other receipts
                # may discharge such cells via a feasible zero-target sublaw.
                if k=='OMEGA3' and n>1024:continue
                if k=='SYM' and 2*n*n//p>1000000:continue
                one(n,w,k,p)
