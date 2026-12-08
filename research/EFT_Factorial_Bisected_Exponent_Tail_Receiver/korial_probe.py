"""General K-orial depth lock and exact Legendre floor-depth checks.
Diagnostic extension: test the uniform sufficient block-length bound H>=2B.
"""
from receiver import *
def korial_depth(a,H,p):
    d=p;e=0
    while d<=a+H-1:e+=(a+H-1)//d-(a-1)//d;d*=p
    return e

def run():
    rows=[]
    for a in (1,5,10**9+17,10**24+3):
        for B in (1,7,32,256):
            H=2*B;K=prod(range(a,a+H));checks=locks=0
            for p in prime_bank(H):
                h=korial_depth(a,H,p);assert h==depth(p,K)>0
                for r in range(1,B+1):
                    e=depth(p,r);assert e<h
                    for t in (1,3):
                        for s in (-1,1):
                            n=t*K+s*r
                            if n<1:continue
                            assert depth(p,n)==e;assert decode(K,grid(K,n))==n;checks+=1
                locks+=1
            rows.append({'a':a,'B':B,'H':H,'head_primes':locks,'translated_depth_and_grid_checks':checks,'max_anchor_bits':K.bit_length()})
    assert depth(5,120+5)==3 and depth(5,5)==1==depth(5,120)
    save('korial_lock',{'rows':rows,'checks':sum(r['translated_depth_and_grid_checks'] for r in rows),'negative_control':{'A':120,'p':5,'offset':5,'old_depth':1,'new_depth':3}})
if __name__=='__main__':run()
