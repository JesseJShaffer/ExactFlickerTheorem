"""Exact depth-lock anchor: W_H times native lcm(1..B) when H>=B.
More generally use only p<=H in the prime-power product.
"""
from receiver import *
def run():
    rows=[];checks=0;minimal=0
    for B,H in [(8,8),(32,64),(64,100),(128,256),(256,512),(256,1000),(1000,1000)]:
        head=prime_bank(H);A=1;W=prod(head);powers=[]
        for p in head:
            pe=1;e=0
            while pe*p<=B:pe*=p;e+=1
            A*=p*pe;powers.append((p,e,pe))
        # All lower powers of p through B are absorbed; one extra power
        # prevents any valuation change on all nonzero offsets <=B.
        L=prod(pe for _,_,pe in powers);assert A==W*L
        assert all(L%r==0 for r in range(1,B+1))
        assert all(A%r==0 for r in range(1,B+1))
        for p,e,pe in powers:
            assert depth(p,A)==e+1 and pe<=B<pe*p
            reduced=A//p
            # Removing one p factor leaves exactly depth e. There is a
            # translation t for which offset pe gains a p factor.
            u=reduced//pe;t=(-pow(u,-1,p))%p;assert t>0
            assert depth(p,t*reduced+pe)>e;minimal+=1
            for r in range(1,B+1):
                dr=depth(p,r)
                for t in (1,3):
                    for s in (-1,1):
                        x=t*A+s*r
                        assert x>0 and dr==depth(p,x)
                        assert decode(A,grid(A,x))==x
                        checks+=1
        K=prod(range(10**24+3,10**24+3+2*B))
        rows.append({'B':B,'H':H,'lock_bits':A.bit_length(),'primorial_bits':W.bit_length(),'factorial_H_bits':factorial(H).bit_length(),'factorial_2B_bits':factorial(2*B).bit_length(),'korial_length_2B_bits':K.bit_length(),'locked_prime_count':len(head),'A_lock':str(A),'lcm_factor':str(L),'scope':'positive translations, nonzero offsets only; minimal among positive integer anchors locking all p<=H for every positive t'})
    save('minimal_anchor_lock',{'rows':rows,'depth_grid_checks':checks,'minimality_negative_controls':minimal})
if __name__=='__main__':run()
