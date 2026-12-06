"""Group charge budgets on an identical feature pattern give one Loewner minorant."""
from selector import *
def test(n,b,data,discover):
    _,rhs,A,ids,_=data;es=list(divisor_amp(n,b)[1]);feat=[tuple(e for e in es if h%e==0) if gcd(h,b)==1 else () for h in ids]
    groups=sorted(set(feat)-{()});M=[[0]*len(es)for _ in es];detail=[]
    dl=ln(n*n)
    for u,g in enumerate(groups):
        lo=[(dl[0]-ln(h)[1])*QPRICE//S if f==g else 0 for h,f in zip(ids,feat)]
        hi=[ceildiv((dl[1]-ln(h)[0])*QPRICE,S) if f==g else 0 for h,f in zip(ids,feat)]
        path=HERE/'seeds'/f'M{n}_{b}_{u}.bin'
        wt=witness(A,rhs,lo,path,discover)
        a,z,_,fix=certify(A,rhs,lo,hi,wt,F(1));val=int(a*QPRICE)
        ix=[es.index(e)for e in g]
        for j in ix:
            for k in ix:M[j][k]+=val
        detail.append([list(g),val])
    out=dict(evidence_class='PROSPECTIVE_SEALED',N=n,base=b,patterns=detail,precision=135,common_matrix=M,positive_definite=pdt(M))
    if not out['positive_definite']:
        for u,e in enumerate(es[1:]):
            lo=[(dl[0]-ln(h)[1])*QPRICE//S if e in f else 0 for h,f in zip(ids,feat)]
            hi=[ceildiv((dl[1]-ln(h)[0])*QPRICE,S) if e in f else 0 for h,f in zip(ids,feat)]
            path=HERE/'seeds'/f'neg{n}_{b}_{u}.bin'
            wt=witness(A,rhs,lo,path,discover);a,z,_,_=certify(A,rhs,lo,hi,wt,F(1))
            if z<0:
                out.update(evidence_class='FALSIFIED_OR_REFUTED',direction_divisor=e,negative_diagonal_upper_tick66=-ticks(-z),law=path.name);break
    return out
if __name__=='__main__':
    for n in (128,256,512):
        data=design(n,'p2',(4,8))
        for b in (6,30):
            r=test(n,b,data,True);print(n,b,r['positive_definite'],r.get('direction_divisor'),flush=True)
