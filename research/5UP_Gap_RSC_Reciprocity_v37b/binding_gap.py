#!/usr/bin/env python3
from gap_audit import *
def main():
    p,q,E=479001629,479001643,479001638;g=q-p;P=seed(math.isqrt(q)+1);z=root(q,3);n,t,f=rq_certificate(P,p+1,q,z);assert f>0
    assert factor(p,P)==[(p,1)] and factor(q,P)==[(q,1)] and all(factor(x,P)!=[(x,1)] for x in range(p+1,q));assert E-p==9
    out=[];summary=[];bits=native_bits(720,P)
    for W in (120,720):
        A=np.arange(g|1,W-g,2);assert W>3*g and np.all(A>=g) and np.all(A+g<W) and np.all(E-A<=p)
        S=[];pl=pu=cc=0
        for a in map(int,A):
            b=E-a;fs=factor(b,P);lp=bool(bits[a]);up=fs==[(b,1)];pl+=lp;pu+=up;cc+=not lp and not up
            if lp and up:S.append((a,b))
            if lp:out.append(dict(W=W,a=a,b=b,source=';'.join(f'{p}^{e}' for p,e in fs),PA=int(up)))
        assert len(S)==pl+pu-len(A)+cc
        summary.append(dict(P=p,Q=q,E=E,gap=g,certified_gap_upper=g,RQ=n,TQ=t,RQ_floor=f,W=W,span=W-2*g,slots=len(A),P_low=pl,P_up=pu,miss=pl-len(S),CC=cc,PA=len(S),witnesses=';'.join(f'{a}+{b}' for a,b in S)))
    assert summary[0]['PA']==0 and summary[1]['PA']>0
    write('gap_binding_owners.csv',out);write('gap_binding.csv',summary);print(summary)
if __name__=='__main__':main()
