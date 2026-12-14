"""Check the formal Geode coefficients and the subcubic paired arithmetic specialization."""
from collections import defaultdict
from itertools import product
from math import comb, factorial
from pathlib import Path
import json
from paired_geode import compute, layers

def multiply(a,b,cap):
    out=defaultdict(int)
    for (i,j),v in a.items():
        for (k,l),w in b.items():
            if i+j+k+l<=cap:
                out[i+k,j+l]+=v*w
    return dict(out)

def pow_trunc(s,k,cap):
    value={(0,0):1}
    for _ in range(k):value=multiply(value,s,cap)
    return value

def coefficients(a,b,cap):
    # Formal S=1+u*S^a+v*S^b; determine each successive homogeneous layer.
    s={(0,0):1}
    for n in range(1,cap+2):
        pa,pb=pow_trunc(s,a,n-1),pow_trunc(s,b,n-1)
        for i in range(n+1):
            j=n-i
            s[i,j]=pa.get((i-1,j),0)+pb.get((i,j-1),0)
    # Solve (u+v)*G=S-1 coefficientwise without dividing by a possibly zero point value.
    g={}
    for n in range(cap+1):
        for i in range(n+1):
            j=n-i
            g[i,j]=s[i,j+1]-g.get((i-1,j+1),0)
        assert g[n,0]==s[n+1,0]
    return s,g

def main():
    cap=8
    a,g=coefficients(2,3,cap)
    for (i,j),v in a.items():
        num=factorial(2*i+3*j)
        den=factorial(1+i+2*j)*factorial(i)*factorial(j)
        assert v*den==num
    s,k=coefficients(3,3,cap)
    s3,g3=layers(cap+1)
    for (i,j),v in k.items():
        assert s[i,j]==s3[i+j]*comb(i+j,i)
        assert v==g3[i+j]*comb(i+j,i)
    assert (a[1,1],g[1,1],s[1,1],k[1,1])==(5,16,6,24)
    here=Path(__file__).resolve().parent
    res=compute(1123,13,True)
    assert res==json.loads((here/'paired_face_receipt.json').read_text())
    # Both diagonal-square roles occur and are counted exactly once.
    diag=compute(85,5,True)
    assert diag['cells']['SQ_A/SQ_A']['card']==1
    print("Passed formal bi-tri and collapsed-cubic Geode coefficients through degree 8, paired fibers, cubic readout and diagonal-square fixture.")
if __name__=='__main__':main()
