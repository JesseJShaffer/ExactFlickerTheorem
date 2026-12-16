"""Directed integer enclosures for a continuous exponent model only.
One unit of exponent is one third of log_N. No statement about actual primes.
"""
import json
from collections import Counter
from check_square_grid import replay

D=1<<68


def up(x,y):
    return (x+y-1)//y


def volume(m):
    # Each entry encloses a whole exponent interval [i/m,(i+1)/m].
    # A j-factor contribution is the integral of D_(j-1)(t-u)/(j*u).
    prev={i:(3*m*D//(i+1),up(3*m*D,i)) for i in range(m,4*m)}
    readouts=[prev]
    for j in (2,3):
        cur={}
        for i in range(j*m,4*m):
            lo=hi=0
            for h in range(m,i-(j-1)*m+1):
                a=i-h
                left=prev[max((j-1)*m,a-1)]
                right=prev[a]
                if a>(j-1)*m:
                    lo+=min(left[0],right[0])//(j*(h+1))
                hi+=up(max(left[1],right[1]),j*h)
            cur[i]=(lo,hi)
        readouts.append(cur)
        prev=cur
    # Singleton. Sorted upper factors, two strikes.
    slo=shi=0
    for i in range(m,2*m):
        for h in range(2*m,(6*m-i+1)//2):
            k=6*m-i-h
            if i+2*h+3<=6*m:
                slo+=6*m*D//((i+1)*(h+1)*k)
            shi+=up(6*m*D,i*h*(k-2))
    # One read per short unordered pair. Remaining depth is 1, 2 or 3.
    pairs=[]
    for table in readouts:
        lo=hi=0
        for i in range(m,3*m//2):
            for h in range(i,3*m-i):
                k=6*m-i-h
                left=table[max(3*m,k-2)]
                right=table[k-1]
                if i<h and i+h+2<=3*m:
                    lo+=min(left[0],right[0])//((i+1)*(h+1))
                hi+=up(max(left[1],right[1]),i*h)
        pairs.append((lo,hi))
    return dict(resolution=m,singleton=[slo,shi],pairs=pairs,
        margin=[D//2-shi-sum(x[1] for x in pairs),D//2-slo-sum(x[0] for x in pairs)])


if __name__=="__main__":
    assert __debug__
    out=[volume(m) for m in (96,192,384,768)]
    assert max(x["margin"][0] for x in out)<=min(x["margin"][1] for x in out)
    # Check the matching integer identity independently of the continuum
    # calculation. These physical charges never determine any integration bound.
    tally=Counter()
    samples=[]
    for n in (104,118,1326):
        case=replay(n,tally,None)
        u,r,g,s,j,p,_=case["physical"]
        s1=p-j-(u+r+s-g)
        assert s1>0
        samples.append([n,p,s1,j,u+r+s-g])
    assert samples==[[104,21,9,10,2],[118,21,9,8,4],[1326,169,76,84,9]]
    tally["non_square_defect"]=len(samples)
    print(json.dumps(dict(all_checks_ok=True,unit=D,scope="model only",bounds=out,
        separate_physical_checks=samples,physical_fields=["N","P","S1","J","floor"],
        native_operator_receipts=tally),
        separators=(",",":"),sort_keys=True))
