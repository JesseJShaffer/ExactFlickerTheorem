"""Shared three-stage K-orial operator and symbolic compact corridor certificate."""
from math import isqrt,prod
from pathlib import Path
import json,sys
HERE=Path(__file__).resolve().parent
def source_primes(top):
    prime_bank_max=top;assert isqrt(top)<=prime_bank_max
    flags=bytearray(top+1)
    for p in range(2,isqrt(top)+1):
        if flags[p]==0:
            for j in range(p*p,top+1,p):flags[j]=1
    return [p for p in range(2,top+1) if not flags[p]]

def peel(A,start,length):
    """Remove only the powers already present in A, preserving higher powers."""
    if min(A,start)<1 or length<0:raise ValueError('Invalid K-orial')
    K=prod(range(start,start+length));step=K;head=A
    for p in source_primes(isqrt(A)):
        while head%p==0:
            head//=p
            if step%p==0:step//=p
    if head>1 and step%head==0:step//=head
    return step
def address(x,A,step,q):
    t,r=divmod(x,A);T,s=divmod(t,step)
    assert (A*step)%q==0
    base,rem=divmod(s*A+r,q);co=T*(A*step//q)+base
    assert x==T*A*step+s*A+r==q*co+rem
    return [T,s,r,co,rem]
def corridor(W,pm,pp,radius):
    assert W>=2 and 0<=radius<W and (W-1)%pm==0 and (W+1)%pp==0
    locks=[p for p in source_primes(W+1) if W%p==0]
    assert pm in source_primes(pm) and pp in source_primes(pp)
    assert pm!=pp and W%pm and W%pp
    step=pm*pp;R=W*step;assert all(R%p==0 for p in locks+[pm,pp])
    rows=[]
    for j in range(-radius,radius+1):
        p=next((p for p in locks+[pm,pp] if (W+j)%p==0),None)
        if p is None:raise ValueError(f'Uncovered offset {j}')
        co0=(W+j)//p
        run=R//p;assert R==p*run and W+j==p*co0
        rows.append(dict(offset=j,locked_divisor=p,cofactor_at_k0=co0,cofactor_increment=run,
                         address_at_k1=address(R+W+j,W,step,p)))
    first=max((max(0,-(-(2-a['cofactor_at_k0'])//a['cofactor_increment'])) for a in rows))
    return dict(W=W,minus=pm,plus=pp,R=R,start_k_all_proper=first,rows=rows)
def run():
    s=corridor(210,11,211,10)
    assert s['R']==487410 and s['start_k_all_proper']==1
    assert s['R']*19==9260790
    # Compare a locked divisor and the actual least owner on concrete members.
    small=source_primes(isqrt(3*s['R']+220));changed=[]
    for k in (1,2,3):
        for row in s['rows']:
            n=k*s['R']+210+row['offset'];true=next(p for p in small if n%p==0)
            if true!=row['locked_divisor']:changed.append([k,row['offset'],row['locked_divisor'],true])
    assert changed
    for A in range(2,33):
        for a in range(1,12):
            for h in range(1,5):
                K=prod(range(a,a+h));t=peel(A,a,h)
                assert A*t%K==0 and all((A*t//p)%K!=0 for p in source_primes(t) if t%p==0)
    return dict(full_carrier=True,prefix_cap_used=False,corridor=s,changed_owners=changed,
                k0_uncovered_proper=211,reference_stride=9260790,stride_ratio=19,
                peel_example_shared_prime=dict(A=6,K=12,step=peel(6,12,1)))
if __name__=='__main__':
    result=run();dest=HERE/'receipt.json'
    if '--write' in sys.argv:dest.write_text(json.dumps(result,indent=2)+'\n')
    else:assert result==json.loads(dest.read_text())
    print('Three-stage integer geometry: compact corridor, all 21 offsets and anchor peeling verified.')
