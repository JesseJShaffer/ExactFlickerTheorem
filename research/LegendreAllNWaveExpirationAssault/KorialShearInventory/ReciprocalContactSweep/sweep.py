"""Test the reciprocal sawtooth along the two actual quotient axes."""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
from math import isqrt
from collections import Counter
import json

HERE=Path(__file__).resolve().parent
X=HERE.parent/'SourceTensor'
D=HERE.parent/'DualWaveSupply'
MODES=('physical','delete','double')


def saw(x,p):
    return Q(x%p,p)


def window(x,d,e,s,H,K):
    # Translate the d-axis by e*k. A full cofactor digit cancels from the slope.
    best=Q(H)
    example=None
    for k in range(1,min(K, (H-1)//e)+1):
        h=e*k
        lo=Q(k*x,d*(s+H-h-1)*(s+H-1))
        hi=Q(k*x,d*s*(s+h))
        # Nearest integer below the strip and nearest integer above.
        for j in (lo.numerator//lo.denominator,hi.numerator//hi.denominator+1):
            a,b=sorted((abs(j-lo),abs(j-hi)))
            if not a:
                continue
            charge=(H-h)*b+h*(1+1/(4*a))
            if charge<best:
                best=charge
                example=(k,j,a,b)
    return best,example


def audit_endpoint(x,d,e,s,H,K):
    bound,trial=window(x,d,e,s,H,K)
    Y=[saw(x,d*e*i) for i in range(s,s+H)]
    actual=sum(2*z-1 for z in Y)
    assert abs(actual)<=bound<=H
    assert all(z==saw(x,d*e)/i+saw(x//(d*e),i) for i,z in enumerate(Y,s))
    if trial is None:
        return bound,actual,None
    k,j,a,b=trial
    h=e*k
    carry=Q()
    prev=None
    for i,(v,w) in enumerate(zip(Y,Y[h:]),s):
        delta=j-Q(k*x,d*i*(i+h))
        assert a<=abs(delta)<=b and (prev is None or prev*delta>0 and prev<=delta)
        assert (v+delta-w).denominator==1
        diff=w*(1-w)-v*(1-v)
        assert delta*(1-2*v)-delta**2<=diff<=delta*(1-2*w)+delta**2
        carry+=diff/delta
        prev=delta
    assert abs(carry)<=h/(4*a)
    return bound,actual,dict(k=k,step=h,j=j,min=str(a),max=str(b))


def physical(contacts):
    tests=json.loads((X/'receipt_tensor.json').read_bytes())['rows']
    costs=json.loads((D/'receipt_supply.json').read_bytes())['tests']
    hits=Counter()
    for a,c,b in zip(tests,contacts,costs,strict=True):
        assert a['t']==b['t']==c['t'] and a['n']==b['n']==c['n']
        for key in MODES:
            p=c[key]
            d=a[key]
            unit=Q(a['unit'])
            G=c['physical']['N']/unit
            assert p['inner']+p['outer']-p['N']==d['plain']
            assert c['physical']['outer']==c['delete']['outer']
            old=b[key]['C']
            net=(p['N']-p['inner']-p['outer'])/G+Q(old['extra'])-Q(old['zero'])
            assert net==Q(d['limit'])
            hits[key]+=int(net>Q(d['joint_charge']))
    assert hits['delete']==hits['double']==0
    return dict(hits)


def run():
    for base,name in [(X,'receipt_tensor.json'),(X,'receipt_contacts.json'),(D,'receipt_supply.json')]:
        assert sha256((base/name).read_bytes()).hexdigest()+'  '+name in (base/'SHA256SUMS').read_text().splitlines()
    contacts=json.loads((X/'receipt_contacts.json').read_bytes())['rows']
    joint=physical(contacts)
    rows=[]
    # All d,e are test divisors of the two coordinates. No prime mask is
    # applied inside a rectangle at a fixed d,e.
    for n,W,y in [(3,210,37),(4,2310,117),(5,30030,412),(6,510510,1525)]:
        starts=[a['t'] for a in contacts if a['n']==n]
        begin=len(rows)
        for t in (starts[0],starts[-1]):
            L=t*W-1
            U=L+2*W
            for d in (1,11,37):
                low=y*y//d+1
                stop=isqrt(L)//d+1
                for e in (1,2,5,30):
                    for j in range(9):
                        s=low+(stop-low)*j//10
                        H=min(512,stop-s,max(20,isqrt(s**3*d//L)))
                        if H<5:
                            continue
                        a,v,al=audit_endpoint(L,d,e,s,H,24)
                        b,w,au=audit_endpoint(U,d,e,s,H,24)
                        count=sum(U//(d*e*i)-L//(d*e*i) for i in range(s,s+H))
                        model=sum(Q(U-L,d*e*i) for i in range(s,s+H))
                        assert count-model==(v-w)/2
                        err=abs(v-w)/2
                        on=(a+b)/2
                        assert err<=on<=H
                        rows.append(dict(n=n,t=t,d=d,e=e,s=s,H=H,lower=al,upper=au,
                            count=count,units_per_million=(10**6*on//H),
                            off=H,on=str(on),absolute_error_upper12=-(-err*10**12//1)))
        data=rows[begin:]
        print(n,len(data),sum(Q(x['on'])<x['off'] for x in data),
              sum(Q(x['on']) for x in data)*10**6//sum(x['off'] for x in data),flush=True)
    print('joint',joint)
    obj=dict(all_checks_ok=True,rows=rows,joint=joint,
             native_operator_receipts=dict(addressed_strips=len(rows),shear_lifts=2*sum(x['H'] for x in rows),
                 signed_boards=len(contacts),twin_controls=2*len(contacts)))
    (HERE/'receipt_sweep.json').write_text(json.dumps(obj,sort_keys=True,indent=2)+'\n')


if __name__=='__main__':
    assert __debug__
    run()
