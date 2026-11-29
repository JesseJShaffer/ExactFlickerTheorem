"""All later eta joins and all row-zero degrees on the 13 certified character disks."""
from fractions import Fraction as Q
from math import ceil, factorial, floor, isqrt
from pathlib import Path
from hashlib import sha256
import argparse
import json
from uniform_jensen_disks import BASE, HIGH_SCALE, certify, disk_inputs, pi_lower, tail_bound

HERE=Path(__file__).resolve().parent
RECEIPT=HERE/'eta_join_recovery.json'
CHARTS={'chi4':[(45,0),(110,0),(174,0),(282,80),(350,85),(470,142)],
        'chi12':[(24,0),(52,0),(84,0),(135,28),(180,35),(245,55),(290,68)]}
D=1<<360
PI=pi_lower()


def sqrt_box(q):
    assert q>0
    n=isqrt(q.numerator*D**2//q.denominator)
    return Q(n,D),Q(n+1,D)


def exp_negative_upper(x):
    # e^x >= (Taylor_10(x/256))^256; use directed dyadic reciprocals and squares.
    v=x/256
    t=h=Q(1)
    for j in range(1,11):
        t=t*v/j
        h+=t
    y=ceil(D/h)
    for _ in range(8):
        y=(y*y+D-1)//D
    return Q(y,D)


def geom_error(p,r,k):
    m=0
    while (2*m+1)**2<r:m+=1
    y=sqrt_box(Q(48*(k+1),p))[1]
    x=PI*sqrt_box(Q(p*(k+1),3))[0]
    def bes(n):
        return sum(Q(factorial(n+j),factorial(j)*factorial(n-j)) / (2*x)**j for j in range(n+1))
    return 8*max(1,Q(p,2))*sqrt_box(Q(6,p))[1]*y**m*exp_negative_upper(x)*(bes(m)+y/(2*PI)*bes(m+1))


def cutoff(p,r,spare):
    # The underlying positive Bessel integral decreases in k. One certified evaluation suffices.
    k=1
    while geom_error(p,r,k)>=spare:
        k*=2
        if k>2**18:raise ValueError('Increase dyadic arithmetic precision for this circle.')
    a=k//2
    while a+1<k:
        b=(a+k)//2
        if geom_error(p,r,b)<spare:k=b
        else:a=b
    return k


def slim_lo(x):
    # Return the greatest dyadic power at most x.
    assert x>0
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if Q(2)**k>x:k-=1
    return k


def run(replay_charts):
    low=json.loads((HERE/'finite_prefix_nodes.json').read_bytes())
    high=json.loads((HERE/'disk_moments48.json').read_bytes())
    packet=json.loads((HERE/'signed_lobe_packet.json').read_bytes())
    result={}
    for f,p in [('chi4',3),('chi12',1)]:
        vals=[(Q(l-o,packet['scale']*factorial(k)),Q(h+o,packet['scale']*factorial(k)))
              for k,(l,h,o) in enumerate(packet['moments'][f])]
        assert len(vals)==73 and all(0<l<=h for l,h in vals)
        cases=[]
        prev0=prev1=0
        for count,(r,slope) in enumerate(CHARTS[f],1):
            assert r>prev0 and r-slope>prev1
            prev0,prev1=r,r-slope
            old,scale=(low['boxes'][f],low['scale']) if count<=2 else (high[f],HIGH_SCALE)
            coeff,e,_=disk_inputs(f,old,scale,r)
            boundary=Q(ceil(e*10**12),10**12)
            head=[(a+b)/2 for a,b in coeff]
            old_debit=sum(max(abs(a-mid),abs(b-mid))*r**j for j,((a,b),mid) in enumerate(zip(vals,head)))
            higher=sum(b*r**j for j,(a,b) in enumerate(vals) if j>=len(head))
            tail,anchor=tail_bound(f,r,vals)
            error=old_debit+higher+tail
            assert error<boundary
            if replay_charts:
                actual,_,test,_=certify(f,old,scale,r,slope)
                assert actual==count and test==boundary
            room=boundary-error
            k=cutoff(p,r,room)
            gap=geom_error(p,r,k)
            assert room>gap>0
            cases.append(dict(radius_at_infinity=r,shrink=slope,root_count=count,old_head_order=len(head)-1,
                              chart_bound=str(boundary),actual_error_upper_units_e24=ceil(error*10**24),
                              spare_lower_units_e24=floor(room*10**24),anchor_s=anchor,K_at_most=k,
                              join_error_upper_units_e24=ceil(gap*10**24),strict_remaining_lower_pow2=slim_lo(room-gap)))
        result[f]=dict(p=p,all_K_from=max(x['K_at_most'] for x in cases),charts=cases)
    return dict(results=result,source_sha256={f:sha256((HERE/f).read_bytes()).hexdigest() for f in
                ('finite_prefix_nodes.json','disk_moments48.json','signed_lobe_packet.json')},
                exact_rational_checks='1.00',paper_analytic_inputs='0.99',unrestricted='0.00')


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    ap.add_argument('--recheck-charts',action='store_true',help='also replay historical Bernstein, Schur and Sturm certificates')
    a=ap.parse_args()
    result=run(a.recheck_charts)
    data=(json.dumps(result,sort_keys=True,indent=2)+'\n').encode()
    if a.write:RECEIPT.write_bytes(data)
    else:assert RECEIPT.read_bytes()==data
    for f,row in result['results'].items():
        print(f,row['all_K_from'],[c['K_at_most'] for c in row['charts']])

if __name__=='__main__':main()
