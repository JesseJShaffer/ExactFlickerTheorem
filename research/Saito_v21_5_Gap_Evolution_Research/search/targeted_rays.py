"""Search and certify the prime gaps crossing the repaired 1586-plan centers."""
import argparse
from collections import Counter
from math import gcd
from pathlib import Path
import json
from gap_certificate import make_prime_certificates, verify_prime_certificates
from hunter_audit import primes_to


SMALL=primes_to(251)
BASES=[2,3,5,7,11]


def composite_witness(n):
    for q in SMALL:
        if n>q and n%q==0:return q
    # A failed Fermat congruence proves compositeness. A pass is sent to
    # the order-certificate generator before any final primality label.
    for a in BASES:
        if pow(a,n-1,n)!=1:return -a
    return None


def nearest_candidate(x,offset,step):
    while composite_witness(x+offset) is not None:offset+=step
    return offset


def templates(phases):
    rays={}
    for conf in phases['target_1586_phase_audit']:
        cert=conf['corrected']
        res,m=cert['center_residue'],cert['center_stride']
        lo,hi=cert['target_endpoint_offsets']
        a,b=cert['nearest_unstruck_offsets']
        key=(res,m,lo,hi)
        if key not in rays:rays[key]=dict(residue=res,stride=m,target_endpoints=[lo,hi],inner_span=[a,b],plans=[])
        rays[key]['plans'].append([conf['source'],conf['rank']])
    return list(rays.values())


def verify(data,phases):
    valid=verify_prime_certificates(data['certificates']);th=data['lower_left_start']
    bases=templates(phases)
    assert len(bases)==len(data['rays'])
    all_widths=Counter()
    rows=[]
    for old,ray in zip(bases,data['rays']):
        for key,v in old.items():assert ray[key]==v
        r,m,lo,hi=ray['residue'],ray['stride'],*ray['target_endpoints']
        k0=ray['first_k']; assert r+k0*m+lo>=th>r+(k0-1)*m+lo
        assert len(ray['observed_offsets'])==data['k_per_ray']
        max_width=0;hit=None;excluded=0
        for j,(a,b) in enumerate(ray['observed_offsets']):
            x=r+(k0+j)*m; p=x+a; q=x+b
            assert a<0<b and p in valid and q in valid
            assert all(composite_witness(n) is not None for n in range(p+2,q,2))
            assert (p%2,q%2)==(1,1) and b-a>=ray['inner_span'][1]-ray['inner_span'][0]
            if lo<a<hi or lo<b<hi:excluded+=1
            all_widths[b-a]+=1
            if b-a>max_width:
                max_width=b-a;hit=dict(k=k0+j,physical_center=x,left_prime=p,right_prime=q,width=q-p)
        rows.append(dict(plans=ray['plans'],residue=r,stride=m,k_range_halfopen=[k0,k0+len(ray['observed_offsets'])],
                         certified_target_exclusions=excluded,largest_crossing_gap=hit))
    return dict(evidence_class='EXACT_FINITE_REPAIRED_RAY_SAMPLE',lower_left_start=th,k_per_ray=data['k_per_ray'],
                deduplicated_rays=len(rows),coordinate_cases=sum(all_widths.values()),
                target_exclusions=sum(x['certified_target_exclusions'] for x in rows),
                maximum_crossing_gap=max(all_widths),
                winning_ray=max(rows,key=lambda s:s['largest_crossing_gap']['width']),rays=rows)


def build(phases,lower,steps):
    endpoints=set();rays=templates(phases)
    for ray in rays:
        r=ray['residue'];m=ray['stride'];lo,hi=ray['target_endpoints']
        k0=-((r+lo-lower)//m);ray['first_k']=k0
        a0,b0=ray['inner_span'];out=[]
        for k in range(k0,k0+steps):
            x=r+k*m
            a=nearest_candidate(x,a0,-2);b=nearest_candidate(x,b0,2)
            endpoints.update((x+a,x+b));out.append([a,b])
        ray['observed_offsets']=out
    return dict(lower_left_start=lower,k_per_ray=steps,rays=rays,certificates=make_prime_certificates(endpoints))


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('phases',type=Path);cli.add_argument('certificate',type=Path);cli.add_argument('summary',type=Path)
    cli.add_argument('--build',action='store_true');cli.add_argument('--steps',type=int,default=256)
    cli.add_argument('--lower',type=int,default=100000000000010000881)
    args=cli.parse_args();phases=json.loads(args.phases.read_text())
    if args.build:
        if args.steps<1:cli.error('steps must be positive')
        data=build(phases,args.lower,args.steps)
        args.certificate.write_text(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')
    else:data=json.loads(args.certificate.read_text())
    result=verify(data,phases)
    args.summary.write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
    print(result['coordinate_cases'],result['target_exclusions'],result['maximum_crossing_gap'])
