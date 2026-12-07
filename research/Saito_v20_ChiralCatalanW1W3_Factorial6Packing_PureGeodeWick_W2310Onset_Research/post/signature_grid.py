"""Native wheel coordinate ledger. Keep both components of every selected divisor signature."""
from hashlib import sha256
from itertools import product
from post.guard import ROOT,check,save
import json

def shift(pair,d,delta):
    q,r=pair
    carry,new_r=divmod(r+delta,d)
    return q+carry,new_r

def lift(pair,d,p):
    q,r=pair
    h,a=divmod(q,p)
    return h,d*a+r

def signature(x,anchor,ds):
    return {'m':x,'anchor':anchor,'wave_slot':list(divmod(x,anchor)),
            'coordinates':[[d,*divmod(x,d)] for d in ds]}

def main():
    seal=check()
    ds=(2,3,4,5,7,9,11,13,17,19,23,25,27,49,121,125,243)
    anchors=(6,120,210,720,2310,510510)
    digest=sha256();checks=0;long_hits=0;multiples=0;shear_steps=0
    for n in (10,128,256):
        L=n*n;U=L+2*n
        for anchor in anchors:
            for x in range(L+1,U+1):
                row=signature(x,anchor,ds);t,r=row['wave_slot']
                assert t*anchor+r==x
                digest.update(json.dumps(row,separators=(',',':')).encode()+b'\n')
                for d,q,v in row['coordinates']:
                    assert 0<=v<d and d*q+v==x
                    for delta in (1,anchor,-anchor,2*n+1):
                        assert shift((q,v),d,delta)==divmod(x+delta,d);shear_steps+=1
                    for p in (5,7,11):
                        big,rr=lift((q,v),d,p)
                        assert (big,rr)==divmod(x,p*d)
                        assert (rr==0)==(v==0 and q%p==0)
                        if p*d>2*n and not rr:long_hits+=1
                        multiples+=1
                    checks+=1
    controls=[signature(x,120,(3,5,7,11,13,21)) for x in (133,253)]
    cube=335507**3
    controls.append(signature(cube,2310,(4,11,335507,335507**2)))
    assert controls[0]['wave_slot'][1]==controls[1]['wave_slot'][1]==13
    head=json.loads((ROOT/'receipts/w3_legendre_flicker.json').read_bytes())
    for row in head['rows']:
        assert row['raw_owner_signed_sum']+row['beyond_width_positive_hits']-row['beyond_width_negative_hits']==sum(row['P2_lanes'])
    save('native_wheel_signature_grid.json',dict(seal=seal,evidence_class='POST_OPENING_COORDINATE_AUDIT',anchors=anchors,divisors=ds,physical_addresses_over_anchor_choices=checks//len(ds),coordinate_rows=checks,shear_checks=shear_steps,product_lifts=multiples,beyond_width_zero_remainders_across_test_projections=long_hits,grid_sha256=digest.hexdigest(),examples=controls,complete_expansion_shells=len(head['rows']),forecast_bytes_changed=0))
if __name__=='__main__':main()
