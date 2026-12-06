"""Second product proof using the source valuations and frozen slice counts."""
from pathlib import Path
from hashlib import sha256
import json
from predict import balanced
HERE=Path(__file__).resolve().parent
def main():
    raw=(HERE/'prospective.json').read_bytes();rows=[]
    for row in json.loads(raw)['rows']:
        n=row['n'];L=n*n;U=L+2*n
        known=balanced(int(p)**e for p,e in row['known_source_valuations'].items())
        residual,rem=divmod(balanced(range(L+1,U+1)),known)
        assert rem==0
        slices=row['slice_counts'];mixed=sum(slices)
        H=residual*balanced(d**x for d,x in enumerate(slices,start=2))
        assert U**(2*n)<(L+1)**(2*n+1)
        lo=0;hi=2*n
        while lo<hi:
            m=(lo+hi)//2
            if U**m>=H:hi=m
            else:lo=m+1
        t=lo
        assert (L+1)**t<=H<=U**t and [t-mixed]*2==row['count_interval_exact_product']
        rows.append({'n':n,'mixed':mixed,'nonsmooth_addresses':t,'target_count':t-mixed,
                     'physical_nonsmooth_product_sha256':sha256(H.to_bytes((H.bit_length()+7)//8,'big')).hexdigest()})
    (HERE/'product_check.json').write_text(json.dumps({'evidence_class':'CERTIFIED_FINITE','forecast_sha256':sha256(raw).hexdigest(),'rows':rows},sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
