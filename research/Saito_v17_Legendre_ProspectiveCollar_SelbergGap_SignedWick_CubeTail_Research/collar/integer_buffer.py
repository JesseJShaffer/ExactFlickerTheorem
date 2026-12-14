"""Close the integer buffer transition between adjacent sampled powers of two."""
from fractions import Fraction
import json
from pathlib import Path
from receiver import BASE,solve,validate
def main():
    out={}
    keys={}
    for p in (BASE/'witnesses').glob('*_BUF_*.json'):
        r=json.loads(p.read_bytes())['receipt']
        if 'minimum' in r:keys.setdefault((r['N'],r['W']),{})[r['parameter']]=Fraction(r['minimum'])
    d=BASE/'buffer_witnesses';d.mkdir(exist_ok=True)
    for (n,w),grid in sorted(keys.items()):
        zero=min((k for k,t in grid.items() if t==0),default=None)
        pos=max((k for k,t in grid.items() if t>0),default=0)
        assert zero is None or zero>pos
        saved=[]
        if zero is not None:
            while zero-pos>1:
                mid=(zero+pos)//2
                p=d/f'{n}_{w}_{mid}.json'
                if p.exists():c=json.loads(p.read_bytes())
                else:
                    r,cert=solve(n,w,'BUF',mid,60)
                    if cert is None:break
                    c={'receipt':r,**cert};p.write_text(json.dumps(c,sort_keys=True,separators=(',',':'))+'\n')
                t=Fraction(c['receipt']['minimum'])
                assert validate(n,w,'BUF',mid,c)
                saved.append([mid,str(t)])
                if t==0:zero=mid
                else:pos=mid
        out[f'{n}/{w}']=dict(largest_positive_parameter_verified=pos,first_known_zero=zero,
            first_zero_exact_on_positive_integer_grid=zero is not None and zero-pos==1,
            new_tests=saved)
    (BASE/'buffer_critical.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
if __name__=='__main__':main()
