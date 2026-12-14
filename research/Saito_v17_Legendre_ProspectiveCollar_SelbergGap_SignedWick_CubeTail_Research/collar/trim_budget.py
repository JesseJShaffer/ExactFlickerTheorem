from post_budget import *
from verify import factor
def run():
    n,w=16384,6;f=BASE/f'post/{n}_{w}_OMEGA3_0.json'
    if f.exists():return
    src=f'{n}_{w}_OMEGA3_0.json';z=json.loads((BASE/'witnesses'/src).read_text());law={int(k):Fraction(t) for k,t in z['x'].items()};bl,bh=Bint(n,w)
    inner=sum(v*logprice(n,k)[0] for k,v in law.items())
    trimmed=[s for s in law if s<0 and len(factor(-s,n))>=3]
    lower=sum(v*logprice(n,s)[1] for s,v in law.items() if s not in set(trimmed))
    if inner>bh and lower<bl:
        f.write_text(json.dumps({'N':n,'W':w,'universe':'OMEGA3','parameter':0,'lower':'0','upper':'0','evidence_class':'RETROSPECTIVE_CONTROL','trim_incidence_law':src},separators=(',',':'))+'\n')
if __name__=='__main__':seal();run()
