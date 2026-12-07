"""Full physical lower, interior, upper carrier and 14-species census at the 1586 upper witness."""
import gzip,json
from collections import Counter
from math import prod,gcd
from pathlib import Path
from order import make_prime_certificates,verify_prime_certificates,prime_factors,rsc
ROOT=Path(__file__).resolve().parents[1]
NAMES=['Unit','P-A','P-B','SQ-A','SQ-B','SQ/SQ','C-A','SQ-A/C-A','SQ-B/C-A','C/C','P/SQ','P/C','SQ/C','P/SQ/C']
def run():
    d=json.loads((ROOT/'receipts/w4_cover.json').read_text())['prior_upper'];x=d['first_gap_start_upper'];y=d['certified_right_endpoint']
    W=223092870;fs=prime_factors(range(x,y+1))
    cert=make_prime_certificates({q for a in fs.values() for q in a});valid=verify_prime_certificates(cert); rows=[];bins=[Counter(),Counter()]
    for n,f in sorted(fs.items()):
        assert set(f)<=valid and prod(f)==n
        assert (len(f)==1)==(n==x or n==y)
        c=Counter(f);ex=list(c.values());k=ex.count(1);j=sum(e%2==0 for e in ex);ell=sum(e>=3 and e%2==1 for e in ex);ss=sum(e>=5 and e%2==1 for e in ex)
        R=prod(q for q,e in c.items() if e==1);C=prod(q for q,e in c.items() if e%2 and e>=3)
        sq=prod(q**((e-(3 if e>=3 and e%2 else e%2))//2) for q,e in c.items())
        A,T=R*C,sq*C
        assert A*T*T==n and gcd(A,T)==C
        q=min(f);t,r=divmod(n,W);u,rem=divmod(n,q);s=rsc(f)
        assert s in NAMES and t*W+r==q*u+rem==n
        rows.append([n-x,t,r,q,u,rem,max(f),k,j,ell,ss,R,sq,C,A,T,NAMES.index(s),f])
        if x<n<y:bins[n%2][s]+=1
    assert dict(bins[1])==d['exact_species_counts']
    obj=dict(left=x,right=y,anchor=W,columns='offset t_wave r_slot LPF u_cof rem GPF k j0 ell shared R S C A_sq T species_index factors'.split(),
        species=NAMES,interior_even=[bins[0][n] for n in NAMES],interior_odd=[bins[1][n] for n in NAMES],
        full_rows=rows,order_certificates=cert)
    with (ROOT/'receipts/w4_upper_species.json.gz').open('wb') as fd,gzip.GzipFile(fileobj=fd,filename='',mtime=0,mode='wb') as z:z.write((json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n').encode())
if __name__=='__main__':run()
