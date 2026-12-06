"""Independently price folded caps using only forced cofactor counts, without target labels."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json,sys
from model import HERE
from logs import log_interval,SCALE
from verify_case import bracket
sys.path.insert(0,str(HERE.parent/'wick'))
from shell_source import shell
def case(n):
    s=shell(n);K=s['slice_counts'];L=n*n;Q=2*n
    def ln(p):
        a,b=log_interval(p);return F(a,SCALE),F(b,SCALE)
    def ceil(x):return -((-x.numerator)//x.denominator)
    costlo=costhi=F(0)
    for p,w in s['known_source_valuations'].items():
        lo,hi=ln(int(p));costlo+=lo*w;costhi+=hi*w
    ll,lh=ln(L);B=(Q*ll-costhi,Q*lh-costlo);k=n.bit_length()-1
    caps=[];total=F(0);used=F(0);bandcounts=[]
    for j in range(1,k):
        a=1<<j;b=n if j==k-1 else 2*a-1
        # A fine harmonic enclosure keeps denominator sizes independent of N.
        Z=1<<110;hl=hu=0;cl=ch=F(0)
        for d in range(a,b+1):
            h=F(Q,d)*Z;hl+=h.numerator//h.denominator;hu+=ceil(h)
            dl,dh=ln(d);cl+=K[d-2]*(ll-dh);ch+=K[d-2]*(lh-dl)
        caps.append((cl*Z/hu,ch*Z/hl));used+=ch;total+=F(hu,Z)
        bandcounts.append(sum(K[a-2:b-1]))
    clo,chi=max(c[0]for c in caps),max(c[1]for c in caps)
    return {'N':n,'Ctheta_ticks':bracket(clo,chi),'mixed_counts_by_band':bandcounts,
            'uniform_lower':ceil((B[0]-chi*total)/lh),'separate_band_lower':ceil((B[0]-used)/lh)}
def main():
    p=HERE.parent/'wick/prospective.json';pred=json.loads(p.read_bytes())
    rows=[case(1<<k)for k in range(5,16)]
    for m in pred['source_only_dyadic']:
        n=m['n'];row=next(r for r in rows if r['N']==n)
        assert row['separate_band_lower']==m['count_interval_exact_product'][0]
    (HERE/'source_caps.json').write_text(json.dumps({'evidence_class':'CERTIFIED_FINITE','target_label_queries':0,'rows':rows,'wick_seal':sha256(p.read_bytes()).hexdigest()},sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
