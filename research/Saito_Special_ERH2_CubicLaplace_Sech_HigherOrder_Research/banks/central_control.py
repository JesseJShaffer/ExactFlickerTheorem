"""Direct central Dirichlet series with certified character-period Abel tail."""
from pathlib import Path
from fractions import Fraction as F
from math import prod,isqrt
from tempfile import TemporaryDirectory
import json,subprocess,sys
from bank_build import DS,primes_list
HERE=Path(__file__).resolve().parent
def run(out):
    req=[(d,{163:1024,427:128,643:32,1723:32,100003:16}.get(d,1))for d in DS]
    with TemporaryDirectory()as t:
        exe=Path(t)/'central';subprocess.run(['c++','-std=c++17','-O3',str(HERE/'central_control.cpp'),'-o',str(exe)],check=True)
        lines=subprocess.check_output([str(exe)],input=''.join(f'{d} {k}\n'for d,k in req),text=True).splitlines()
    S=1<<43;result=[]
    for (d,k),line in zip(req,lines,strict=True):
        factors=[p for p in primes_list(d) if d%p==0]
        assert d%4==3 and prod(factors)==d
        def ch(j):
            x=1
            for p in factors:
                v=pow(j%p,(p-1)//2,p);assert v in (0,1,p-1);x*=v if v<=1 else -1
            return x
        chars=[ch(j)for j in range(d)]
        partial=lo=hi=0
        for j in range(1,d+1):
            partial+=chars[j%d];lo=min(lo,partial);hi=max(hi,partial)
        assert partial==0
        l=h=0;X=k*d
        for n in range(1,X+1):
            c=chars[n%d]
            if c:
                z=isqrt(S*S//n)
                if c>0:l+=z;h+=z+1
                else:l-=z+1;h-=z
        # Since X is a period multiple, the incomplete future period sums stay between lo and hi.
        # Abel summation gives tail between lo/sqrt(X) and hi/sqrt(X).
        v=isqrt(S*S//X)+1
        l+=v*lo;h+=v*hi
        D,b,T,cl,chigh=map(int,line.split());assert (D,b,T)==(d,lo,hi)
        a,b,c,e=F(l,S),F(h,S),F(cl,1<<47),F(chigh,1<<47)
        assert a<=c<=e<=b and a>0
        charged=min(a,c)-(e-c)
        assert charged>0 and c-(e-c)>0
        result.append(dict(D=d,periods=k,X=X,period_excursion=[lo,hi],python_ticks_2p43=[l,h],native_ticks_2p47=[cl,chigh],
                           charged_positive_lower_ticks_1e9=(charged*10**9).__floor__(),Lhalf_enclosure_1e9=[(a*10**9).__floor__(),(b*10**9).__ceil__()]))
    out.write_text(json.dumps(dict(evidence_class='CERTIFIED_FINITE',method='direct periodic Dirichlet series at 1/2; separate from operator test',rows=result),sort_keys=True,indent=2)+'\n')
if __name__=='__main__':run(Path(sys.argv[1]) if len(sys.argv)>1 else HERE/'central_control.json')
