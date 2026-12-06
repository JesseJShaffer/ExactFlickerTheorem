"""Second, unbinned K3(1) source and exact half-integer archimedean pricing."""
from pathlib import Path
from fractions import Fraction as F
from tempfile import TemporaryDirectory
import json,subprocess,sys
from prices import IV,HERE,raw,prime_bounds,pair
from bank_build import primes_list

def interval(x):return [pair(t)for t in x._mpi_]
def ticks(x):
    l,r=interval(x);return [(l*10**12).__floor__(),(r*10**12).__ceil__()]
def floor(x):
    a,b=interval(x); assert a.__floor__()==b.__floor__();return a.__floor__()
def run(out):
    S=1<<48;dy=1<<76
    anchors=[floor(IV.log(IV.mpf(i)/4096)*S) for i in range(4096,8192)]
    rows=[(d,d*d)for d in (1007,1307,1451,10007)]+[(10007,5000000)]
    def table(d):
        ps=[p for p in primes_list(d) if d%p==0]
        def c(r):
            s=1
            for p in ps:
                a=pow(r%p,(p-1)//2,p);s*=a if a in (0,1)else -1
            return str(1+s)
        return ''.join(c(r) for r in range(d))
    data=[str(floor(IV.log(2)*S)),' '.join(map(str,anchors)),str(len(rows))]
    data.extend(f'{d} {x} {table(d)}'for d,x in rows)
    with TemporaryDirectory()as t:
        exe=Path(t)/'direct';subprocess.run(['c++','-O3','-std=c++17',str(HERE/'direct.cpp'),'-o',str(exe)],check=True)
        lines=subprocess.check_output([str(exe)],input='\n'.join(data)+'\n',text=True).splitlines()
    # Apéry's positive-rate alternating series: zeta(3)=5/2 sum (-1)^(j-1)/(j^3 binom(2j,j)).
    from math import comb
    z=sum((F((-1)**(j-1),j**3*comb(2*j,j)) for j in range(1,85)),F(0))*F(5,2)
    nextterm=F(5,2*85**3*comb(170,85))
    def ivq(q): return IV.mpf(q.numerator)/q.denominator
    z3=IV.mpf([ivq(z).a,ivq(z+nextterm).b]);arch=2-IV.euler-2*IV.log(2) - (IV.pi**2/2-4) +(16-14*z3)/3
    res=[]
    for r in lines:
        d,x,events,l,h=map(int,r.split());ref=raw()['records'][f'{d},0,{x}'];assert events==ref['higher']+ref['pi']
        t=prime_bounds(d,0,x,'K3',1);assert max(F(l,dy),t[0])<=min(F(h,dy),t[1])
        p=IV.mpf([l,h])/dy
        rhs=IV.mpf(1024)/81+IV.log(d/(4*IV.pi**2))/2+arch-p
        single=ticks(IV.mpf(8)/3-rhs);pair_margin=ticks(IV.mpf(16)/3-rhs)
        # Charge the larger of the direct unbinned source width and the independent native bank width.
        debit=max(F(h-l,dy),t[3]-t[2])
        charged_single=(F(single[0])-10**12*debit).__floor__()
        charged_pair=(F(pair_margin[0])-10**12*debit).__floor__()
        assert min(charged_single,charged_pair)>0
        res.append(dict(D=d,X=x,prime_events=events,prefix_lower_2p76=l,prefix_upper_2p76=h,source_width_charged=str(debit),charged_single_lower_ticks_1e12=charged_single,charged_pair_lower_ticks_1e12=charged_pair,single_margin_ticks_1e12=single,pair_margin_ticks_1e12=pair_margin))
    out.write_text(json.dumps(dict(evidence_class='CERTIFIED_FINITE',K3a=1,rows=res),sort_keys=True,indent=2)+'\n')
if __name__=='__main__':run(Path(sys.argv[1])if len(sys.argv)>1 else HERE/'direct.json')
