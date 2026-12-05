"""Count the fourth-root square-branch correction over a whole shell from square axes."""
from argparse import ArgumentParser
from bisect import bisect_right
from fractions import Fraction
from math import isqrt
from pathlib import Path
import json
import sys

def prime_divisors(x, primes):
    for p in primes:
        if p*p>x:break
        if x%p==0:
            yield p
            while x%p==0:x//=p
    if x>1:yield x

def square_shell(n, sets, beta=Fraction(9,8)):
    l=n*n;u=l+2*n
    threshold=sets.floor_root(n**beta.numerator,beta.denominator)
    floorp=sets.floor_root(threshold,4)
    maxp=sets.floor_root(u**3,8)
    primes=sets.primes_to(max(maxp,isqrt(u)//max(1,floorp)+1))
    totals={}
    candidates=0
    grouped={}
    for p in primes[bisect_right(primes,floorp):bisect_right(primes,maxp)]:
        pp=p*p
        for t in range(l//pp+1,u//pp+1):
            candidates+=1
            for r in prime_divisors(t,primes):
                if r==p or r<=floorp:continue
                q=pp*r; j=t//r
                if j<2 or q<=threshold or p**4<=u//j or r**4<=u//j:continue
                assert l<j*q<=u and j*q==t*pp
                totals[j]=totals.get(j,0)+1
    for name,bank in sets.make_banks().items():
        grouped[name]=sum(bank(j)*v for j,v in totals.items())
    return {'N':n,'proper_square_axis_marks':sum(totals.values()),
            'nonempty_cofactors':len(totals),'square_multiple_pairs_examined':candidates,
            'integer_signed_marks_weight_denominator_20':grouped},totals

def independent_direct(n,sets,beta=Fraction(9,8)):
    l=n*n;u=l+2*n;T=sets.floor_root(n**beta.numerator,beta.denominator)
    c=sets.SetCounter.for_endpoint(u//2)
    totals={}
    for j in range(2,u//(T+1)+1):
        a=max(T,l//j)+1;b=u//j
        if a>b:continue
        h=sets.floor_root(b,4);v=bisect_right(c.primes,h)
        if v>=len(c.primes):continue
        prime_floor=c.primes[v]
        for p in c.primes[v:bisect_right(c.primes,isqrt(b//prime_floor))]:
            start=max(prime_floor,-(-a//(p*p)));end=b//(p*p)
            if start>end:continue
            cnt=c.progression(start,end,1,0,v)-int(start<=p<=end)
            if cnt:totals[j]=totals.get(j,0)+cnt
    return totals

def main():
    p=ArgumentParser()
    p.add_argument('--sets',type=Path,required=True)
    p.add_argument('--output',type=Path)
    p.add_argument('--N',action='append',type=int,help='Repeat for each input; the default replays the frozen benchmark.')
    p.add_argument('--beta',type=Fraction,default=Fraction(9,8))
    args=p.parse_args()
    if not 1 < args.beta < 2 or (args.N and min(args.N)<2):
        p.error('Require N >= 2 and 1 < beta < 2')
    sys.path.insert(0,str(args.sets.resolve()))
    import set_wave
    out=[]
    for n in args.N or (1000,4000,10000,14400,48925,100000,250000):
        row,marks=square_shell(n,set_wave,args.beta)
        assert independent_direct(n,set_wave,args.beta)==marks
        out.append(row)
        print(n,row['proper_square_axis_marks'],row['nonempty_cofactors'],flush=True)
    result={'beta':str(args.beta),'independent_check':'all per-j square counts agree in the m-first square-axis and j-first quotient representations','rows':out}
    if args.output:args.output.write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':main()
