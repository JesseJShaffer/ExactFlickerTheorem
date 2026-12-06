"""Verify universal raw-period upper majorants for the weighted known log charge."""
import argparse,hashlib,json,sys
from functools import cache
from fractions import Fraction as F
from pathlib import Path
from zipfile import ZipFile
from math import gcd,isqrt
from selberg_audit import SCALE,SHOW,PIN,divup,primes,fitted,logint,require,rational
HERE=Path(__file__).resolve().parent
R=1<<32
@cache
def profiles(n):
    # Only the head is used. The universal head-part domain is [1,U].
    # No tests for occurrence or primality at an address of the target interval.
    U=n*(n+2);Q=2*n;ps=primes(n)
    def generate(h,ds,i):
        yield h,ds
        for j in range(i,len(ps)):
            p=ps[j];v=h*p;power=p;expanded=list(ds)
            if v>U:break
            while v<=U:
                expanded.extend(t*power for t in ds if t*power<=Q)
                yield from generate(v,tuple(expanded),j+1)
                v*=p;power*=p
    return list(generate(1,(1,),0))
def run(fore,cert):
    rows=[]
    for q in cert:
        n,w,z=q['N'],q['base'],q['z'];L=n*n;U=L+2*n;Q=2*n
        cut,div=q['head_cut']
        require(0<=cut<div and div>0,'model uses only a coarse fraction of L')
        # If the cofactor has a prime >N then h<=N since (N+1)^2>U.
        # Otherwise h=m>L. Removing N<h<=cut*L/div leaves every physical case.
        law={int(k):int(a)for k,a in q['dual_numerators'].items()}
        require(all(1<=d<=Q for d in law),'support')
        ps=primes(n)
        require(all(d not in set(primes(Q))-set(ps) for d in law),'inert singleton')
        den,wt=fitted(z,w);nn=den**2
        # Each mixed or smooth physical address has the same row pattern on these
        # divisors as its exact head factor h. Its weighted head log is W(h) log h.
        # Find and correct every outward-rounded dual violation on all head factors.
        worst=0;moves=0;source=0;dset=[(h,ds) for h,ds in profiles(n) if h<=n or h>cut*L//div]
        # A feasible rational adversary supplies the converse bound for this same
        # universal relaxation. Its positive masses are proposal-independent here.
        pd=int(q['primal']['den']);pm={int(h):int(v)for h,v in q['primal']['numerators'].items()}
        require(pd>0 and min(pm.values())>0,'primal nonnegativity')
        mark={};used=set();primal_cost_low=0
        for h,ds in dset:
            v=sum(wt.get(d,0)for d in ds if d<=z)if gcd(h,w)==1 else 0
            if h in pm:
                used.add(h)
                for d in ds:mark[d]=mark.get(d,0)+pm[h]
                primal_cost_low+=pm[h]*v*v*logint(h)[0]
            lhs=sum(law.get(d,0)for d in ds)
            rate=v*v*logint(h)[1]*R - lhs*SCALE*nn
            if rate>0:moves+=1
            if rate>worst:worst=rate;source=h
        slack=divup(worst,SCALE*nn);law[1]=law.get(1,0)+slack
        require(SCALE*nn*slack>=worst,'rounded universal envelope')
        H=rational(fore[n,w]['H']);M=rational(fore[n,w]['M'])
        Kmax=F(sum(a*(U//d-L//d) for d,a in law.items()),R)
        Bmin=M*F(logint(L)[0],SCALE)-Kmax
        nonhead=set(primes(Q))-set(ps)
        require(used==pm.keys() and all(mark.get(d,0)==pd*(U//d-L//d)for d in range(1,Q+1)if d not in nonhead),'primal equality')
        upper_for_opt=M*F(logint(L)[1],SCALE)-F(primal_cost_low,pd*nn*SCALE)
        require(Bmin<=upper_for_opt,'duality direction')
        x=Bmin*SHOW/H;y=upper_for_opt*SHOW/H
        if cut==0:require(y<SHOW,'uncut small-grid relaxation')
        if (cut,div)==(1,2):require(x>SHOW,'half-shell size cut exceeds one')
        if (cut,div)==(15,16):require(x*2>3*SHOW,'fifteen-sixteenths cut exceeds 1.5')
        rows.append(dict(N=n,base=w,head_cut=[cut,div],universal_head_parts=len(dset),nonzero_dual_rows=len([i for i in law.values()if i]),
              primal_atom_count=len(pm),relaxation_optimum_upper_ticks=divup(y.numerator,y.denominator),normalization_repair_ticks=slack,positive_roundoff_violations=moves,
              maximal_violation_head_part=source,largest_period=max(d for d in law if law[d]),
              K_upper_exact=[Kmax.numerator,Kmax.denominator],B_safe_over_H_lower_ticks=x.numerator//x.denominator))
    return dict(scale=SHOW,dual_denominator=R,phase='retrospective independent certificate',rows=rows)
def main():
    p=argparse.ArgumentParser();p.add_argument('archive',type=Path);p.add_argument('output',type=Path);a=p.parse_args()
    require(hashlib.sha256(a.archive.read_bytes()).hexdigest()==PIN,'archive fingerprint')
    with ZipFile(a.archive)as z:
        name=next(n for n in z.namelist()if n.endswith('/selberg/prospective.json'))
        rows=json.loads(z.read(name))['rows'];fore={(q['N'],q['W']):q for q in rows}
    cert=json.loads((HERE/'selberg_duals.dat').read_text())
    result=run(fore,cert)
    a.output.write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
if __name__=='__main__':main()
