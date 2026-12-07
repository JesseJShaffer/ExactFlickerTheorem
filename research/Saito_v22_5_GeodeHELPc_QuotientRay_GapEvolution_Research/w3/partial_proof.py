"""Recursive Pocklington n-1 certificates, exact interior composite witnesses and species status."""
from collections import Counter
from math import gcd,isqrt,prod
from certify import rsc,NAMES
from corridors import primes
SMALL=primes(20000)
class Incomplete(Exception):pass
def classify(n):
    fs=[]
    for q in SMALL:
        if n==1:break
        if q*q>n:fs.append(n);n=1;break
        while n%q==0:fs.append(q);n//=q
    return fs,n
def construct(item):
    from sympy import isprime
    width,p,delta,k,off1,off2=item;q=p+width
    nodes={};bad=set()
    def node(n,deep=False):
        if n==2 or n in nodes:return True
        if (n,deep) in bad or n<2 or not isprime(n):return False
        fs,rest=classify(n-1)
        if rest>1 and isprime(rest):fs.append(rest)
        if deep and rest>1 and not isprime(rest):
            import subprocess
            raw=subprocess.run(['timeout','--kill-after=1s','1s','factor',str(rest)],capture_output=True)
            if raw.returncode==0:
                new=list(map(int,raw.stdout.split(b':',1)[1].split()))
                if prod(new)==rest and all(isprime(f) for f in new):fs+=new
        powers=Counter(fs)
        fact=[];ws=[];F=1
        for a,e in sorted(powers.items(),reverse=True):
            if not node(a,deep):continue
            for w in range(2,300):
                if pow(w,n-1,n)==1 and gcd(n,pow(w,(n-1)//a,n)-1)==1:break
            else:continue
            fact.append([a,e]);ws.append(w);F*=a**e
            if F>isqrt(n):break
        if F<=isqrt(n):bad.add((n,deep));return False
        nodes[n]=[fact,ws];return True
    if not node(p,True) or not node(q,True):raise Incomplete
    interior=[];counts=dict.fromkeys(NAMES,0);unknown=0
    for n in range(p+2,q,2):
        fs,rest=classify(n)
        if fs:proof=['factor',fs[0]]
        else:
            for a in range(2,80):
                if pow(a,n-1,n)!=1:break
            else:raise Incomplete
            proof=['Fermat',a]
        complete=not(rest>1 and not node(rest))
        if complete:
            if rest>1:fs.append(rest)
            complete=all(node(x) for x in set(fs))
        lab=None
        if complete:
            lab=rsc(fs);counts[lab]+=1
        else:unknown+=1
        interior.append([proof,fs if complete else [],lab])
    data=dict(delta=delta,k=k,p=p,q=q,offsets=[off1,off2],gap=width,
              n_minus_one={str(k):v for k,v in sorted(nodes.items())},odd_interior=interior,
              known_odd_species=counts,unknown_species_count=unknown,fully_classified_14_species=unknown==0)
    verify(data);return data
def verify(d):
    valid={2}
    for n,(fs,ws) in sorted((int(k),v) for k,v in d['n_minus_one'].items()):
        assert len(fs)==len(ws)==len({a for a,e in fs})
        F=prod(a**e for a,e in fs)
        assert F>isqrt(n) and (n-1)%F==0
        for (a,e),w in zip(fs,ws):
            assert a in valid and e>0 and 1<w<n and pow(w,n-1,n)==1 and gcd(pow(w,(n-1)//a,n)-1,n)==1
        valid.add(n)
    p,q=d['p'],d['q'];assert {p,q}<=valid and q-p==d['gap'] and d['gap']>0 and (p+q)%2==0
    counts=dict.fromkeys(NAMES,0);unknown=0
    assert len(d['odd_interior'])==(q-p)//2-1
    for n,(proof,fs,lab) in zip(range(p+2,q,2),d['odd_interior']):
        mode,w=proof
        assert (mode=='factor' and 1<w<n and n%w==0) or (mode=='Fermat' and 1<w<n and pow(w,n-1,n)!=1)
        if lab is None:assert fs==[];unknown+=1
        else:assert len(fs)>1 and prod(fs)==n and set(fs)<=valid and lab==rsc(fs);counts[lab]+=1
    assert counts==d['known_odd_species'] and unknown==d['unknown_species_count'] and (unknown==0)==d['fully_classified_14_species']
