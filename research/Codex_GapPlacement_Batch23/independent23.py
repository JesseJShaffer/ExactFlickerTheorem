"""Check physical T1 and T4 clips by independent trial division or complete factorization."""
from collections import Counter
from fractions import Fraction
from math import factorial,gcd,isqrt,prod
import json
import subprocess
from native23 import HERE,build,receipt,source_path


def prime_list(n):
    return [p for p in range(2,n+1) if all(p%d for d in range(2,isqrt(p)+1))]

def check_shell(s,a,b,exe,stream):
    ps=prime_list(s);z=isqrt(s);anchors=(30,60,210,420,840,2310)
    out=subprocess.check_output([exe,str(s),str(a),str(b-a),stream]).decode()
    expected={};owners=[[0]*5 for _ in range(2)];tot=Counter()
    for i in range(a,b):
        n=s*s+1+2*i;lane=(n%4==3)
        hits=[p for p in ps if p*p<=n and n%p==0]
        if hits:
            owner=hits[0];co=n//owner;assert co%2==1 and co>=owner and owner*co==n
            neg=(owner%4==3);col=1+2*neg+(lane^neg)
        else:col=0
        owners[lane][col]+=1
        for A in anchors:
            t,r=divmod(n,A);assert A*t+r==n
            for j,h in enumerate((2,4,8)):
                bucket=expected.setdefault((A,lane,j,t),[0,0])
                if not hits or hits[0]>h*z:
                    bucket[0]+=1;bucket[1]+=len(hits)
                    if A==30:
                        tot[lane,j,'T']+=1;tot[lane,j,'Q']+=len(hits)
    lo=s*s+1+2*a;hi=s*s-1+2*b
    checked=0
    for line in out.splitlines():
        tag,*v=line.split()
        if tag=='O':
            l,*counts=map(int,v);assert counts==owners[l]
        elif tag=='B':
            l,j,T,Q=map(int,v);assert (T,Q)==(tot[l,j,'T'],tot[l,j,'Q'])
        else:
            A,l,j,c=map(int,v[:4]);observed={int(k):int(n) for k,n in (e.split(':') for e in v[4:])}
            actual=Counter()
            for t in range(lo//A,hi//A+1):
                T,Q=expected.get((A,l,j,t),(0,0));actual[max(0,Q-T)]+=1
            assert observed==actual and sum(actual.values())==c
            checked+=1
    assert checked==36
    return dict(S=s,odd_offsets=[a,b],chart_lane_screens=checked,owners=owners)

def check_wide():
    tab=json.loads((HERE/'widths23.json').read_text());out=[]
    for level in tab['levels']:
        n=level['n'];F=factorial(n)+8+24
        row=next(r for r in level['rows'] if r['rail']==8 and r['d']==24 and r['W']==840)
        a,b=row['clip'];pts=list(range(a,b+1,2));ns=pts+[F-x for x in pts]
        data=subprocess.check_output(['factor'],input=''.join(f'{v}\n' for v in ns).encode()).splitlines()
        owners={}
        for v,line in zip(ns,data,strict=True):
            x,fs=line.split(b':');fac=list(map(int,fs.split()))
            assert int(x)==v and prod(fac)==v
            owners[v]=fac[0] if len(fac)>1 else 0
        counts=[0]*8
        buckets={}
        for x in pts:
            y=F-x;l=owners[x];h=owners[y];L=not l;U=not h
            ix=(x//840,y//840,int(x%840>F%840),x%4,y%4)
            assert ix[1]==F//840-ix[0]-ix[2]
            vals=[1,L,U,L and not U,(not L) and not U,L and U,L and (not h or h>isqrt(F//2)),
                  h>isqrt(F//2) and (not l or l>29)]
            bk=buckets.setdefault(ix,[0]*8)
            for i,val in enumerate(vals):counts[i]+=val;bk[i]+=val
        actual={tuple(v[:5]):v[5] for v in row['ledger'] if v[5][0]}
        assert counts==row['sums'] and buckets==actual
        out.append(dict(n=n,F=F,checked_addresses=len(pts),sums=counts))
    return out

if __name__=='__main__':
    exe=build('legendre23');stream=source_path()
    receipt('independent23',dict(shells=[check_shell(*t,exe,stream) for t in
            ((10000,0,10000),(10000,117,7493),(12000,80,3260),(30000,1240,3480))],wide=check_wide()))
