#!/usr/bin/env python3
"""Exact grouped run-start convolution and signed marker derivative.
All coefficients computed with integer packing, not run-pair enumeration.
"""
from run_renewal import *

def convolution(A,B):
    if not A or not B:return {}
    l=min(A);u=max(A);r=min(B);v=max(B)
    # Coefficients can have multiplicity; exact radix bound from total mass.
    bound=sum(A.values())*sum(B.values());bits=8*max(1,(bound.bit_length()+7)//8);w=bits//8
    a=bytearray(w*(u-l+1));b=bytearray(w*(v-r+1))
    for i,c in A.items():a[w*(i-l):w*(i-l+1)]=int(c).to_bytes(w,'little')
    for i,c in B.items():b[w*(i-r):w*(i-r+1)]=int(c).to_bytes(w,'little')
    prod=int.from_bytes(a,'little')*int.from_bytes(b,'little');data=prod.to_bytes(w*(u-l+v-r+1),'little')
    return {i+l+r:c for i in range(len(data)//w) if (c:=int.from_bytes(data[i*w:(i+1)*w],'little'))}

def marks(L):
    groups=defaultdict(Counter);start=defaultdict(Counter);end=defaultdict(Counter)
    for a,n in L:
        q,r=divmod(a,6);groups[r,n][q]+=1;start[r][q]+=1;end[r][q+n]+=1
    return groups,start,end

def compute(L,R,E0,E1):
    A,S,D=marks(L);B,T,F=marks(R);stats=defaultdict(Counter);calls=0
    for (r,m),X in A.items():
        for (s,n),Y in B.items():
            hist=convolution(X,Y);calls+=1
            for q,v in hist.items():
                E=6*q+r+s
                if E>E1 or E+6*(m+n-2)<E0:continue
                for t in range(m+n-1):
                    e=E+6*t
                    if E0<=e<=E1:
                        z=stats[e];z['active']+=v;z['ordered']+=v*max(0,min(m-1,t)-max(0,t-n+1)+1);z['born']+=v*(t==0);z['ending']+=v*(t==m+n-2)
    diff=Counter();dcalls=0
    for a,b,sign in [(S,T,1),(D,T,-1),(S,F,-1),(D,F,1)]:
        for r,X in a.items():
            for s,Y in b.items():
                for q,v in convolution(X,Y).items():
                    E=6*q+r+s
                    if E0<=E<=E1:diff[E]+=sign*v
                dcalls+=1
    return stats,diff,calls,dcalls

def main():
    rs=defaultdict(lambda:defaultdict(list));rows=defaultdict(list)
    for r in csv.DictReader((ROOT/'runs.csv').open()):rs[r['case']][r['arm']].append((int(r['start']),int(r['length'])))
    for r in csv.DictReader((ROOT/'targets.csv').open()):rows[r['case']].append(r)
    out=[];checks=0;dchecks=0
    for case,rr in rows.items():
        E0=int(rr[0]['E']);E1=int(rr[-1]['E']);S,D,c,d=compute(rs[case]['lower'],rs[case]['upper'],E0,E1);ref={int(r['E']):int(r['ordered']) for r in rr};nc=0
        for r in rr:
            E=int(r['E']);z=S[E]
            assert all(z[k]==int(r[j]) for k,j in [('ordered','ordered'),('active','active'),('born','births'),('ending','expiring')]);checks+=1
            if E-12>=E0:
                assert D[E]==ref[E]-2*ref[E-6]+ref[E-12];dchecks+=1;nc+=1
        out.append(dict(case=case,targets=len(rr),grouped_products=c,marker_products=d,second_difference_checks=nc))
    save('marker_audit.csv',out);print('grouped ledger checks',checks,'second differences',dchecks,'products',sum(x['grouped_products'] for x in out),sum(x['marker_products'] for x in out))
if __name__=='__main__':main()
