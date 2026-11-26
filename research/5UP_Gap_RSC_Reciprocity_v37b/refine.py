#!/usr/bin/env python3
"""v37b: ordered canonical RSC prefix interval and lattice envelopes.
No final cofactor product enumeration in producer; exact counts from smaller PA prefix.
Apply only to v37 unresolved fifth-root lags, preserving receipt chronology.
"""
from hull_newton import *

def rows_for(G,l,h,r,k):
    x,S=G.clear(l,h,r,k);out=[]
    for m,last,first,es,word in G.prefixes(k):
        e=es[-1];lo=max(last+1,root((l+m-1)//m-1,e)+1);hi=root(h//m,e)
        if hi<lo:continue
        u=r*pow(m%12,-1,12)%12;rails=RAILS if e%2==0 and u==1 else () if e%2==0 else (u,)
        # Canonical prefix RSC; final q distinct, no cross-source reassignment.
        R=math.prod(p for p,v in zip(word,es) if v==1);C=math.prod(p for p,v in zip(word,es) if v>=3 and v%2);S0=math.prod(p**(v//2-int(v>=3 and v%2)) for p,v in zip(word,es));assert R*S0*S0*C**3==m
        for qr in rails:
            a=lo+(qr-lo)%12;b=hi-(hi-qr)%12
            if a>b:continue
            arr=G.qrail_list[qr];c=bisect.bisect_right(arr,hi)-bisect.bisect_left(arr,lo)
            if c:out.append((m,e,a,b,c,qr,word,es,R,S0,C))
    return set(map(int,S)),out

def project_prefix(rec,T):
    S,rows=rec;U=S&T;cap0=cap1=cap2=0
    if not U:return 0,0,0,0
    for m,e,a,b,c,qr,word,es,R,S0,C in rows:
        l,h=m*a**e,m*b**e
        V=[x for x in U if l<=x<=h];cap0+=min(c,len(V))
        # Necessary modulus from entire prefix, not individual q primality.
        V=[x for x in V if x%m==0];cap1+=min(c,len(V))
        # Root envelope: integer e-th power and compatible source rail.
        # This can become exact placement when the reciprocal interval has one q.
        V=[x for x in V if (q:=root(x//m,e))**e==x//m and q%12==qr]
        cap2+=min(c,len(V))
    n=len(U);return max(0,n-cap0),max(0,n-cap1),max(0,n-cap2),n

def main():
    B=math.factorial(12)+5760;G=Grid(B,5);R={};checks=Counter();out=[]
    base={int(t['E']):t for t in load('targets.csv')};hs=load('hull_targets.csv');bad=[t for t in hs if int(t['k5_pseudo'])==0];print('unresolved k5',len(bad),flush=True)
    for r in load('receipts.csv'):
        k=int(r['k']);key=int(r['block']),int(r['rail']);l=key[0]*1440;h=min((key[0]+1)*1440-1,B);s,rows=rows_for(G,l,h,key[1],k)
        assert len(s)-sum(x[4] for x in rows)==int(r['PA']);assert sum(x[4] for x in rows)==int(r['K'])+int(r['N']);R[key,k]=(int(r['first_E']),(s,rows));checks['prefix_rows']+=len(rows)
        checks['singleton_root_intervals']+=sum(x[2]==x[3] for x in rows)
    for t in bad:
        E=int(t['E']);b=base[E];A=np.flatnonzero(G.bits[720:int(b['U'])])+720;D=A[np.isin(A%12,RAILS)&np.isin((E-A)%12,RAILS)];T=groups(E,D,1440);row={'E':E,'family':t['family'],'actual':int(t['W'])}
        for k in (5,4,3):
            f=np.zeros(3,dtype=np.int64);truth=0
            for key,bs in T.items():
                if (key,k) not in R or R[key,k][0]>E:continue
                rec=R[key,k][1];vals=project_prefix(rec,bs);f+=vals[:3]
                # Independent audit after bound; actual PA within this receipt only.
                truth+=sum(len(fs)==1 and fs[0][1]==1 for fs in (factor(x,G.P) for x in bs&rec[0]));checks['cell_checks']+=1
            assert f[0]<=f[1]<=f[2]<=truth<=row['actual'];row.update({f'k{k}_v37':int(t[f'k{k}_pseudo']),f'k{k}_prefix_hull':int(f[0]),f'k{k}_prefix_lattice':int(f[1]),f'k{k}_root_control':int(f[2]),f'k{k}_receipt_actual':truth})
        out.append(row)
    write('refined_targets.csv',out);print(checks,flush=True)
    for k in (5,4,3):print(k,{m:sum(t[f'k{k}_{m}']>0 for t in out) for m in ('v37','prefix_hull','prefix_lattice','root_control')},flush=True)
    (ROOT/'refine_audit.json').write_text(json.dumps(checks,indent=2))
if __name__=='__main__':main()
