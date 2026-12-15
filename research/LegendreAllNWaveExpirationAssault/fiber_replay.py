"""Owner self-column Gram, with diagonal and off-diagonal parts on that same column."""
from collections import Counter,defaultdict
from math import isqrt,prod
from transfer_replay import collect,price,K,physical_area


def run(frozen,pulse,registers):
    S=K*100000000
    runs=[]
    for N in (2310,60060,510510):
        X=N*N
        L=N//3
        H=2*N-L
        volume=S*H*L
        bank=frozen(N)
        pool=defaultdict(list)
        for x,p,f in collect(N,bank,pulse):
            if p<=1 or p==x or min(f)<=2:
                continue
            k,sq,_,cb,_,_,_=registers(f)
            if sq or cb:
                continue
            j=x//p
            assert x==prod(f) and k==len(f)
            h=min(x-X,L)-max(x-X-H,0)
            w=h*price(p)
            pool[j].append((p,h,69314718*w,69314719*(w+h),k,min(f)))
        def box(v):
            return [1000000*v[0]//volume,-((-1000000*v[1])//volume)]
        def root(a):
            t=isqrt(a)
            return t+(t*t<a)
        def intervals(tot,head):
            return box([tot[head,i] for i in (0,1)])
        for z in (2,4,16,256):
            head=[p for p in bank if p<=z]
            grid=[(j,physical_area(X,H,L,j)*S) for j in range(2,1+(N+2)//2)
                  if all(not pulse(p,j) for p in head)]
            for D in (2,16,256):
                if D>N:
                    continue
                J=(N+2)//D
                t=Counter()
                ranks=defaultdict(Counter)
                trace={}
                for j,g in grid:
                    if j>J:
                        break
                    assert g>0
                    t['G']+=g
                    rows=[e for e in pool[j] if e[0]>N*D and e[1]]
                    if not rows:
                        t['empty']+=g
                        t['lo']+=g
                        t['hi']+=g
                        for i in (0,1):
                            t['signed',i]-=g
                        continue
                    p,h,l,u,k,q=rows[0]
                    assert q>z and all(c[4]==k and c[5]==q for c in rows)
                    count=len(rows)
                    r=ranks[k]
                    r['hits']+=count
                    r['col']+=1
                    r['G']+=g
                    t['col']+=1
                    t['single']+=int(count==1)
                    vals=[sum(e[i] for e in rows) for i in (2,3)]
                    low,high=[v-g for v in vals]
                    sqmin=0 if low<=0<=high else min(low*low,high*high)
                    sqmax=max(low*low,high*high)
                    t['lo']+=sqmin//g
                    t['hi']+=-((-sqmax)//g)
                    if high>0 and count>=2 and not trace and k>=3:
                        trace=dict(j=j,q=q,k=k,p=p,x=j*p,wave=j*p//30,slot=j*p%30,
                                   rem=0,h=h,other_p=rows[-1][0],hits=count,grid=g,
                                   lo=low,hi=high)
                    if count<=40:
                        check=sum(a[2]*b[2] for a in rows for b in rows if a[0]!=b[0])
                        assert check==vals[0]*vals[0]-sum(a[2]*a[2] for a in rows)
                    for i,v in enumerate(vals):
                        delta=v-g
                        diag=sum(e[2+i]*e[2+i] for e in rows)
                        pair=v*v-diag
                        assert 0<=pair and pair+diag-2*v*g+g*g==delta*delta
                        for book in (t,r):
                            book['positive',i]+=max(delta,0)
                            book['signed',i]+=delta
                            book['off',i]+=v
                            book['diag',i]+=(diag+i*(g-1))//g
                            book['pair',i]+=(pair+i*(g-1))//g
                            if delta>0:
                                book['poscol',i]+=1
                                book['singlepos',i]+=int(count==1)
                                prev=book['minhit',i]
                                book['minhit',i]=min(prev or count,count)
                assert max(t['signed',0]*t['signed',0],t['signed',1]*t['signed',1])<=t['G']*t['hi']
                assert t['hi']>=t['lo']
                mass=t['G']
                def summary(b):
                    return dict(positive=intervals(b,'positive'),signed=intervals(b,'signed'),
                              cols=b['col'],pos=[b['poscol',i] for i in (0,1)],
                              single=[b['singlepos',i] for i in (0,1)],
                              minhit=[b['minhit',i] for i in (0,1)])
                runs.append(dict(N=N,z=z,D=D,J=J,grid=box([mass,mass]),whole=summary(t),
                  diag=intervals(t,'diag'),pair=intervals(t,'pair'),empty=box([t['empty']]*2),
                  off=intervals(t,'off'),energy=box([t['lo'],t['hi']]),
                  cs_upper=-((-1000000*root(mass*t['hi']))//volume),
                  by_rank={k:summary(v) for k,v in sorted(ranks.items())},trace=trace))
    return dict(rows=runs,scope='Own-column weighted exterior price. OFF drops the physical grid, ON uses the signed value, positive part and centered Gram. Millionths of held volume, rounded outward. Unoccupied grid credit is in whole, outside nonempty rank subtotals.')
