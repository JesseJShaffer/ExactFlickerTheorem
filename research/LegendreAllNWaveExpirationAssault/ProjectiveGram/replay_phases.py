"""Direct projective chart and two-dimensional first-owner transpose."""
from collections import defaultdict
from itertools import combinations
from replay_fano import Counter,Q,src,HERE,isqrt,json
import sys
sys.path.insert(0,str(HERE.parent/'NormExchange'))
import replay_exchange as ex
from replay_powers import frozen,pulse,towers


def frame(p):
    w=[(p+1)*int(z==0)-1+(p+1)*int(z==p)-1 for z in range(p+1)]
    assert sum(w)==0 and sum(u*u for u in w)==2*(p+1)*(p-1)
    return w


def full_grid(n):
    grid=src.cells.direct(n)
    bank=frozen(n)
    rows=[[],[],[]]
    for x,V in grid.items():
        k=src.SPLIT[x%12][0]
        cells=[(a,b) for a,b in V if Q(2*a*b,x).denominator==x]
        powers=towers(x,bank)
        sign=all(k in src.SPLIT[p%12] for p,_ in powers)
        assert len(cells)==int(sign)*2**(len(powers)-1)
        if cells:rows[k].append((x,cells,powers))
    return bank,rows


def phase(n,ops,samples):
    s=isqrt(n)
    bank,rows=full_grid(n)
    L=n*n
    for k,table in enumerate(rows):
        form=(1,3,-3)[k]
        live=[(x,C,S) for x,C,S in table if S[0][0]>s]
        F=sum(len(C) for x,C,S in live)
        direct=Q(0)
        via_lag=Q(0)
        totals=Counter()
        for p in bank:
            if p<=3 or p>n or k not in src.SPLIT[p%12]:continue
            early=p<=s
            if not early and p+1>2*F:continue
            v=ex.vectors(form,p)
            assert len(v)==1
            (a,b),=v
            w=frame(p)
            inverses={}
            H=G=D=V=product_count=0
            subset=[r for r in table if r[2][0][0]>=p] if early else live
            for x,C,S in subset:
                hit=pulse(p,x)
                V+=len(C)
                for A,B in C:
                    num=a*B-b*A
                    den=a*B+b*A
                    r=den%p
                    if r and r not in inverses:
                        inverses[r]=next(i for i in range(1,p) if pulse(p,i*r-1))
                    z=(num*inverses[r])%p if r else p
                    assert (z==p or z==0)==bool(hit) and (den%p or num%p)
                    G+=w[z]
                    ops["projective_cells"]+=1
                    if not hit:continue
                    assert not pulse(p,x+6) and pulse(p,x+6*p)
                    assert not any(pulse(q,x//p) for q in bank if q<=(p-1 if early else s))
                    d=b if z==0 else -b
                    X,Y=ex.product(form,A,B,a,-d)
                    c,e=X//ex.norm(form,a,b),Y//ex.norm(form,a,b)
                    assert ex.product(form,a,d,c,e)==(A,B) and abs(ex.norm(form,c,e))==x//p
                    assert Q(2*c*e,x//p).denominator==x//p
                    totals["first" if early else "dense"]+=1
                    if pulse(p,x//p):ops["repeat_kept"]+=1
                    if early and n==210 and "early" not in samples:
                        samples["early"]=dict(N=n,x=x,slot=x%30,wave=x//30,delta=x-L,form=form,
                            alpha=[a,d],beta=[c,e],cell=[A,B],p=p,u=x//p,direction=z)
                if hit:
                    H+=len(C)
                    D+=len(C)**2
            # Reconstruct the cofactor lattice in both orientations, including overlaps.
            for u in range(L//p+1,(L+2*n)//p+1):
                if any(pulse(q,u) for q in bank if q<=(p-1 if early else s)):continue
                x=p*u
                if k!=src.SPLIT[x%12][0]:continue
                for c,d in ex.vectors(form,u):
                    for h in (-1,1):
                        A,B=ex.reduce(form,*ex.product(form,a,b,c,h*d),ops)
                        if Q(2*A*B,x).denominator==x:product_count+=1
                        else:assert pulse(p,u)
            assert product_count==H
            assert G==(p+1)*H-2*V
            ops["columns"]+=1
            if not early:direct+=Q((p+1)*(H*H-D),2*F)
        for (x,C,S),(y,D,T) in combinations(live,2):
            assert y>x
            g=x//Q(x,y).numerator
            common={p for p,_ in S}&{p for p,_ in T}
            assert (common==set() and g==1) or (common=={g} and s<g<=n)
            ops["distinct_pairs"]+=1
            if g==1:continue
            step=4 if k==0 else 12
            u,v=x//g,y//g
            assert 0<(y-x)<2*n and pulse(g*step,y-x)
            assert Q(u,v).denominator==v and (v-u)%step==0
            ops["shared_pairs"]+=1
            if g+1>2*F:continue
            via_lag+=Q((g+1)*len(C)*len(D),F)
            ops["dense_pairs"]+=1
            key="lag_"+str(form)
            if key not in samples:
                samples[key]=dict(N=n,p=g,u=u,v=v,F=F,x=x,y=y,slots=[divmod(x,30),divmod(y,30)],
                    f_x=len(C),f_y=len(D),period=step,lag=(v-u)//step)
        assert direct==via_lag
        ops.update(totals)


def tiles(n,width):
    assert n*n%width==0 and (2*n)%width==0
    index=full_grid(n)[1][0]
    tile=[]
    for lo in range(n*n,n*n+2*n,width):
        rows=[(x,len(C)) for x,C,S in index if lo<x<=lo+width]
        count=sum(w for x,w in rows)
        H=sum(w for x,w in rows if pulse(5,x))
        assert sum(pulse(5,x) for x in range(lo+1,lo+width+1))==width//5
        tile.append(dict(start=lo,F=count,H=H,centered_times_three=3*H-count))
    return dict(N=n,W=width,tiles=tile,whole=sum(t["centered_times_three"] for t in tile))


def main():
    ops=Counter()
    example={}
    for n in [*range(30,126),210,511,1024,2310]:phase(n,ops,example)
    crossings=[tiles(n,w) for n,w in ((30,30),(60,30),(210,210),(720,720),(900,900))]
    assert crossings[0]["whole"]==0 and crossings[1]["whole"]==-6 and crossings[3]["whole"]==16
    return dict(all_checks_ok=True,native_operator_receipts=ops,examples=example,tiles=crossings,
        read="Positive coordinate inversion and signed projective split. Complete physical blocks are right-closed. At a shared endpoint divisible by 6 both conventions omit the same address.")
if __name__=="__main__":
    assert __debug__
    print(json.dumps(main(),sort_keys=True,separators=(",",":")))
