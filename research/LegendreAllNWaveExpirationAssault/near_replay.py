"""Compare a shared quotient cutoff with the #088 external-owner cutoff on the same shifts."""
from collections import Counter
from transfer_replay import collect,price,K,physical_area


def run(frozen,pulse,registers):
    results=[]
    for N in (210,2310,10000,60060,120120,510510):
        X=N*N
        L=N//3
        H=2*N-L
        S=K*100000000
        V=S*H*L
        bank=frozen(N)
        owners=[]
        for x,p,f in collect(N,bank,pulse):
            if p<=1 or p==x or min(f)<=2:
                continue
            k,sq,_,cb,_,_,_=registers(f)
            a=x-X
            h=min(a,L)-max(a-H,0)
            j=x//p
            assert p>N and 2<=j<=N and h>=0 and p*j==x
            w=h*price(p)
            owners.append((p,j,min(f),0 if sq or cb else k,69314718*w,69314719*(w+h)))
        for z in (2,4,16,256):
            if z>N:
                continue
            head=[p for p in bank if p<=z]
            grid=[0,0]
            for j in range(2,N+1):
                g=physical_area(X,H,L,j) if all(not pulse(p,j) for p in head) else 0
                grid.append(grid[-1]+S*g)
            outer=[t for t in owners if t[2]>z]
            for R in (2,4,16,64,256,1024):
                if R+2>N:
                    continue
                J=(N+2)//R
                rows=Counter()
                trace={}
                for p,j,q,k,a,b in outer:
                    right=j>J
                    below=p<=N*R
                    assert not right or below
                    for tag in ('whole','right' if right else 'left'):
                        if k:
                            rows[tag,k,0]+=a
                            rows[tag,k,1]+=b
                    if below:
                        rows['upper',0]+=a
                        rows['upper',1]+=b
                    if right and not trace:
                        trace=dict(x=p*j,p=p,j=j,source=q,quotient=j//q,
                                   wave=p*j//30,slot=p*j%30,rem=0,k=k)
                def box(v):
                    return [1000000*v[0]//V,-((-1000000*v[1])//V)]
                def band(tag,g):
                    return [sum(rows[tag,k,i] for k in range(2,1+N.bit_length()))-g for i in (0,1)]
                total=band('whole',grid[N])
                g=grid[N]-grid[J]
                right=band('right',g)
                left=band('left',grid[J])
                assert total==[a+b for a,b in zip(left,right)]
                upper=[rows['upper',i]-g for i in (0,1)]
                assert all(a<=b for a,b in zip(right,upper))
                results.append(dict(N=N,z=z,R=R,J=J,grid=box([g,g]),whole=box(total),left=box(left),
                             right=box(right),off_unsigned=box([u+g for u in upper]),on_upper=box(upper),
                             P2right=box([rows['right',2,i] for i in (0,1)]),trace=trace))
    return dict(rows=results,scope='Millionths of LH. EFT-OFF prices the band N < p <= NR before the grid. EFT-ON retains the matched j > (N+2)/R unit grid. Right uses pure owners only, upper also pays repetitions and boundary spill. Test R is independent of the asymptotic ruler.')
