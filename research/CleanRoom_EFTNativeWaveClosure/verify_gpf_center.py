#!/usr/bin/env python3
"""Directed harmonic centre for the physical GPF transfer. No short-window model in the proof."""
from collections import Counter
import json
from verify_euler_head import R, TICK, SCALE as S, ceildiv, envelope, log_ratio, HERE

B = 8400
ALPHAS = (90,96,99,100)   # two hundredths of a unit per four ticks
ROOTS = (12,14,16)


def density(b,e,f,n,counts):
    # Cell means of W via t W(t) = I(t) + integral_(t-alpha)^(t-eta) W.
    # Use one-sided traces at the two jumps. Twice the primitives are not needed.
    low,high=[0],[0]
    def trace(i,on):
        u,v=max(0,i-e),max(0,i-f)
        return ((on*b*S+low[u]-low[v])//i,
                ceildiv(on*b*S+high[u]-high[v],i))
    for i in range(n):
        if i<e:
            lo=hi=0
        else:
            a,c=trace(i,i<f)
            d,g=trace(i+1,i<f)
            # |W''| <= 12/(eta eta t), trapezoid cell-mean error.
            err=ceildiv(S*b,e*e*i)
            lo=max(0,(a+d)//2-err)
            hi=ceildiv(c+g,2)+err
            assert 0<=lo<=hi
            counts['W_cell_means']+=1
        low.append(low[-1]+lo)
        high.append(high[-1]+hi)
    return ([v-u for u,v in zip(low,low[1:])],
            [v-u for u,v in zip(high,high[1:])],trace(n,n<f))


def kernels(b,counts):
    # t for the bank product, a the least of the three future exponents.
    logs=[(0,0)]+[log_ratio(k,1) for k in range(1,2*b+1)]
    cuts={a*b//200:a for a in ALPHAS}
    rows={a:[] for a in ALPHAS}
    boxes=0
    for j in range(b):
        l=h=0
        T=2*b-j
        for i in range(min(T//3,b*2//3),min(cuts)-1,-1) if j<b//2 else ():
            m=max(i,b-i-1)
            n=max(i+1,b-i)
            t=T-i
            if t>2*m:
                h+=ceildiv(b*(logs[t-m][1]-logs[m][0]),i*(t-2))
                if t-2>2*n:
                    l+=b*max(0,logs[t-2-n][0]-logs[n][1])//((i+1)*t)
                boxes+=1
            if i in cuts:
                rows[cuts[i]].append((l,h))
        for f,a in cuts.items():
            if j>=b//2:
                rows[a].append((0,0))
            m,n=max(f,b-j-1),max(f,b-j)
            kl=b*max(0,logs[T-1-n][0]-logs[n][1])//T
            kh=ceildiv(b*max(0,logs[T-m][1]-logs[m][0]),T-1)
            rows[a][j]+=(kl,kh)
    counts['triple_cells']+=boxes
    return rows


def floor_price(a,r,U,L):
    # Same two-axis support as (281) and (288), with integer j below its open endpoint.
    b=3000
    top=min(10*R,74*r*R//100)
    bound=S-log_ratio(200,a)[1]-ceildiv(L[top]*R*S,TICK*top)
    for i in range(a*b//200+1,b+1):
        j=min(10*R,(r*R*(3*b-2*i)-1)//(4*b))
        assert j>=R and 4*b*j<r*R*(3*b-2*i)
        bound-=ceildiv(S*R*U[j],TICK*j*(i-1))
    bound-=ceildiv(101*6*50000*50000*S,100*r*TICK)+1
    b=600
    pairs=0
    for i in range(2*a*b//200+1,b):
        k=min(10*R,(r*R*(3*b-2*i)-1)//(4*b))
        assert 2*R<=k and 4*b*k<r*R*(3*b-2*i)
        mass=S*(2*(i-2*a*b//200)-1)//(i*i)
        pairs+=mass*max(0,S*(TICK*k-R*L[k])//(TICK*k))//S
    return bound,pairs//2


def compute(a,r,ks,c0,prices,counts):
    b=B
    assert b%r==b%200==0
    e,f=b//r,a*b//200
    low,high,smooth=density(b,e,f,2*b,counts)
    pl=ph=dl=dh=tl=th=0
    for i in range(e,b):
        tl0,th0,dl0,dh0=ks[i]
        pl+=low[i]//(2*b-i)
        ph+=ceildiv(high[i],2*b-i-1)
        dl+=low[i]*dl0//(S*b)
        dh+=ceildiv(high[i]*dh0,S*b)
        tl+=2*low[i]*tl0//(S*b)
        th+=ceildiv(2*high[i]*th0,S*b)
    def scale(l,h):
        assert 0<=l<=h
        return [l*S//(c0[1]*r),ceildiv(h*S,c0[0]*r)]
    P,B2,T,S0=scale(pl,ph),scale(dl,dh),scale(tl,th),scale(*smooth)
    D=[P[0]+S0[0]-B2[1]-T[1],P[1]+S0[1]-B2[0]-T[0]]
    target=sum(prices)
    return dict(alpha_over_200=a,r=r,exterior=P,smooth=S0,proper_two=B2,twice_three=T,
                center=D,bare=prices[0],pairs=prices[1],target=target,
                residual_room=target-D[1],without_three=target-P[1]-S0[1]+B2[0])


def main():
    counts=Counter()
    U,L,_=envelope(counts)
    # Compare the unbounded Buchstab density at 11 with both support-10 masks.
    _,_,(cl,ch)=density(B,B,12*B,11*B,counts)
    c0=[cl*10*TICK//(10*TICK+U[-1]),ceildiv(ch*10*TICK,10*TICK-L[-1])]
    assert 56145*S//100000<c0[0]<=c0[1]<56147*S//100000
    ks=kernels(B,counts)
    out={}
    for a in ALPHAS:
        for r in ROOTS:
            row=compute(a,r,ks[a],c0,floor_price(a,r,U,L),counts)
            out[str(a)+'_'+str(r)]=row
            print(a,r,row['target'],row['center'],row['residual_room'],row['without_three'])
    assert out['90_12']['target']==190126922143
    report=dict(all_checks_ok=True,native_operator_receipts=counts,scale=S,bins=B,c0=c0,
                kind='Directed centre of cofactor prices only, conditional shell comparison',
                prices=out)
    (HERE/'gpf_center_receipt.json').write_text(json.dumps(report,sort_keys=True,indent=1)+'\n')


if __name__=='__main__':
    main()
