"""Interval Gaussian quadrature, independent rational Sylvester tests, and a tail norm."""
from core16 import *
from balls16 import *

@lru_cache(None)
def arch(twice):
    center=pt(Q(twice,2));R=8;panels=256
    a=pt(Q(1,4));A=a+8
    def psi(b):
        u=b*b
        w=iv.mpc(A,b)
        expansion=sum((pt(t)/(w**(2*j)) for j,t in
            enumerate((0,Q(1,12),Q(-1,120),Q(1,252),Q(-1,240))) if j),iv.mpc(0))
        approx=iv.ln(A*A+u)/2-A/(2*(A*A+u))-expansion.real
        approx-=sum(((a+j)/((a+j)**2+u) for j in range(8)),I(0))
        remainder=pt(Q(1,132))/(A**10)
        return approx+I([-remainder.b,remainder.b])
    growth=A+abs(center)/2+1+sum((1/(a+j) for j in range(8)),I(0))
    # Gaussian Fourier moments and the absolutely differentiated digamma series.
    def polygamma_bound(j):
        if j==0:return growth+R/2
        return math.factorial(j)*(a**(-j-1)+a**(-j)/j)/(2**j)
    derivative=sum((math.comb(8,j)*2**j*math.factorial((j+1)//2)*polygamma_bound(8-j)
                    for j in range(9)),I(0))
    width=pt(Q(2*R,panels));gauss=[]
    for sign in (-1,1):
        x=iv.sqrt((3+sign*2*iv.sqrt(pt(Q(6,5))))/7)
        w=(18-sign*iv.sqrt(I(30)))/36
        gauss.extend([(x,w),(-x,w)])
    total=I(0)
    for j in range(panels):
        mid=-R+(j+pt(Q(1,2)))*width
        for x,w in gauss:
            t=mid+width*x/2
            total+=width/2*w*iv.exp(-t*t)*psi((center+t)/2)
    quadrature=2*R*width**8*math.factorial(4)**4*derivative/(9*math.factorial(8)**3)
    tail=iv.exp(I(-R*R))*(growth/R+pt(Q(1,2)))
    err=(quadrature+tail).b
    return total+I([-err,err])

def below_eigen(mat,t):
    a=[[val-(t if j==i else 0) for j,val in enumerate(row)] for i,row in enumerate(mat)]
    for j in range(len(a)):
        if a[j][j]<=0:return False
        for i in range(j+1,len(a)):
            for l in range(i,len(a)):
                a[i][l]-=a[j][i]*a[j][l]/a[j][j]
    return True

def eigen_enclosure(mat):
    scale=10**12;n=len(mat);center=[];delta=[]
    for row in mat:
        cr=[];dr=Q()
        for v in row:
            l,u=ends(v);m=Q(round((l+u)*scale/2),scale)
            dr+=max(m-l,u-m);cr.append(m)
        center.append(cr);delta.append(dr)
    rad=max(delta);M=1+max(sum(map(abs,row)) for row in center)
    lo=-math.ceil(M)*scale;hi=-lo
    while hi-lo>1:
        mid=(lo+hi)//2
        if below_eigen(center,Q(mid,scale)):lo=mid
        else:hi=mid
    return hull(Q(lo,scale)-rad,Q(hi,scale)+rad)

@lru_cache(None)
def powers(H):
    rows=[]
    for p0 in primes(H):
        p=int(p0);e=1;n=p
        while n<=H:
            logn=iv.ln(I(n))
            weight=2*iv.sqrt(iv.pi)*iv.exp(-logn**2/4)*iv.ln(I(p))/iv.sqrt(I(n))
            rows.append((n,e,logn,weight));e+=1;n*=p
    return rows

@lru_cache(None)
def prime_groups(H,center2):
    cols={}
    for n,e,logn,amp in powers(H):
        contribution=amp*iv.cos(pt(Q(center2,2))*logn)
        cols[e]=cols.get(e,I(0))+contribution
    return cols

def run():
    b=baseline('t5');out=[];scale=10**9
    for B in (5,7,11):
        for H in (B,math.lcm(*range(1,B+1))):
            for t0,dt in ((0,Q(2)),(100,Q(2)),(1000,Q(2)),(1000,Q(1,2))):
                for N in (2,4):
                    frame=[Q(t0)+dt*j for j in range(N)]
                    damp=lambda x,y:iv.exp(-pt((x-y)**2)/4)
                    norms=[sum((damp(x,y) for y in frame),I(0)) for x in frame]
                    norm=max(v.b for v in norms)
                    u=iv.ln(I(H));tail=(iv.ln(I(4))+4)*2*iv.sqrt(iv.pi)*norm*(1+1/(u/2-pt(Q(1,2))))*iv.sqrt(I(H))*iv.exp(-u*u/4)
                    rows=[];filtered={2:[],3:[]}
                    for x in frame:
                        row=[];frows={2:[],3:[]}
                        for y in frame:
                            d=damp(x,y);c=x+y
                            pol=2*iv.exp(pt(Q(1,4)-(x*x+y*y)/2))*iv.cos(pt(c/2))
                            a=d*(arch(c)-iv.sqrt(iv.pi)*iv.ln(iv.pi))+2*iv.pi*pol
                            terms=prime_groups(H,c);p=sum(terms.values(),I(0))
                            row.append(a-d*p)
                            for k in (2,3):
                                f=sum(((1-k*int(e%k==0))*v for e,v in terms.items()),I(0))
                                correction=sum((k*v for e,v in terms.items() if e%k==0),I(0))
                                assert ends(f+correction-p)[0]<=0<=ends(f+correction-p)[1]
                                frows[k].append(a-d*f)
                        rows.append(row)
                        for k in (2,3):filtered[k].append(frows[k])
                    lm=eigen_enclosure(rows);margin=lm-tail
                    ref=next(v for v in b['matrices'] if (v['B'],v['cut'],v['t0'],Q(v['dt']),v['N'])==(B,H,t0,dt,N))
                    assert ends(lm)[0]<=Q(ref['lambda_min'])<=ends(lm)[1]
                    assert ends(margin)[0]<=Q(ref['margin'])<=ends(margin)[1]
                    out.append(dict(B=B,H=H,t0=t0,dt=str(dt),N=N,lambda_nano=outer(lm),tail_nano=outer(tail),margin_nano=outer(margin),
                         filtered_prefix_nano={k:outer(eigen_enclosure(v)) for k,v in filtered.items()},
                         phase='positive' if ends(margin)[0]>0 else ('negative_margin' if ends(margin)[1]<0 else 'unresolved')))
    return out
