"""Exact periodic Abel center and derivative jets; integer-height local patch grid."""
from fractions import Fraction as F
from v34_directed import I,Q,ZERO,ONE,logn,sincos,cmul,midpoint
from xi_directed import chi

def ri(f):
    f=F(f);return I.rat(f.numerator,f.denominator)
def scale(z,f):
    f=F(f);return tuple(v.scale(f.numerator,f.denominator) for v in z)
def add(x,y):return x[0]+y[0],x[1]+y[1]
def cmag1(z):return F(sum(v.maxabs() for v in z),Q)
def periodic(D):
    a=[sum(chi(n,D) for n in range(1,j+1)) for j in range(D)]
    assert sum(chi(n,D) for n in range(1,D+1))==0
    mu=F(sum(a),D);b=[F(0)]
    for x in a:b.append(b[-1]+x-mu)
    assert b[-1]==0
    nu=(sum(b[:-1])+sum(F(x)-mu for x in a)/2)/D
    return mu,nu,D*max(abs(x-nu) for x in b),max(map(abs,a))
def run(N=1848):
    Ds=(3,4,7,8,11);assert all(N%D==0 for D in Ds)
    logs=[ZERO]+[logn(n) for n in range(1,N+1)]
    amps=[None]+[[I.rat(n).sqroot().sqroot().sqroot().inv().pow(j) for j in (5,6,7)] for n in range(1,N+1)]
    trig=[(ONE,ZERO)]+[sincos(logs[n]) for n in range(1,N+1)]
    cur=[(ONE,ZERO)]*(N+1);ch=[[chi(n,D) for D in Ds] for n in range(N+1)]
    params={D:periodic(D) for D in Ds};rows=[]
    for t in range(101):
        sums=[[[ZERO,ZERO,ZERO,ZERO] for D in Ds] for j in range(3)]
        for n in range(1,N+1):
            c,s=cur[n]
            for j in range(3):
                re,im=amps[n][j]*c,-(amps[n][j]*s);dr,di=-(re*logs[n]),-(im*logs[n])
                for k,v in enumerate(ch[n]):
                    if v:
                        a=sums[j][k];a[0]=a[0]+re.scale(v);a[1]=a[1]+im.scale(v);a[2]=a[2]+dr.scale(v);a[3]=a[3]+di.scale(v)
            if t<100:cur[n]=cmul(cur[n],trig[n])
        c,s=sincos(logs[N].scale(t))
        for j in range(3):
            sig=F(j+5,8);h=2*sig-1;bs=sig+t;ln=logs[N];lnhi=F(ln.h,Q);namp=F(amps[N][j].h,Q)
            z=(ri(sig),I.rat(t));v=(amps[N][j]*c,-(amps[N][j]*s));tr=F(1+4*t*t,h)+h
            for k,D in enumerate(Ds):
                mu,nu,Cmax,Amax=params[D];a=sums[j][k];S=(a[0],a[1]);dS=(a[2],a[3]);p=bs*(bs+1)*(bs+2);dp=3*bs*bs+6*bs+2
                S=add(S,add(scale(v,mu),scale(cmul(z,v),nu/N)))
                dS=add(dS,add(scale((-(v[0]*ln),-(v[1]*ln)),mu),scale(cmul(add((ONE,ZERO),(-z[0]*ln,-z[1]*ln)),v),nu/N)))
                tail=Cmax*p*namp/N**2/(sig+2)
                d_tail=Cmax*namp/N**2*(dp/(sig+2)+p*(lnhi/(sig+2)+1/(sig+2)**2))
                center=[midpoint(v) for v in S];rad=tail+F(sum(max(abs(v.l-x),abs(v.h-x)) for v,x in zip(S,center)),Q)
                ns=F(sum(x*x for x in center),Q*Q);dmax=cmag1(dS)+d_tail
                res=[]
                for method in (0,1):
                    found=F(0)
                    for e in range(1,81):
                        r=F(1,1<<e);lo=sig-r
                        if lo<=F(1,2) or sig+r>=1:continue
                        b=bs+2*r
                        R=rad+r*Amax*(1/lo+b/lo**2) if method==0 else rad+r*dmax+r*r*Amax*(2/lo**2+2*b/lo**3)/2
                        if R*R<ns:found=r;break
                    res.append(found)
                best=max(res);e=1
                if best:
                    while F(1,1<<(2*e))*tr>best**2:e+=1
                    metric=F(1,1<<e)
                else:metric=F(0)
                rows.append({'D':D,'sigma':[j+5,8],'t':t,'N':N,'center_ticks':center,'point_radius':rad,'derivative_upper':dmax,'old_disk_radius':res[0],'taylor_disk_radius':res[1],'best_disk_radius':best,'metric_ellipse_radius':metric,'metric_inverse_trace':tr})
    return {'cells':rows,'count':len(rows),'old_positive':sum(r['old_disk_radius']>0 for r in rows),'new_positive':sum(r['taylor_disk_radius']>0 for r in rows),'improvements':sum(r['taylor_disk_radius']>r['old_disk_radius'] for r in rows),'regressions':sum(r['taylor_disk_radius']<r['old_disk_radius'] for r in rows),'max_improvement_factor':max(r['best_disk_radius']/r['old_disk_radius'] for r in rows if r['old_disk_radius']),'shear_alone_physical_enlargement_proved':False,'scope':'integer height grid; same improved point enclosure for both derivative receivers; ellipse transport only, no uniform strip'}
if __name__=='__main__':
    from exact_io import dump
    import sys
    dump(run(int(sys.argv[1]) if len(sys.argv)>1 else 1848),sys.stdout)
