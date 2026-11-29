"""Independent integer bounds for every compact operator pencil and signed transfer."""
from common20 import *
from weil import DS,HS,SHAPES,sobolev,UNIT,colset,Box
from weil19 import definiteness
from interval18 import exactiv,iv,I
import scipy.linalg as la
def integer_pencil(a,b,interval):
    n=len(a);ix=np.abs(np.subtract.outer(np.arange(n),np.arange(n)))
    am=(a[:,0]+a[:,1])//2;bm=(b[:,0]+b[:,1])//2
    ar=np.maximum(am-a[:,0],a[:,1]-am);br=np.maximum(bm-b[:,0],b[:,1]-bm)
    ev,V=la.eigh(am[ix]/UNIT,bm[ix]/UNIT,driver='gvd',subset_by_index=None)
    vec=V[:,0];vi=[round(v*2.**38/max(abs(vec))) for v in vec]
    cc=[(1 if j==0 else 2)*sum(x*y for x,y in zip(vi,vi[j:])) for j in range(n)]
    def ray(m,r):
        mid=sum(x*int(y) for x,y in zip(cc,m));err=sum(abs(x)*int(y) for x,y in zip(cc,r));return mid-err,mid+err
    an,ax=ray(am,ar);bn,bx=ray(bm,br)
    if bn<=0:raise ArithmeticError('ambiguous Gram norm')
    high=math.ceil(max(F(ax,bn),F(ax,bx))*UNIT)
    def positive(t):
        c=[UNIT*int(x)-t*int(y) for x,y in zip(am,bm)]
        r=[UNIT*int(x)+abs(t)*int(y) for x,y in zip(ar,br)]
        # Max row sum of a nonnegative symmetric Toeplitz radius matrix.
        cs=[0]
        for v in r[1:]:cs.append(cs[-1]+v)
        c[0]-=r[0]+max(cs[i]+cs[n-1-i] for i in range(n))
        return definiteness(c)
    guess=round(ev[0]*UNIT)
    # Finite lower certificate via exact pivots, upper via a supplied integer vector.
    delta=max(4,abs(high-guess)*2,abs(guess)//128)
    low=min(guess-1,high-1)-delta
    while not positive(low):delta*=2;low=min(guess-1,high-1)-delta
    assert low<high
    return [low,high]
def run():
    frames=read(HERE/'t3_weil_columns.json');old={(z['frame'],z['shape'],z['M'],z['d']):z for z in read(HERE/'t3_weil.json')};out=[]
    for f in frames:
        label=f['frame'];shape=f['shape'];m=f['M']
        for n in ((4,8,16,32,64,128) if label=='fixed' else (m,)):
            eye=np.zeros((n,2),np.int64);eye[0]=UNIT
            gram=np.asarray(f['gram'][:n]);D=sobolev(SHAPES[shape],n,gram[0]);ix=np.abs(np.subtract.outer(np.arange(n),np.arange(n)))
            wg=Box(.0625) if label=='fixed' else exactiv(iv.ln(I(label))/(m+2))
            glo=exactiv((iv.exp(I(float(wg.l))/2)+iv.exp(-I(float(wg.l))/2)-2)**2)
            gup=exactiv((iv.exp(I(float(wg.u))/2)+iv.exp(-I(float(wg.u))/2)+2)**2)
            mean={ 'Fejer':F(1,3),'Hann':F(3,8),'B3':F(151,1260),'Sonine':F(8,15)}[shape]
            gramlo=math.floor(F(float(wg.l))*mean*F(float(glo.l))*UNIT)
            gramhi=math.ceil(F(float(wg.u))*mean*F(float(gup.u))*UNIT)
            # B7(4)/4 = 151/1260; each spacing equals the base support width.
            assert gramlo>0
            d_hi=int(np.maximum(abs(D[:,0]),abs(D[:,1]))[ix].sum(axis=1).max())
            # D is normalized by its lag-zero Fourier coefficient.
            rho=F(1,4);s=SHAPES[shape]
            d_lo=math.floor(int(gram[0,0])*((1-rho)/(1+rho))**(2*s))
            for d in DS:
                oldr=old[label,shape,n,d];a=np.asarray([c[0] for c in f['cols'][str(d)][:n]])
                cert={k:integer_pencil(a,b,oldr[k]) for k,b in [('raw',eye),('mu',gram),('weighted',D)]}
                tight={k:[max(v[0],oldr[k][0]),min(v[1],oldr[k][1])] for k,v in cert.items()}
                assert all(l<=u for l,u in tight.values())
                raw=max(tight['raw'][0],tight['mu'][0]*gramlo//UNIT if tight['mu'][0]>0 else tight['raw'][0],tight['weighted'][0]*d_lo//UNIT if tight['weighted'][0]>0 else tight['raw'][0])
                tight['raw'][0]=raw
                if raw>0:
                    tight['mu'][0]=max(tight['mu'][0],raw*UNIT//gramhi)
                    tight['weighted'][0]=max(tight['weighted'][0],raw*UNIT//d_hi)
                assert all(l<=u for l,u in tight.values())
                out.append(dict(frame=label,shape=shape,M=n,d=d,integer=cert,intersection=tight,
                    signed_min_H=1 if raw>0 else None,gram=[gramlo,gramhi]))
    # Match archived columns on an identical physical span before comparing schedules.
    arch=read(B19/'t3_weil_columns.json');comp=[]
    for shape in SHAPES:
        ref=next(v for v in arch if v['shape']==shape and v['b']==4 and v['spacing']==4)
        g,col,_,_=colset(shape,Box(.25),8)
        for d in DS:
            for j in range(8):
                v=col[d][j][0];u=ref['cols'][str(d)][j][0][2]
                assert max(v[0],u[0])<=min(v[1],u[1])
        comp.append([shape,8,len(DS)])
    return dict(rows=out,calibration=comp)
if __name__=='__main__':save('t3_pencils.json',run())
