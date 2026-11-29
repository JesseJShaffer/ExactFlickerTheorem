"""80-bit interval refinement and integer Toeplitz pivots for undecided signed forms."""
from common20 import *
import interval18 as ivs
import weil
import weil_function18 as wf
from weil19 import definiteness
from balls16 import ends,iv,I
from horizons import entries
import gmpy2 as gp
SC=10**16
def widen_precision():
    assert np.finfo(np.longdouble).nmant>=63
    def init(self,l,u=None):
        self.l=np.asarray(l,np.longdouble);self.u=self.l if u is None else np.asarray(u,np.longdouble)
    def component(q,sgn):
        with gp.context(precision=140):v=gp.mpfr(q.numerator)/q.denominator
        return np.nextafter(np.longdouble(format(v,'.40g')),np.longdouble(np.inf if sgn else -np.inf))
    def exact(x):
        l,u=ends(x);return ivs.Box(component(l,0),component(u,1))
    ivs.Box.__init__=init
    ivs.exactiv=weil.exactiv=wf.exactiv=exact
    wf.PI=exact(iv.pi)
    import horizons
    horizons.exactiv=exact
    return exact
def bound(x):
    def integer(v,up):
        n,d=v.as_integer_ratio();return -((-n*SC)//d) if up else n*SC//d
    return [integer(x.l[()],False),integer(x.u[()],True)]
def run():
    exact=widen_precision();ns,p,e,logs,wt,chis=weil.atoms()
    unresolved=[r for r in read(HERE/'t3_pencils.json')['rows'] if r['intersection']['raw'][0]<=0]
    out=[]
    for lab,M,shape in sorted({(str(r['frame']),r['M'],r['shape']) for r in unresolved}):
        frame=lab if lab=='fixed' else int(lab)
        ds=[r['d'] for r in unresolved if (r['frame'],r['M'],r['shape'])==(frame,M,shape)]
        w=ivs.Box(.0625) if lab=='fixed' else exact(iv.ln(I(frame))/(M+2));cc=weil.coeff(w)
        gram,arch=weil.arch_columns(shape,w,M,cc,fine=True)
        ac={d:[] for d in ds}
        for j in range(M):
            l=int(logs.u.searchsorted(max(0,((j-3)*w).l)));u=int(logs.l.searchsorted(((j+3)*w).u,'right'))
            val=entries(shape,logs[l:u]/w,j,cc)*w*wt[l:u] if l<u else ivs.Box(np.array([]))
            for d in ds:
                a=arch[int(d<0)][j]+gram[j]*exact(iv.ln(I(abs(d))))-(val*chis[d][l:u]).total()
                ac[d].append(bound(a))
        for d,cols in ac.items():
            mid=[(l+u)//2 for l,u in cols];err=[max(v-l,u-v) for v,(l,u) in zip(mid,cols)]
            rad=max(err[0]+sum(err[1:1+i])+sum(err[1:M-i]) for i in range(M))
            ix=np.abs(np.subtract.outer(np.arange(M),np.arange(M)))
            ev,V=np.linalg.eigh(np.array(mid,float)[ix]);v=V[:,0]
            vi=[round(float(t)*2**40/max(abs(v))) for t in v]
            coeffs=[(1 if j==0 else 2)*sum(a*b for a,b in zip(vi,vi[j:])) for j in range(M)]
            upper=math.ceil(F(sum(c*m+abs(c)*r for c,m,r in zip(coeffs,mid,err)),coeffs[0]))
            guess=round(float(ev[0]));delta=max(2,rad,abs(guess)//128)
            low=guess-delta
            while not definiteness([mid[0]-rad-low,*mid[1:]]):delta*=2;low=guess-delta
            if low<=0 and definiteness([mid[0]-rad-1,*mid[1:]]):low=1
            assert low<=upper
            out.append(dict(frame=frame,M=M,shape=shape,d=d,raw=[low,upper],cols=cols))
            print('pencil',frame,M,shape,d,low,upper,flush=True)
    return dict(scale=SC,rows=out)
if __name__=='__main__':save('t3_precision.json',run())
