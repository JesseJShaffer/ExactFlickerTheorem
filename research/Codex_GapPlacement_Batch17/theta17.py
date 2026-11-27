"""Reflection test and an independent Abel-summation certificate for real L."""
from core17 import *
from balls16 import *
from tower17 import channel,normint,invz
from t2gen import factor

def characters(d):
    if d==1:return np.ones(1,np.int8)
    if d==-4:return np.asarray([0,1,0,-1],np.int8)
    if d==12:return np.asarray([0,1,0,0,0,-1,0,-1,0,0,0,1],np.int8)
    D=abs(d);row=np.arange(D,dtype=np.int64);ch=np.ones(D,np.int8)
    for p,e in factor(D):
        assert e==1
        loc=-np.ones(p,np.int8);xs=np.arange(1,p,dtype=np.int64);loc[xs*xs%p]=1;loc[0]=0
        ch*=loc[row%p]
    return ch

def run(tower):
    r,p=channel(163,1,128,True),channel(163,1,128,False)
    sig=Q(3,4);z=invz(2*sig);tests=[]
    for k in range(9):
        def both(m,lead):
            return lead*2**k*sum((normint(m[k],128,b,b)/pt(b) for b in (Q(1,4),Q(3,4))),I(0))
        actual=both(p[1],2*I(1)/(iv.pi**2/6));rhs=z*both(r[1],I(2));tests.append([k,outer(actual-rhs)])
    # Physically independent L(s) evaluation for the flagship extreme and one control,
    # plus all cases whose ordinary gate currently lacks a certified hypothesis.
    from abel17 import evaluate
    classes=[]
    for a in tower:
        d=a['D'];chi=characters(-d)
        assert d%4==3 and all(e==1 for _,e in factor(d))
        numerator=-int(np.arange(d,dtype=np.int64)@chi.astype(np.int64))
        assert numerator==d*a['h'] and chi[-1]==-1 and int(chi.sum())==0
        classes.append([d,a['h'],numerator])
    return dict(reflected_defect=tests,class_numbers=classes,abel={str(a['D']):evaluate(characters(-a['D']),a['h']) for a in tower if not a['gate_K'] or a['D'] in (163,462883)})
