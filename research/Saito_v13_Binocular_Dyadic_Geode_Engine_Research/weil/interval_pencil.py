"""Exact integer interval pencil checks, adapted verbatim from v11 spectral_decompose.py."""
def add(a,b,sign=1):
    return [[x[0]+sign*y[0 if sign>0 else 1],x[1]+sign*y[1 if sign>0 else 0]] for x,y in zip(a,b)]

def multiple(a,n):
    return [[n*x[0 if n>=0 else 1],n*x[1 if n>=0 else 0]] for x in a]

def sector(lags,even):
    n=8 if even else 7;out=[]
    def combine(x,y,sign=1):return [2*(x[0]+sign*y[0 if sign>0 else 1]),2*(x[1]+sign*y[1 if sign>0 else 0])]
    for i in range(n):
        row=[]
        for j in range(n):
            if i==j==7:v=list(lags[0])
            elif i==7:v=[2*x for x in lags[7-j]]
            elif j==7:v=[2*x for x in lags[7-i]]
            else:v=combine(lags[abs(i-j)],lags[14-i-j],1 if even else -1)
            row.append(v)
        out.append(row)
    return out

def mid_radius(bounds):
    mid=[[(a+b)//2 for a,b in row] for row in bounds]
    radius=[sum(max(mid[i][j]-a,b-mid[i][j]) for j,(a,b) in enumerate(row)) for i,row in enumerate(bounds)]
    return mid,radius

def pd(matrix):
    a=[line[:] for line in matrix];previous=1
    for k in range(len(a)):
        pivot=a[k][k]
        if pivot<=0:return False
        if k==len(a)-1:return True
        for i in range(k+1,len(a)):
            for j in range(i,len(a)):
                v=pivot*a[i][j]-a[i][k]*a[k][j]
                assert v%previous==0
                a[i][j]=v//previous;a[j][i]=a[i][j]
        previous=pivot
    return True

def threshold_matrix(W,D,q,upper=False,bits=30):
    wm,wr=mid_radius(W);dm,dr=mid_radius(D);n=len(wm)
    scale=1<<bits
    return [[scale*wm[i][j]-q*dm[i][j]+((1 if upper else -1)*(scale*wr[i]+abs(q)*dr[i]) if i==j else 0)
                for j in range(n)] for i in range(n)]

def test_threshold(W,D,q,upper=False,bits=30):return pd(threshold_matrix(W,D,q,upper,bits))

def negative_inertia(matrix):
    a=[line[:] for line in matrix];previous=1;negative=0
    for k in range(len(a)):
        pivot=a[k][k]
        if pivot==0:return None
        negative+=int(pivot*previous<0)
        if k==len(a)-1:return negative
        for i in range(k+1,len(a)):
            for j in range(i,len(a)):
                v=pivot*a[i][j]-a[i][k]*a[k][j]
                assert v%previous==0
                a[i][j]=v//previous;a[j][i]=a[i][j]
        previous=pivot
    return negative

def rayleigh(W,D,bits=30):
    dm,dr=mid_radius(D);n=len(dm)
    assert pd([[dm[i][j]-(dr[i] if i==j else 0) for j in range(n)] for i in range(n)])
    scale=1<<bits;lo=-scale;hi=scale
    while not test_threshold(W,D,lo,bits=bits):lo*=2
    while test_threshold(W,D,hi,True,bits):hi*=2
    def last_positive(use_upper):
        l,u=lo,hi
        while u-l>1:
            m=(l+u)//2
            if test_threshold(W,D,m,use_upper,bits):l=m
            else:u=m
        return l
    lower=last_positive(False);upper=last_positive(True)+1
    assert test_threshold(W,D,lower,bits=bits) and not test_threshold(W,D,upper,True,bits)
    return [lower,upper]
