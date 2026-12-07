"""Signed periodic Abel lower envelope on every real sigma in [1/2,1]."""
from fractions import Fraction as F
from math import lcm,isqrt
from tower import char_period,iv,bounds,fromq,toiv,DEC

TICKS=1<<120

def qt(x):
    l,h=bounds(x)
    return (l*TICKS).__floor__(),(h*TICKS).__ceil__()
def ceil_div(a,b):return -((-a)//b)

def run(d=100003,periods=4,mesh=512):
    c=char_period(d);s=0;vals=[]
    for j in range(d):
        s+=c[j];vals.append(s)
    assert sum(c)==0 and sum(vals)%d==0;h=sum(vals)//d
    # Supremum of the primitive of the centered period, including all sawtooth extrema.
    acc=B=0
    for z in vals:acc+=z-h;B=max(B,abs(acc))
    assert acc==0
    T=periods*d
    bins=[];a=1
    while a<T:
        b=min(T,a+max(1,a//512));pos=neg=0
        for n in range(a,b):
            v=vals[n%d];pos+=max(v,0);neg+=max(-v,0)
        bins.append((a,b,pos,neg));a=b
    scales={}
    for n in {v for row in bins for v in row[:2]}:
        a,b=qt(1/iv.sqrt(n)/n);step=qt(iv.power(n,-toiv(F(1,mesh))))
        lo=[a];hi=[b]
        for j in range(mesh//2):
            lo.append(lo[-1]*step[0]//TICKS);hi.append(ceil_div(hi[-1]*step[1],TICKS))
        scales[n]=lo,hi
    proof=[]
    for k in range(mesh//2):
        sa=F(1,2)+F(k,mesh);sb=sa+F(1,mesh)
        lower=sum(p*scales[b][0][k+1]-m*scales[a][1][k] for a,b,p,m in bins if b>a+1)
        exact_pos=sum(p*(a*scales[a][0][k+1]-b*scales[b][1][k+1]) for a,b,p,m in bins if b==a+1)
        exact_neg=sum(m*(a*scales[a][1][k]-b*scales[b][0][k]) for a,b,p,m in bins if b==a+1)
        lower+=F(exact_pos,1)/sb-F(exact_neg,1)/sa
        # L/s = finite signed integral + h*T^-s / s + error from centered tail.
        val=F(lower,TICKS)+F(h*T*scales[T][0][k+1],TICKS)/sb-F(B*scales[T][1][k],TICKS)
        low=val*(sa if val>=0 else sb)
        proof.append((low*DEC).__floor__())
    return {'period':d,'T':T,'Abel_mean':h,'centered_primitive_sup':B,'number_of_bins':len(bins),
            'sigma_cell_width':'1/'+str(mesh),'minimum_cell_L_lower_ticks':min(proof),
            'lower_ticks_by_cell':proof,'closed_interval':['1/2','1'],
            'all_cells_positive':all(x>0 for x in proof)}
