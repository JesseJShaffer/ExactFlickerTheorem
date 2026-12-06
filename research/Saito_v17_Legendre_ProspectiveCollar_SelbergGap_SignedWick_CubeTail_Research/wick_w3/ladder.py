"""Prospective open-shell and chain ladders, plus two independent shape diagnostics."""
from decimal import Decimal, localcontext
from fractions import Fraction
from forecast import execute, horizons, logratio, dump, ROOT

def cbrt(x):
    a,b=0,1
    while b**3<=x:b*=2
    while b>a+1:
        c=(a+b)//2
        if c**3<=x:a=c
        else:b=c
    return a

def cube_ratio(n,z):
    # Ratios are enclosed using integer cube comparisons at 30 decimal places.
    unit=10**30
    w=cbrt((z*unit)**3//(n*n+2*n))
    return [str(Fraction(w,unit)),str(Fraction(w+1,unit))]

def run():
    ladder=[];chains=[];horizon=[]
    for e in range(6,17):
        n=1<<e
        for w in (1,6,30):
            rec,_=execute(n,1,2*n,2*n,w,w==1)
            for sh in rec['shapes']:
                z=sh['z']
                sh.update(s=logratio(n,z),z_over_cuberoot=cube_ratio(n,z),cube_margin=z**3-n*n-2*n,
                          s_lt_1p5=(2*n)**2<z**3)
            ladder.append(rec)
        if e<=14:horizon.append(horizons(n))
    fib=[0,1];luc=[2,1]
    for seq in (fib,luc):
        while len(seq)<=21:seq.append(seq[-1]+seq[-2])
    for name,seq in (('Fibonacci',fib),('Lucas',luc)):
        for k in range(10,21):
            n,b=seq[k:k+2];m=b-n
            row,_=execute(n,m,b*b-n*n,b)
            row.update(sequence=name,k=k,cutoff_is_only_certified_through_endpoint=True)
            chains.append(row)
    with localcontext() as ctx:
        ctx.prec=40
        fit=[]
        for j in range(3):
            for col in ['z','centered_separable_z']:
                X=[];Y=[]
                for r in (r for r in ladder if r['wheel']==1):
                    n=r['N']; z=r['shapes'][j][col]
                    X.append(1/Decimal(n).ln())
                    Y.append(2-(Decimal(2*n).ln()/Decimal(z).ln()))
                mx=sum(X)/len(X);my=sum(Y)/len(Y)
                b=sum((x-mx)*(y-my) for x,y in zip(X,Y))/sum((x-mx)**2 for x in X)
                a=my-b*mx
                fit.append(dict(shape=ladder[0]['shapes'][j]['shape'],series=col,intercept=str(a),slope=str(b),
                                evidence_class='FINITE_DESCRIPTIVE_FIT'))
    dump(ROOT/'receipts/wick_ladder.json',dict(evidence_class='CERTIFIED_FINITE',rows=ladder,linear_fits=fit))
    dump(ROOT/'receipts/wick_chains.json',dict(evidence_class='CERTIFIED_FINITE',horizons=horizon,chains=chains))
if __name__=='__main__':run()
