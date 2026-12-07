"""Refit 10's dimensionless transport using labeled widths at or below an origin.

Post-opening retrospective protocol. Width features are evaluated without testing
target SQL flags. Historical performance at strict widths is a selected-population
measure; using that score for future arbitrary widths would require knowing their
strict status. Model and evaluation are separate. Python 3.11+ for Decimal.ln.
"""
from decimal import Decimal as D, localcontext
import argparse, csv, hashlib, io, json, sqlite3, zipfile
from fractions import Fraction
from pathlib import Path

def load_source(archive):
    with zipfile.ZipFile(archive) as z:
        sql = z.read('allgaps.sql').decode()
        official = list(csv.DictReader(io.StringIO(z.read('first_incidence_norm_lab/first_incidence_map.csv').decode())))
    db = sqlite3.connect(':memory:')
    db.executescript(sql)
    rows = db.execute("SELECT gapsize,startprime,ismax,primecat,gapcert FROM gaps WHERE isfirst='F' AND gapsize%2=0 ORDER BY gapsize").fetchall()
    data = {g:(int(p),bool(k)) for g,p,k,pc,gc in rows}
    assert all(pc==gc=='C' for g,p,k,pc,gc in rows)
    assert len(data)==len(rows)==len(official)
    assert all(data[int(o['g'])]==(int(o['p1_str']),bool(int(o['ismax']))) for o in official)
    return data,db

def half_log_S(g):
    u=Fraction(1); k=g
    while k%2==0:k//=2
    p=3
    while p*p<=k:
        if k%p==0:
            u*=Fraction(p-1,p-2)
            while k%p==0:k//=p
        p+=2
    if k>1:u*=Fraction(k-1,k-2)
    return (D(u.numerator)/D(u.denominator)).ln()/2

def median(a):
    s=sorted(a); n=len(s)
    return (s[(n-1)//2]+s[n//2])/2

def avg(a):
    return sum(a)/len(a)

def invert(rhs):
    x=rhs+2*rhs.ln()
    for _ in range(24):
        f=x-2*x.ln()-rhs
        delta=f/(1-2/x);x-=delta
        if abs(delta)<D('1e-42'):break
    assert x>2 and abs(x-2*x.ln()-rhs)<D('1e-42')
    return x

def fit(training):
    records=[(g,D(g).sqrt(),D(p).ln(),half_log_S(g),t) for g,(p,t) in training.items() if g>=12]
    all_x=[a[1] for a in records]; all_y=[u-2*u.ln()+s for g,x,u,s,t in records]; meanx,meany=avg(all_x),avg(all_y)
    a=sum((x-meanx)*(y-meany) for x,y in zip(all_x,all_y))/sum((x-meanx)**2 for x in all_x); b=meany-a*meanx
    # Signed median location in the source transform under the unit slope version.
    b1=median([y-x for x,y in zip(all_x,all_y)])
    low_rec=[(g,x,u,s) for g,x,u,s,t in records if t]
    # Empirical median shift in log start for records, calibrated on strict training labels.
    rec_const=median([u-invert(x+b1-s) for g,x,u,s in low_rec])
    # A fixed width-dependent alternative: possible competing neighboring widths scale
    # as sqrt(g), and log cumulative hazard at the modeled onset has slope near 2.
    # This supplies a heuristic -log(g)/4 shape, with origin-only intercept.
    rec_trend=median([u-invert(x+b1-s)+D(g).ln()/4 for g,x,u,s in low_rec])
    return a,b,b1,rec_const,rec_trend

def predict(g, model):
    a,b,b1,rc,rt=model;x=D(g).sqrt();s=half_log_S(g)
    mid=invert(x+b1-s)
    return {'script10_refit':invert(a*x+b-s),'unit_slope_typical':mid,'record_constant':mid+rc,
            'record_width_correction':mid+rt-D(g).ln()/4}

def fmt(x,n=9):
    return f'{x:.{n}f}'

def audit(archive):
    data,db=load_source(archive)
    out={}
    # These origins and evaluation cohorts are fixed in the source prior to scoring.
    for cap,end in [(154,540),(800,1584),(1584,1854)]:
        train={g:v for g,v in data.items() if g<=cap}
        model=fit(train)
        guesses={g:predict(g,model) for g in range(cap+2,end+1,2)}
        cohorts={'all_available': [g for g in guesses if g in data],
                 'strict_available': [g for g in guesses if g in data and data[g][1]]}
        last_train_endpoint=max(p+g for g,(p,t) in train.items())
        cohorts['strict_later_address']=[g for g in cohorts['strict_available'] if data[g][0]>last_train_endpoint]
        cohorts['all_later_address']=[g for g in cohorts['all_available'] if data[g][0]>last_train_endpoint]
        metrics={}
        for cohort, widths in cohorts.items():
            if not widths:continue
            metrics[cohort]={}
            for name in guesses[widths[0]]:
                errs=[guesses[g][name]-D(data[g][0]).ln() for g in widths]
                metrics[cohort][name]={'n':len(errs),'MAE_log':fmt(avg([abs(e) for e in errs])),'bias_log':fmt(avg(errs)),
                                       'min_signed':fmt(min(errs)),'max_signed':fmt(max(errs))}
        out[str(cap)]={'training_rows_all_ge12':sum(g>=12 for g in train),'training_rows_strict_ge12':sum(g>=12 and t for g,(p,t) in train.items()),
                       'fit':list(map(fmt,model)),'test_max_g':end,'metrics':metrics,
                       'latest_training_right_endpoint':str(last_train_endpoint),
                       'earliest_test_start':str(min(data[g][0] for g in cohorts['all_available'])),
                       'strict_test_widths':cohorts['strict_available']}
    # The first uncovered exact width in the contiguous prefix is 1586.
    a,b,*_=fit({g:v for g,v in data.items() if g<=1584})
    target=1586; rhs=a*D(target).sqrt()+b-half_log_S(target); u=invert(rhs)
    training=[(g,p) for g,(p,t) in data.items() if 12<=g<=1584]
    residuals=[(D(p).ln()-2*D(p).ln().ln()+half_log_S(g))-(a*D(g).sqrt()+b) for g,p in training]
    rms=avg([e*e for e in residuals]).sqrt()
    lower_record=max((p+g,g,p) for g,(p,t) in data.items() if t and g<target)
    upper=db.execute("SELECT startprime,isfirst,gapcert FROM gaps WHERE gapsize=? AND gapcert='C' AND primecat='C'",(target,)).fetchall()
    upper=min((int(p),st,gc) for p,st,gc in upper if p.isdigit())
    out['target_1586']={'F10_prediction_ln_p':fmt(u),'F10_prediction_start':str(int(u.exp().to_integral_value())),
                       'fitted_W_rms':fmt(rms),'old_mean_plusminus_rms_window':[fmt(u-rms),fmt(u+rms)],
                       'correctly_transported_W_rms_window_ln_start':[fmt(invert(rhs-rms)),fmt(invert(rhs+rms))],
                       'correctly_transported_W_rms_window_start':[str(int(invert(rhs-rms).exp())),str(int(invert(rhs+rms).exp()))],
                       'record_h_lower':[lower_record[1],str(lower_record[2]),str(lower_record[0])],'SQL_certified_gap_upper':[str(upper[0]),upper[1],upper[2]]}
    return out

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('archive',type=Path);ap.add_argument('output',type=Path);args=ap.parse_args()
    with localcontext() as ctx:
        ctx.prec=64
        data=audit(args.archive)
        args.output.write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
