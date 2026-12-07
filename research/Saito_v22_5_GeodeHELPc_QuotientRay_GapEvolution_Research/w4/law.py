"""Run 39C W4. Each public decimal is a display of integer/rational arithmetic."""
from fractions import Fraction as F
from pathlib import Path
from math import gcd,prod
from functools import lru_cache
from zipfile import ZipFile
from io import BytesIO,StringIO
from statistics import median
import csv,json,sqlite3
from exact import S,ln,lnbox,sqrt,show,inverse,exp_integer
ROOT=Path(__file__).resolve().parents[1]
def avg(a):return sum(a,F(0))/len(a)
def sg(g):
    val=F(1);m=g
    while m%2==0:m//=2
    p=3
    while p*p<=m:
        if m%p==0:
            val*=F(p-1,p-2)
            while m%p==0:m//=p
        p+=2
    return val*(F(m-1,m-2) if m>1 else 1)
def b2n(n):
    k=n.bit_length()-1;return k+F(n-(1<<k),1<<k)
def b2(s):
    s=F(s);return b2n(s.numerator)-b2n(s.denominator)
def B(n,s):return b2n(n)-b2n(n.bit_length())+b2(s)/2
def data():
    with ZipFile(ROOT/'inputs/Saito_v22_5_Companion_Resources_Bundle.zip') as z:
        def read(f):return z.read(next(n for n in z.namelist() if n.endswith('/'+f))).decode()
        with sqlite3.connect(':memory:') as db:
            db.executescript(read('allgaps.sql'))
            table={int(g):(int(p),bool(m)) for g,p,m in db.execute("select gapsize,startprime,ismax from gaps where isfirst='F' and gapsize%2=0 and gapcert='C' and primecat='C'")}
        ctrl=list(csv.DictReader(StringIO(read('rsc_two_pattern_full_audit.csv'))))
    return table,ctrl
def corr(x,y):
    mx,my=avg(x),avg(y);vx=sum((t-mx)**2 for t in x);vy=sum((v-my)**2 for v in y)
    c=sum((t-mx)*(v-my) for t,v in zip(x,y));a=c/vx
    return dict(n=len(x),pearson=show(c/sqrt(vx*vy)),OLS_slope=show(a),OLS_intercept=show(my-a*mx),R_squared=show(c*c/(vx*vy)))
def first_bin(n,s,g,offset,upper=False):
    """Find first p in the binade with B(p)+offset above sqrt(256g/123)."""
    lo=1<<(n-1);size=lo;target=F(256*g,123);c=B(lo,s)+offset
    def test(i):
        t=c+F(i,size)
        return t>=0 and (t*t>target if upper else t*t>=target)
    if not test(size-1):return lo+size
    if test(0):return lo
    # Integer square-root gives a rational lower guess; final predicate is exact.
    j=max(0,min(size-1,int((sqrt(target)-c)*size)))
    while j>0 and test(j-1):j-=1
    while not test(j):j+=1
    return lo+j
def dy(g,s,offset=F(-19,8)):
    target=F(g*256,123);ans=[]
    for n in range(4,150):
        base=1<<(n-1)
        c=B(base,s)+offset;d=B(2*base-1,s)+offset
        if d<0 or (c>0 and c*c>target) or d*d<target:continue
        ans.append(first_bin(n,s,g,offset))
    if not ans:raise ValueError('root outside binade search')
    return ans
def dyband(g):
    s=sg(g);out=[]
    for n in range(4,170):
        l=first_bin(n,s,g,4);u=first_bin(n,s,g,-5,True)-1
        if l<=u:
            if out and out[-1][1]+1==l:out[-1][1]=u
            else:out.append([l,u])
    return out
def fit(rows,j):
    x=[r['x'] for r in rows];y=[r['w'+str(j)] for r in rows]
    mx,my=avg(x),avg(y);a=sum((q-mx)*(v-my) for q,v in zip(x,y))/sum((q-mx)**2 for q in x)
    return a,my-a*mx
@lru_cache(maxsize=None)
def inv_mid(rhs,j):
    l,h=inverse(rhs,j);return (l+h)/2
def base(g,name,model):
    s=sg(g);x=sqrt(g);logS=ln(s)/2
    if name=='W1':return inv_mid(x+2-logS,1)
    if name=='B1':return ln(dy(g,s)[0])
    if name=='W2_reg':return inv_mid(model[0]*x+model[1]-logS,2)
    return inv_mid(x+model[2]-logS,2)
def study(train,test):
    a,b=fit(train,2);c=median([r['w2']-r['x'] for r in train]);model=(a,b,c)
    result={};pred={};target_addresses=[]
    for name in ['W1','B1','W2','W2_reg']:
        offset=median([r['u']-base(r['g'],name,model) for r in train if r['rec']])
        vals=[base(r['g'],name,model)-r['u'] for r in test]
        result[name]={'raw_MAE_log':show(avg(list(map(abs,vals)))),'record_adjusted_MAE_log':show(avg([abs(v+offset) for v in vals])),'offset_log':show(offset)}
        pred[name]=[show(r['u']+v) for r,v in zip(test,vals)]
    if train[-1]['g']==1584 and all(r['g']>1584 for r in test):
        for row in test:
            g=row['g'];s=sg(g)
            target_addresses.append(dict(g=g,observed_first=row['p'],catalog_maximal=row['rec'],
                B1_integer_crossings=dy(g,s),
                W1S_raw_start=exp_integer(base(g,'W1',model)),
                W2S_refit_raw_start=exp_integer(base(g,'W2_reg',model)),
                W2S_fixed_raw_start=exp_integer(base(g,'W2',model))))
    return {'integer_start_inversions_post1584':target_addresses,'n':len(test),'widths':[r['g'] for r in test], 'model_scores':result,'unadjusted_ln_start_predictions':pred}
def run():
    table,control=data()
    allrows={}
    for g,(p,r) in sorted(table.items()):
        if g<12:continue
        u=ln(p);x=sqrt(g);s=sg(g);w1=u-ln(u)+ln(s)/2;w2=w1-ln(u);dyadic=B(p,s)
        allrows[g]=dict(g=g,p=p,u=u,x=x,rec=r,w1=w1,w2=w2,b=dyadic,d=w1-x)
    rows=[allrows[g] for g in range(12,1585,2)];assert len(rows)==len(control)==787
    physical=json.loads((ROOT/'receipts/w4_control_census.json').read_text())['K_T_P_by_window']
    physical_by_g={row[0]:row for row in physical}
    failures=[[],[]];cmap={}
    for r,c in zip(rows,sorted(control,key=lambda t:int(t['g']))):
        g=r['g'];assert g==int(c['g'])
        _,h,k,T,P,delta_num,delta_den=physical_by_g[g]
        assert (h,k,P)==tuple(map(int,(c['H'],c['K'],c['ctrl_primes_found'])))
        legacy=F(c['d_K_all'])
        assert abs(2*k-2*h*legacy-T)<=F(h,10**6) and 0<=P<=T<=2*h
        d0=F(k,h)-F(T,2*h);d1=F(k,h)-F(T-P,2*h);cmap[g]=(d0,d1);assert d1==F(delta_num,delta_den)
        for j,m in enumerate((4,2)):
            if not F(123,256)*(r['b']-5)**2<=g<=F(123,256)*(r['b']+m)**2:failures[j].append(g)
    post=[r for r in rows if r['g']>=500]
    def stat(a):
        # Quantize descriptive statistics to 144 fractional bits. Envelope tests above stay exact.
        a=[F((q*S).__floor__(),S) for q in a]
        m=avg(a);v=sum((q-m)**2 for q in a)
        return dict(n=len(a),mean=show(m),std_population=show(sqrt(v/len(a))),std_sample=show(sqrt(v/(len(a)-1))))
    ratios={}
    for name in ('dyadic','analytic'):
        a=[F(r['g'])/(F(123,256)*(r['b']-F(19,8))**2 if name=='dyadic' else (r['w1']-2)**2) for r in post]
        ratios[name]=stat(a)
    shift={s:stat([r['d'] for r in post if r['rec']==v]) for s,v in [('maximal',True),('non_maximal',False)]}
    slope={n:{j:show(fit(ss,j)[0]) for j in (1,2)} for n,ss in [('12_800',[r for r in rows if r['g']<=800]),('802_1584',[r for r in rows if r['g']>=802])]}
    stats={}
    for n,group in [('all',rows),('g500p',post)]:
        stats[n]={}
        for j,k in enumerate(['legacy','repaired']):
            xs=[cmap[r['g']][j] for r in group];ys=[r['d'] for r in group]
            stats[n][k]=corr(xs,ys)
    gr=[cmap[r['g']][1] for r in rows];m=avg(gr);v=sum((t-m)**2 for t in gr)/(len(gr)-1)
    scored=study([r for r in rows if r['g']<=154],[r for r in rows if 154<r['g']<=540 and r['rec']])
    post28=study(rows,[r for g,r in allrows.items() if g>1584])
    held=study([r for r in rows if r['g']%5],[r for r in rows if not r['g']%5])
    g=1586;s=sg(g);x=sqrt(g);half=ln(s)/2
    lower,upper=min(r['d'] for r in rows),max(r['d'] for r in rows)
    a,b=fit(rows,2);w2=inv_mid(a*x+b-half,2);vv=sqrt(avg([(r['w2']-a*r['x']-b)**2 for r in rows]))
    wb=[exp_integer(inverse(x+t-half,1)[i])+i for i,t in enumerate((lower,upper))]
    dyset=dyband(g);center=dy(g,s)
    real={'W1_empirical_delta_range_ln':[show(lower),show(upper)],'W1S_range_start':wb,'B1_envelope_components':dyset,
          'W1S_center_start':exp_integer(inv_mid(x+2-half,1)),'B1_center_starts':center,
          'W2S_refit_center':exp_integer(w2),'W2S_transported_rms':[exp_integer(inv_mid(a*x+b+t-half,2)) for t in (-vv,vv)]}
    public=dict(rsc_11_repaired_rough_excess=dict(mean=show(m,4),t_stat=show(m/sqrt(v/len(gr)),2),pos_count=sum(z>0 for z in gr),total=len(gr)),
      law12_dyadic_exact_envelope_contiguous=dict(m5_p4_pass=len(rows)-len(failures[0]),m5_p2_pass=len(rows)-len(failures[1]),total=len(rows)),
      law12_slope_W1S_802_1584=slope['802_1584'][1],law12_post500_ratio_dyadic={'mean':ratios['dyadic']['mean'],'std':ratios['dyadic']['std_population']},
      law12_repaired_dK_shielding_audit={f'corr_{n}_delta_W1S_vs_repaired_dK':stats[n]['repaired']['pearson'] for n in stats},
      g1586_prospective_comparison=dict(W_2S_mae_28=scored['model_scores']['W2']['record_adjusted_MAE_log'],W_1S_mae=scored['model_scores']['W1']['record_adjusted_MAE_log'],B1_dyadic_mae=scored['model_scores']['B1']['record_adjusted_MAE_log'],g1586_window_W1S_B1=[max(wb[0],dyset[0][0]),min(wb[1],dyset[-1][1])]),uncollapsed_species_14_and_010_013_carriers_present=True)
    out=dict(public=public,law12_ratios=ratios,shift=shift,slope=slope,ols_shielding=stats,failures=failures,
             strict28_train_154=scored,post1584_train_1584=post28,heldout_width_multiple_5=held,target=real,
             inverse_convention='W1 raw shift 2, B1 raw shift 19/8. If two binades solve the same B1 target use earlier start; store all roots for target 1586. Matched calibration adds median earlier-record log-start offset. W2 baseline includes its earlier-record offset. Post1584 rows contain 28 available F-flag firsts, distinct from the 28 strict earlier test records. Empirical target intersection uses W1 historical min/max delta and B1 empirical -5,+4 envelope.')
    output=ROOT/'receipts/w4_law12.json';output.write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
    print(public);print(post28['model_scores']);print(real)
if __name__=='__main__':run()
