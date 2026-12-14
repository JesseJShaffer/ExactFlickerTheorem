from core import *
from fractions import Fraction as F
import ast
from collections import Counter

def data(n):return json.loads((ROOT/'results'/f'{n}.json').read_text())
def first(x,ps):
    for p in ps:
        if p*p>x:break
        if x%p==0:return p
    return 0

def main():
    ps=[]
    for j in range(2,31623):
        ok=True
        for p in ps:
            if p*p>j:break
            if j%p==0:ok=False;break
        if ok:ps.append(j)
    checks=rankchecks=credits=0
    for r in data('bilateral')['rows']:
        E,a,z,h=(r[k] for k in ('E','a','b','head'));pairs=[];late=[p for p in ps if p>h];head=[p for p in ps if p<=h]
        for x in range(a,z+1):
            if any(x%p==0 or (E-x)%p==0 for p in head):continue
            L=first(x,ps);U=first(E-x,ps);pairs.append((L,U))
            for y,q,V in ((x,L,z),(E-x,U,E-a)):
                if not q:continue
                rank=0;prod=1
                for p in late:
                    if p==q:continue
                    if prod*p>V//q:break
                    prod*=p;rank+=1
                n=y//q;count=0
                for p in ps:
                    if p*p>n:break
                    if n%p==0:
                        if p!=q:count+=1
                        while n%p==0:n//=p
                if n>1 and n!=q:count+=1
                assert count<=rank;rankchecks+=1
        assert len(pairs)==r['R'] and sum(not(p or q) for p,q in pairs)==r['PA_PA']
        for row in r['rows']:
            c=row['cut'];surv=[(p,q) for p,q in pairs if not(0<p<=c or 0<q<=c)]
            assert len(surv)==row['supply'];assert sum(p>c for p,q in surv)==row['owner_L'];assert sum(q>c for p,q in surv)==row['owner_U'];checks+=1
            for k in row['prefix_credits']:
                assert k['credit']==sum(c<p<=k['d'] and c<q<=k['d'] for p,q in surv);credits+=1
    cosmic=0
    for U in (10**6,10**9,10**12,63**8,64**8,10**18,10**24):
        for A in (24,210,2310,30030):
            for x in (U-1,U,U+1):
                for p in (3,5,7,11):
                    assert qrmul(A,grid(A,x),grid(A,p))==grid(A,x*p)
                    assert reflect(A,3*U,x)==grid(A,3*U-x)
                    for d in (2,6,30):assert shear(x,p,d)==divmod(x,p*d)
                    assert pulse(p,2,x)==int(x%(p*p)==0);cosmic+=1
        z=root(U);assert U//((z+1)*(z+1))==0
    g=data('geode');euler=major=0
    from geode_tree import profiles,degree,forest
    for m in profiles(4,10):
        D=degree(m,(2,3,4,5));f=sum(m);assert (2+D-f)-(1+D)+f==1;euler+=1
    a=F(101,2304);bb=F(25,55296);p=F(1)
    for n in range(1,17):
        term=sum(F(forest((i,n-i),(2,3),1))*a**i*bb**(n-i) for i in range(n+1));p+=term*2**n;assert p<=2;major+=1
    hidden=[]
    for row in g['live']['chiral']+g['live']['shadow']:
        n=1+sum(abs(v) for v in row['signed_arity_masses'].values())+abs(row['M1']);d=n-row['M1'];assert d>0 and row['T']==0
        hidden.append({'A':row['A'],'p':row.get('p',0),'normalizer':n,'G_num':n,'G_den':d,'M1':row['M1']})
    er=data('erh');old=json.loads((ROOT/'inputs/v30_erh_reference.json').read_text());comp=[]
    for r in er['rows']:
        v=next((v for v in old['rows'] if v['D']==r['D']),None)
        if v:
            for k in r['px']:
                p=next(x['M_val_pincer'] for x in v['px'] if x['k']==k['k']);lo=F(p['lo_rat']['num'],p['lo_rat']['den']);hi=F(p['hi_rat']['num'],p['hi_rat']['den']);l,u=[F(x,r['scale']) for x in k['margin_ticks']]
                assert max(l,lo)<=min(u,hi)
                ratio=(hi-lo)/(u-l);comp.append({'D':r['D'],'k':k['k'],'width_ratio_floor':ratio.numerator//ratio.denominator})
    astrows=[]
    for name in ['core.py','bilateral31.py','strip31.py','spectral31.py','erh31.py','geode31.py','geode_tree.py','audit31.py']:
        t=ast.parse((ROOT/name).read_text());c=Counter()
        for n in ast.walk(t):
            if isinstance(n,ast.Div):c['true_division']+=1
            if isinstance(n,ast.Pow):c['power_operator']+=1
            if isinstance(n,(ast.Import,ast.ImportFrom)) and (getattr(n,'module','')=='fractions' or any(a.name in ('math','fractions','decimal','numpy','mpmath','sympy') for a in n.names)):c['restricted_import']+=1
            if isinstance(n,ast.Constant) and isinstance(n.value,float):c['float_literal']+=1
        astrows.append({'file':name,'findings':dict(c)})
    save('audit',{'independent_cut_rows':checks,'independent_credit_rows':credits,'cofactor_rank_checks':rankchecks,'cosmic_coordinate_controls':cosmic,'euler_grade_checks':euler,'finite_positive_majorant_controls':major,'hidden_normalized_readouts':hidden,'erh_width_comparison':comp,'ast_findings':astrows,'strict_NFF_pass':False,'full_native_liveness_gate_pass':False,'scope':'fresh prime source reference; exact finite controls; not official exhaustive NFF or full native-layer audit'})
    print('AUDIT',checks,credits,rankchecks,cosmic,euler,major,comp,flush=True)
if __name__=='__main__':main()
