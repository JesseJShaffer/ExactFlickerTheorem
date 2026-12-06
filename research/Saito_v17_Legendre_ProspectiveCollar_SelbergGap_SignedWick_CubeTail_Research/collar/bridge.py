"""Contract the weighted charge on each mixed column and target."""
from receiver import *
from logs_v16 import log_interval,SCALE
sys.path.insert(0,str(ROOT/'selberg_w2'))
from exact import fit

def read_primal(file):
    obj=json.loads(file.read_text())
    while 'zero_from' in obj:
        obj=json.loads((file.parent/obj['zero_from']).read_text())
    return {int(k):Fraction(t) for k,t in obj['x'].items()}

@cache
def charge(n,w,k):
    if k>0:return (Fraction(),Fraction())
    d=-k
    den,lam=fit(isqrt(2*n//w),w)
    weight=Fraction(sum(lam.get(e,0) for e in divisors(d)),den)**2
    l,h=log_interval(n*n,d)
    return weight*Fraction(l,SCALE),weight*Fraction(h,SCALE)

def bridge():
    result=[]
    src=json.loads((ROOT/'receipts/selberg_majorants.json').read_text())['weighted_bridge']
    budgets={(r['N'],r['base']):int(r['B_safe_lower_ticks_2^-66']) for r in src}
    for n in (128,256,512,1024,2048):
      for w in [2,6,30]:
        b=Fraction(budgets[n,w],QLOG)
        for kind,p in (('SYM',16),('BUF',4)):
            f=BASE/'witnesses'/f'{n}_{w}_{kind}_{p}.json'
            if not f.exists():continue
            law=read_primal(f);inc=Fraction(json.loads(f.read_text())['receipt']['minimum'])
            mass=sum(v*charge(n,w,k)[0] for k,v in law.items())
            o={'N':n,'W':w,'kind':kind,'parameter':p,'target_label_queries':0,
               'incidence_min':str(inc),'witness_lower_charge':str(mass),'required_charge':str(b)}
            if mass>=b:o.update(status='EXACT_UNCHANGED',bridge_min=str(inc))
            else:
                # A failed candidate alone gives no decision on the optimum.
                o.update(status='INCUMBENT_FAILS_INEQUALITY')
            result.append(o)
    (BASE/'bridge_results.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
    return result
if __name__=='__main__':
    z=bridge();print([(r['N'],r['W'],r['kind'],r['status']) for r in z])
