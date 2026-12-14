"""Produce the two commitments from prospective incidence receipts and the
two prospective raw-budget bounds. F2 is a class prediction, not an optimum."""
from receiver import BASE,ROOT
import json
from pathlib import Path
def dump(p,o):
    p.write_text(json.dumps(o,separators=(',',':'))+'\n')
def run():
    dest=ROOT/'forecasts';dest.mkdir(exist_ok=True)
    out=[]
    for n in (512,1024,2048,4096,8192,32768):
        for w in (2,6):
            for k,p in [('SYM',16),('BUF',4)]:
                f=BASE/'witnesses'/f'{n}_{w}_{k}_{p}.json'
                d=json.loads(f.read_text())['receipt'];assert d['status']=='EXACT'
                out.append({**d,'witness':'collar/witnesses/'+f.name})
    dump(dest/'F1.json',{'forecast':'F1','target_label_queries':0,'evidence_class':'exact_rational_LP','cells':out})
    # HERON: mid-bracket proxy is affordable in both nonphysical relaxations.
    # Forecasts label the two classes even if the final, true-budget test fails.
    from fractions import Fraction
    own=json.loads((BASE/'heron_raw_budget.json').read_text())
    oth=json.loads((BASE/'refined_raw_budget.json').read_text())
    lo=max(Fraction(own['B_safe_interval'][0]),Fraction(oth['raw_B_interval'][0]))
    hi=min(Fraction(own['B_safe_interval'][1]),Fraction(oth['raw_B_interval'][1]))
    assert lo<266970<hi
    dump(dest/'F2.json',{'forecast':'F2','target_label_queries':0,'N':32768,'W':6,'cap_family':'Heron3',
        'evidence_class':'preregistered_class_prediction','raw_budget_enclosure':[str(lo),str(hi)],
        'prospective_proxy_budget':'266970','outcomes':{'T2_OMEGA3':'finite_below_2','T2_BUF(4)':'finite_below_2'},
        'basis':'Both inner-model proposals were below 2 at the interior proxy budget. Exact class acceptance requires rational law verification at the true budget or an enclosure covering it.'})
if __name__=='__main__':run()
