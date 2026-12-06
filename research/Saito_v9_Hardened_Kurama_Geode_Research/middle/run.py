"""Complete six-frame first-owner census, cubic rank and fixed lower-prime transitions."""
from pathlib import Path
from collections import Counter
from math import isqrt
import json, subprocess, tempfile,sys
HERE=Path(__file__).resolve().parent
def generate():
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'middle'
        subprocess.run(['c++','-O3','-std=c++17',str(HERE/'middle.cpp'),'-o',str(exe)],check=True)
        lines=subprocess.check_output([str(exe)],text=True).splitlines()
    frames=[Counter() for _ in range(6)];byq=[Counter() for _ in range(6)]
    rows=[];joined=[];joined_totals=[Counter() for _ in range(5)];examples=[]
    for line in lines:
        k,*vals=line.split();v=list(map(int,vals))
        if k=='META':carrier_count,prime_bank_max=v
        elif k=='C':
            f,q,kind,l,u,l12,e12,half,n=v;frames[f][kind]+=n;byq[f][q]+=n;rows.append(v)
            assert (l+u)%4==e12%4 and l12%4==l
        elif k=='J':
            f,old,new,l,u,u1,oq,q,n=v;assert (u+2)%4==u1 and (not oq or oq!=q)
            joined_totals[f][old,new]+=n;joined.append(v)
        else:examples.append(v)
    assert isqrt(407386990)<=prime_bank_max and carrier_count>0
    panels=[]
    for i,r in enumerate(frames):
        band=[q for q in range(150,299) if all(q%d for d in range(2,isqrt(q)+1))]
        assert len(band)==27 and set(byq[i])=={q for q in band if (407386980+2*i)%q}
        mid=sum(r[k] for k in range(2,7))
        panels.append(dict(evidence_class='complete_census',frame=i,raw=sum(r.values()),earlier_owner=r[7],LPF_eq_q_composite_cofactor=mid,
              LPF_eq_q_prime_cofactor=r[1],three_distinct=r[2],lower_repeat=r[3],upper_repeat=r[4],cube=r[5],P4=r[6]))
        assert panels[-1]['raw']==r[7]+mid+r[1]
    assert [sum(r[k] for r in panels) for k in ('raw','earlier_owner','LPF_eq_q_composite_cofactor','LPF_eq_q_prime_cofactor')]==[5507069,4113695,478631,914743]
    for i,j in enumerate(joined_totals):
        assert sum(v for (a,b),v in j.items() if 2<=a<=6)==panels[i]['LPF_eq_q_composite_cofactor']
        assert sum(v for (a,b),v in j.items() if 2<=b<=6)==panels[i+1]['LPF_eq_q_composite_cofactor']
    return dict(evidence_class='complete_census',carrier_count=carrier_count,prime_bank_max=prime_bank_max,
          frames=panels,joins=[[[a,b,v] for (a,b),v in sorted(c.items())] for c in joined_totals],
          codes=['outside','peak_q_times_prime','three_distinct','lower_repeat','upper_repeat','cube','P4','earlier','PA'],
          chiral_pronic_mod12_rows=rows,owner_chiral_transition_rows=joined,examples=examples)
if __name__=='__main__':
    r=generate();p=HERE/'receipt.json'
    if '--write' in sys.argv:p.write_text(json.dumps(r,separators=(',',':'))+'\n')
    else:assert r==json.loads(p.read_text())
    print('Cubic cofactor species, all three disjoint outcomes, six frames and five shared-prime joins.')
