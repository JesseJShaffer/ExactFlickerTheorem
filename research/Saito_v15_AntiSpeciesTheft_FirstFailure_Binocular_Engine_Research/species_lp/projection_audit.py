"""Reconstruct the three preflight prices by isolating both the band width and the power species."""
from fractions import Fraction as F
import json
from check import HERE,T,basis_dual,lower,floor
from model import Model
from specmodel import SpecModel
from groups import species


def projected(m,y,mode):
    n=m.n
    group={}
    for d in m.cost:
        tag=species(n)[d]
        j=min(n.bit_length()-2,d.bit_length()-1)
        if mode.startswith('coarse'):
            j=max(4,j)
        if mode=='coarse_global_PP' and tag=='PP':
            j=-1
        if mode=='fine_separate_power_of_two' and tag=='PP' and d%2==0:
            tag='Pow2'
        group.setdefault((tag,j),[]).append(d)
    model=SpecModel(n,'physical','GlobalSpec')
    model.names=list(group)
    model.band={d:i for i,ds in enumerate(group.values()) for d in ds}
    model.h=[sum((F(2*n,d)for d in ds),F())for ds in group.values()]
    model.cap_count=len(group)
    model.nr=model.nb+1+len(group)
    model.free=[True]*len(group)
    w=[max(F(),-v)for v in y[m.lrow+1:]]
    prices=[max(w[d-2]/m.cost[d]for d in ds)for ds in group.values()]
    price,_=lower(model,y[:m.lrow+1]+[-c for c in prices])
    return {'family':mode,'groups':len(group),'certified_lower_floor_ticks':floor(price*T)}


def main():
    rows=[]
    for n in (128,256,512):
        m=Model(n,'physical','T2','PW')
        doc=json.loads((HERE/'controls'/f'{n}_physical_T2_PW.json').read_bytes())
        y=basis_dual(m,doc)
        if 'alternate_dual' in doc:
            y=[F(doc['alternate_dual'].get(str(i),0))for i in range(m.nr)]
        values=[projected(m,y,k)for k in ('coarse_global_PP','coarse_banded_PP','fine_banded_PP','fine_separate_power_of_two')]
        rows.append({'N':n,'projections':values})
    (HERE/'projection_audit.json').write_text(json.dumps({'target_label_queries':0,'evidence_class':'CERTIFIED_FINITE','denominator':T,'rows':rows},sort_keys=True,separators=(',',':'))+'\n')

if __name__=='__main__':main()
