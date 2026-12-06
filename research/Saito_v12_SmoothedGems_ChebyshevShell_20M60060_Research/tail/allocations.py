"""Bound the native signed receiver over its shared cofactor-label polytope.

The finite allocation, first-incidence forecast, and rational first-zero certificate
retain their v11 definitions. Physical geometry and truth staging are supplied by v12.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from model import small_mask
from predictors import source_bank, make_forecasts
from prices import BITS
from rational_lp import laminar_rational, critical
PART = FULL = "CERTIFIED_FINITE"
NATIVE=(-2,-1,1,2,1,-1)
PARITY=(1,-1,1,-1,1,-1)
PROJECTIONS={"native/unit":(1,0,0),"native/bits":(1,0,1),"lambda37_66/unit":(37,66,0),"lambda37_66/bits":(37,66,1)}

def structure(src,tar,C):
    h=max(src['h'],tar['h']);P=source_bank(C)[1];start=P*P;mask=small_mask(C,h)
    atoms=[];forced=[];counts=Counter();empty=(0,0,0,0,6)
    def key_of(b):
        a=src['co'].get(b,empty);z=tar['co'].get(b,empty)
        return (b.bit_length()-1,b%4,b%12,7*a[4]+z[4])
    for b in range(2,h+1):
        if mask[b]:continue
        a=src['co'].get(b,empty);z=tar['co'].get(b,empty)
        value=tuple(x-y for x,y in zip(a[:4],z[:4]))
        if b<start:forced.append(value);continue
        key=key_of(b);atoms.append((b,key,value))
        for depth in range(5):counts[key[:depth]]+=1
    data=dict(h=h,P=P,start=start,atoms=atoms,forced=forced,counts=counts,key_of=key_of)
    data['means'],data['bounds'],data['predictor_proof']=make_forecasts(data,C)
    return data

def price_errors(src,tar,coeff,bit,truth=False):
    if not bit:return [0,0]
    index=2+3*int(truth);lo=hi=0
    for i,w in enumerate(coeff):
        a=src['bins'][i][index];b=tar['bins'][i][index]
        lo+=min(w,0)*b-max(w,0)*a;hi+=max(w,0)*b-min(w,0)*a
    return [lo,hi]

def project(src,tar,data,nn,dd,bit,predictor,r0):
    coeff=[nn*x+dd*y for x,y in zip(NATIVE,PARITY)]
    den=(nn+dd)*(BITS if bit else 1)
    def value(row):return nn*row[bit]+dd*row[bit+2]
    fixed=sum(w*(tar['bins'][i][bit]-src['bins'][i][bit]) for i,w in enumerate(coeff))+sum(value(v) for v in data['forced'])
    errors=price_errors(src,tar,coeff,bit)
    groups=[defaultdict(Counter) for _ in range(5)]
    for _,key,row in data['atoms']:
        for depth in range(5):groups[depth][key[:depth]][value(row)]+=1
    count=data['counts'];means=data['means'][predictor];bounds=data['bounds'][predictor]
    def estimate(depth,delta=None,negative=False):
        if not data['atoms']:return Q(fixed+errors[int(negative)])
        if depth==0:limits={():[Q(0),Q(count[()])]}
        else:
            limits={k:list(v) for k,v in bounds.items() if len(k)<=depth}
            if delta is not None:
                for key in limits:
                    radius=delta*count[key]+(r0 if len(key)==4 else 0)
                    limits[key]=[max(limits[key][0],means[key]-radius),min(limits[key][1],means[key]+radius)]
        return fixed+laminar_rational(groups[depth],limits,negative)+errors[int(negative)]
    layers={}
    for label,depth in [('L0',0),('L1',1),('L2',3),('L3',4)]:
        layers[label]=dict(evidence_class=PART,at_center=[str(estimate(depth,Q(0),s)/den) for s in (False,True)],source_valid_enclosure=[str(estimate(depth,None,s)/den) for s in (False,True)])
    previous=list(map(Q,layers['L0']['at_center']))
    for label in ('L1','L2','L3'):
        now=list(map(Q,layers[label]['at_center']));assert previous[0]<=now[0]<=now[1]<=previous[1];previous=now
    crossing=critical(lambda delta:estimate(4,delta)/den)
    crossing.update(evidence_class=PART,conditional_phase_boxes=bool(data['atoms']),r0=r0)
    return dict(evidence_class=PART,denominator=den,fixed_numerator=fixed,price_error_numerators=errors,layers=layers,critical_tolerance=crossing)

def build_case(request):
    base,head,src,tar,C=request
    data=structure(src,tar,C)
    series={pred:{str(r0):{name:project(src,tar,data,*params,pred,r0) for name,params in PROJECTIONS.items()} for r0 in (0,1)} for pred in ('A','B')}
    leaf=[n for k,n in data['counts'].items() if len(k)==4]
    case=dict(evidence_class=PART,source=base,target=tar['n'],W=head,C=C,P=data['P'],
        max_cofactor=data['h'],unresolved_floor=data['start'],unresolved_slots=len(data['atoms']),
        predictor_proof=data['predictor_proof'],leaf_size_counts=dict(microscopic=sum(n<=5 for n in leaf),small=sum(n<10 for n in leaf),bulk=sum(n>=10 for n in leaf)),
        forecasts={pred:[dict(evidence_class=PART,key=list(k),slots=data['counts'][k],center=str(v)) for k,v in sorted(means.items())] for pred,means in data['means'].items()},series=series)
    del data['key_of']
    return case,(src,tar,data)

