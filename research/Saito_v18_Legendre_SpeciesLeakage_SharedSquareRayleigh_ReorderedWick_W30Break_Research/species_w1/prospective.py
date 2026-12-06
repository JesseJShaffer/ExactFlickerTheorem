"""Independently verify all four stage minima and test one invalid species witness."""
from cert import *
from copy import deepcopy
def run():
    rows=[]
    for n in (512,1024,2048,4096,8192,16384,32768):
        for w in (2,6):
            for k in (2,3,4):
                data=prep(n,w,k);steps=[]
                for stage in range(4):
                    p=wpath(n,w,k,stage)
                    o=json.loads(p.read_bytes());lo,hi=evaluate(data,stage,o)
                    assert lo==hi
                    steps.append({'lower':str(lo),'upper':str(hi) if hi is not None else None,'sharp':hi==lo})
                rows.append(dict(N=n,W=w,k=k,stages=steps,rank_lift_cap=data[-1],target_label_queries=0))
    dump(ROOT/'receipts/w1_crimp.json',dict(evidence_class='CERTIFIED_FINITE',rows=rows,labels=['incidence','prime slice caps','shared square','quotient rank zero shifted species cap']))
    data=prep(1024,6,3);z=json.loads((HERE/'forecast_proofs/1024_6_3_1.json').read_bytes())
    lo,hi=evaluate(data,1,z);assert hi==lo
    idx=next(str(int(data[3][j])) for j in data[5] if str(int(data[3][j])) in z['x'])
    old=F(z['x'][idx]);z=deepcopy(z);z['x'][idx]=str(F(old.numerator+1,old.denominator))
    try:evaluate(data,1,z)
    except AssertionError:pass
    else:raise ValueError('invalid P2_mix mass accepted')
    dump(ROOT/'receipts/w1_mutation.json',dict(evidence_class='CERTIFIED_FINITE',N=1024,W=6,k=3,stage=1,head=-int(idx),correct_mass=str(old),altered_mass=z['x'][idx],baseline=str(lo),rejected=True,bounds_emitted=0))
if __name__=='__main__':run()
