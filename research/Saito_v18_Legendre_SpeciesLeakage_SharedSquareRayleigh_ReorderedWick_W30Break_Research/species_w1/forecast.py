"""Generate the prospective crimp forecast from a finite set of rational certificates."""
from cert import *

def run():
    out=[]
    for n in (1024,4096,8192,16384,32768):
        for w in (2,6):
            for k in (2,3):
                data=prep(n,w,k);line=dict(N=n,W=w,k=k,supported_divisor_horizon=2*n)
                for stage,label in ((1,'prime_slice'),(2,'joint_shared_square'),(3,'shift_lift')):
                    z=json.loads((HERE/'forecast_proofs'/wpath(n,w,k,stage).name).read_bytes())
                    lo,hi=evaluate(data,stage,z)
                    assert lo==hi
                    line[label]={'lower':str(lo),'upper_from_primal':str(hi) if hi is not None else None,'exact_minimum':lo==hi}
                out.append(line)
    dump(ROOT/'forecasts/F1.json',dict(name='F1',evidence_class='PROSPECTIVE_SEALED',target_label_queries=0,
        accepted_log_precision=192,rows=out,certification='prime slices, standard shared square upper price, then rank-zero degree-two Geode shift on each small-prime quotient'))
if __name__=='__main__':run()
