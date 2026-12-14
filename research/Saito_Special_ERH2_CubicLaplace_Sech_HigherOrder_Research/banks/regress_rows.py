"""One-family extraction of the archived case driver; original interval and search code."""
import sys,json
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
sys.path.insert(0,sys.argv[1])
from optimize import Context,H,U6,F,ceil,exact_end,witness
def row(z):
    c=Context(z['D'],z['theta2']);fam='K2';s,mix=c.propose(fam)
    beta=max(H,c.qbeta(s,mix))
    if beta==H:
        strong,kind=c.centered_margin(fam,2)
        if exact_end(c.target(strong,H,kind,2)-c.detail(strong,kind),0)>exact_end(c.target(s,H,mix,2)-c.detail(s,mix),0):
            s,mix=strong,kind
    upper=min(U6,max(500000,ceil(beta,U6)+int(beta>H)))
    beta_w=F(min(upper,999999),U6);pair=witness(c,s,mix,beta_w,2)
    lower=500000
    if upper>500000:
        for gap in (4,10,20,50,100,500,1000,2500,5000,10000,25000,50000,100000,200000,500000):
            b=max(500000,upper-gap)
            if b==500000:break
            if c.prove_no(fam,F(b,U6)):
                lower=b;break
    s,mix=c.centered_margin(fam,1);central=witness(c,s,mix,H,1)
    status='excluded' if central['margin_1e12'][0]>0 else ('infeasible_on_continuous_domain' if c.prove_no(fam,H,1)else 'no_witness_found')
    rebuilt=dict(pair_beta_1e6=[lower,upper],pair=pair,central=central,central_test=status)
    assert rebuilt==z['K2'],(z['D'],z['X'],rebuilt,z['K2'])
    return dict(D=z['D'],theta2=z['theta2'],X=z['X'],K2=rebuilt)
if __name__=='__main__':
    rs=json.loads((Path(sys.argv[1])/'operators.json').read_bytes())['rows']
    with ProcessPoolExecutor(max_workers=2) as pool:result=list(pool.map(row,rs))
    Path(sys.argv[2]).write_text(json.dumps(dict(evidence_class='CERTIFIED_FINITE',rows=result,exact_parity=len(rs)),sort_keys=True,separators=(',',':'))+'\n')
