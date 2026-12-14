"""Evaluate already certified optimal collar primal laws against the frozen F3 selectors."""
from atlas import seal
from model import *
def run():
    seal()
    table=json.loads((ROOT/'forecasts/F3.json').read_bytes())['rows'];out=[]
    for p in table:
        n=p['N'];w=p['base']
        if n<512 or w not in (2,6):continue
        den=int(p['selector_den']);amp=[0]*(n+1);s=ex.Support(n)
        for e,c in zip(p['basis'],p['selector_numerators']):
            for j in range(e,n+1,e):amp[j]+=int(c)
        glo,ghi=map(int,p['G_joint_interval_tick66']);glo=F(glo,1<<66);ghi=F(ghi,1<<66)
        L=ex.ln(n*n)
        co={d:(F(amp[d]**2*(L[0]-ex.ln(d)[1]),ex.S*den**2),F(amp[d]**2*(L[1]-ex.ln(d)[0]),ex.S*den**2)) for d in range(2,n+1) if amp[d]}
        for k in (2,3,4):
            z=json.loads((HERE/'witnesses'/f'{n}_{w}_{k}_3.json').read_bytes())
            x={-int(key):F(t) for key,t in z['x'].items() if int(key)<-1}
            lo=sum((x.get(d,0)*v[0]for d,v in co.items()),F());hi=sum((x.get(d,0)*v[1]for d,v in co.items()),F())
            assert hi<=glo
            out.append(dict(N=n,W=w,k=k,incumbent_minimum=z['x'].get('-1','0'),F3_selector=p['weight_witness'],
                            F3_G_interval_ticks66=p['G_joint_interval_tick66'],law_cost_ticks66=[lo*(1<<66)//1,-(-hi*(1<<66)//1)],
                            same_certified_optimum=hi<=glo,positive_cost_excess=lo>ghi))
    dump(ROOT/'receipts/w1_F3_coupling.json',dict(evidence_class='CERTIFIED_FINITE',target_label_queries=0,rows=out,
            comparison='cost upper endpoint of the feasible optimal collar law vs lower endpoint of the F3 cost LP optimum; F3 selectors and witnesses were fixed before opening'))
if __name__=='__main__':run()
