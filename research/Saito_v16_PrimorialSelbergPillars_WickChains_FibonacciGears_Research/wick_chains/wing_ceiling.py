"""Upper limits on the optimized wing-corrected W0-count certificate class."""
from pathlib import Path
from fractions import Fraction as F
import json
from core import Domain,Window,Data,untree,linear_tree,Center,raw_choice,greedy
HERE=Path(__file__).resolve().parent

def main():
    rows=json.loads((HERE/'chains.json').read_bytes())['rows']
    d=Domain(16384,8192);out=[]
    for row in rows:
        if (row['N'],row['M'])!=(8192,1) or not row['R']:continue
        name,R=row['window'],row['R'];w=Window(8192,1,R,name);parts={u:w.parts(u) for u in d.sub}
        a=Data(d,{t:b[0] for t,b in parts.items()});pos={v:d.sign[v]*parts[v][1] for v in d.sign}
        # For every pointwise wing majorant, its positive-wing mass dominates
        # the signed mass of any valid lower subtree, and is nonnegative.
        in_wing=linear_tree(a,pos);wing_floor=[];current=pos[1]
        for p in d.ps:
            current+=sum(pos[v] for v in d.groups[p] if v in in_wing)
            wing_floor.append(max(0,current))
        co=untree(row['lower_support']);best_hi=None
        hidx=d.ps.index(row['witness_head'])
        for j in range(7):
            # A tangent has global rather than local validity.
            which=hidx if j==0 else min(len(d.ps)-1,1+max((i for i,v in enumerate(best_hi) if v>0),default=0))
            if j in (1,3):co=greedy(a,j==3)
            if j==2:co=raw_choice(a)
            state=Center(a);state.flip(1,1)
            for p in d.ps[:which+1]:
                for v in d.groups[p]:
                    if v in co:state.flip(v,1)
            slope={t:(v>0)-(v<0) for t,v in state.b.items()}
            price={v:d.sign[v]*(d.scale[v]*(a.W-sum(slope.get(t,0)*a.cost[t] for t in d.div[v]))
                      +d.P*parts[v][2]) for v in d.sign}
            co=linear_tree(a,price);total=price[1];hi=[]
            for i,p in enumerate(d.ps):
                total+=sum(price[v] for v in d.groups[p] if v in co)
                hi.append(total-wing_floor[i]*d.P)
            best_hi=hi if best_hi is None else list(map(min,best_hi,hi))
        last=max(i for i,v in enumerate(best_hi) if v>0)
        upper=d.ps[last+1]-1 if last+1<len(d.ps) else d.cap
        assert upper>=row['cutoff']
        out.append(dict(window=name,R=R,achieved=row['cutoff'],upper=upper,
            max_later_score=str(F(max(best_hi[last+1:]),w.peak*d.P)) if last+1<len(d.ps) else None))
    (HERE/'wing_ceiling.json').write_text(json.dumps({'evidence_class':'CERTIFIED_FINITE','rows':out},sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
