"""Directed-free support-plane certificates across the complete one-shell head range."""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import json
from core import Domain,Data,Window,linear_tree,closure,primes
HERE=Path(__file__).resolve().parent
def main():
    D=Domain(16384,8192);rows=[]
    for f in ('W0','W1'):
        w=Window(8192,1,0,f);a=Data(D,{t:w.parts(t)[0] for t in D.sub})
        bounds=[None]*len(D.ps)
        for path in sorted(HERE.glob('tangent_'+f+'_*.dat')):
            s={int(t):v for t,v in json.loads(path.read_bytes()).items()}
            A=1<<28;assert all(abs(v)<=A for v in s.values())
            weights={v:D.sign[v]*D.scale[v]*(A*a.W-sum(s.get(t,0)*a.cost[t] for t in D.div[v])) for v in D.sign}
            sup=linear_tree(a,weights);assert closure(D,sup)
            S=weights[1]
            for i,p in enumerate(D.ps):
                S+=sum(weights[v] for v in D.groups[p] if v in sup)
                if bounds[i] is None or S<bounds[i]:bounds[i]=S
        h=sha256()
        for v in bounds:
            b=abs(v).to_bytes(max(1,(abs(v).bit_length()+7)//8),'big')
            h.update(bytes([int(v<0)]));h.update(len(b).to_bytes(4,'big'));h.update(b)
        last=max(i for i,v in enumerate(bounds) if v>0);end=D.ps[last+1]-1
        rows.append({'window':f,'upper_cutoff':end,'first_head_after':D.ps[last+1],
            'best_later_upper_count':str(F(max(bounds[last+1:]),D.P*w.peak*A)),
            'complete_slope_receiver_sha256':h.hexdigest(),'prefixes':len(D.ps)})
    (HERE/'plateau.json').write_text(json.dumps({'evidence_class':'CERTIFIED_FINITE','rows':rows},sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
