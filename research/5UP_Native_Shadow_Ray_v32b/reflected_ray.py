#!/usr/bin/env python3
"""Reflect native rays directly into target time; no upper PA word used by producer."""
from native_ray import *

def main():
    P=seed(5039);A=5040;g=native(3,A,A,P);expected={(int(r['E']),r['policy'],int(r['target'])):r for r in csv.DictReader((ROOT/'native_binding_ledger.csv').open())};out=[];checks=Counter()
    for case in csv.DictReader((ROOT/'input_binding.csv').open()):
        E=int(case['E']);E0=E-12
        for label,L,U in [('parent',120,600),('child',60,660),('promoted',120,4920)]:
            donors=np.array([a for a in range(L|1,U,2) if get(g,a)[0]==0 and (E-a)%6 in (1,5)],dtype=np.int64)
            # At E0, reflected endpoint = A*t+r. For each p^e, its
            # future phase is exactly r+tA+6h (mod p^e).
            b0=E0-donors;h=np.arange(5,dtype=np.int64);b=b0[:,None]+6*h;Q=np.zeros(b.shape,dtype=bool);N=Q.copy();owner=np.zeros(b.shape,dtype=np.int32)
            for p in P:
                if p*p>int(b.max()):break
                # r modulo p is read by the exact Shear; then only ray ticks.
                mod=b0%p;hit=((mod[:,None]+6*h)%p==0)&(b>=p*p)
                owner[hit&(owner==0)]=p;Q|=hit
                p2=p*p;N|=((b0%p2)[:,None]+6*h)%p2==0
                checks['source_passes']+=1
            K=Q&~N;PA=~Q;assert np.all(~N|Q);joint=np.all(Q,axis=0)
            for j,target in enumerate(range(E0,E+13,6)):
                ref=expected[(E,label,target)];z=[int(PA[:,j].sum()),int(K[:,j].sum()),int(N[:,j].sum())];assert z==[int(ref[k]) for k in ('unit_PA','unit_K','unit_N')];assert joint[j]==(z[0]==0)
                out.append(dict(E=E,policy=label,target=target,family=f'E{target%12:02}',donors=len(donors),PA=z[0],K=z[1],N=z[2],common_shadow=int(joint[j]),owner_sources=len(set(owner[:,j])-{0})))
                checks['target_projections']+=1;checks['donor_incidence']+=len(donors)
            assert len(donors)>0
    write('reflected_ray_ledger.csv',out);(ROOT/'reflection_audit.json').write_text(json.dumps(checks,indent=2)+'\n');print(checks)
if __name__=='__main__':main()
