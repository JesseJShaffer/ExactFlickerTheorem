#!/usr/bin/env python3
"""General +6 strip union geometry: audit identities on inherited v27 cases."""
from parent_clock import *

def union_formula(cells,J):
    if not cells:return 0
    return J+1+sum(min(J+1,2*(b-a)) for a,b in zip(cells,cells[1:]))

def main():
    P=seed(5039);P8=promote(7,P);g=grid(40320,P8,40360);audit_grid(g);out=[];local=[]
    old=list(csv.DictReader((ROOT/'v27_joint.csv').open()));cases=sorted({(int(r['E']),int(r['H'])) for r in old})
    for E,H in cases:
        for u,v in combinations([u for u,b in lanes(E%12)],2):
            if v-u!=6:continue
            for J in (1,2,3,4,5):
                end=E+6*(J-1);lo=max(3,end-H+1) if H else 3;L=max(0,ceildiv(lo-u,12),ceildiv(lo-v,12));U=min((E//2-u)//12,(E//2-v)//12)
                if U<L:continue
                i=np.arange(L,U+1,dtype=np.int64);a=12*i+u;b=a+6;x=E-a;z=cbrt(end);base=g['PA'][a]&g['PA'][b]
                bank=base&screen(E,[u-6*t for t in range(-1,J)],i,P8,z)
                allbad=bank.copy()
                for t in range(-1,J):allbad&=~g['PA'][x+6*t]
                ss=sorted(map(int,i[allbad]));phys={int(E-u-12*j+6*t) for j in ss for t in range(-1,J)}
                assert len(phys)==union_formula(ss,J)
                if ss:assert len(phys)>=2*len(ss)+J-1
                for y in phys:assert g['Omega'][y]==2
                # Optional short-span source packing, based on *distinct* upper addresses.
                short=bool(phys) and max(phys)-min(phys)<2*(z+1)
                if short:
                    supports=[{p for p,d in g['support'][y]} for y in phys];assert all(not a&b for a,b in combinations(supports,2))
                    sq=sum(math.isqrt(y)**2==y for y in phys);assert sum(map(len,supports))==2*len(phys)-sq
                    assert sq<=sum(y%24==1 for y in phys)
                out.append(dict(E=E,H=H,family=f'E{E%12:02}',pair=f'R{u}/R{v}',J=J,lower_occupied=int(base.sum()),joint_screened=int(bank.sum()),all_fail_cells=len(ss),distinct_failed_upper=len(phys),mandatory_upper_floor=2*len(ss)+J-1 if ss else 0,short_span=int(short)))
                if J==2:
                    # Any old local hit with no hit at next target refutes automatic local replay.
                    oldhit=base&(g['PA'][x-6]|g['PA'][x]);newhit=base&(g['PA'][x]|g['PA'][x+6]);m=oldhit&~newhit
                    if m.any():
                        j=int(np.flatnonzero(m)[0]);local.append(dict(E=E,E_next=E+6,H=H,a=int(a[j]),b=int(b[j]),upper_values=';'.join(str(int(x[j]+6*t)) for t in (-1,0,1)),PA_pattern=';'.join(str(int(g['PA'][x[j]+6*t])) for t in (-1,0,1)),supports=';'.join('*'.join(f'{p}^{d}' for p,d in g['support'][x[j]+6*t]) for t in (-1,0,1))))
    write(ROOT/'strip_audit.csv',out);write(ROOT/'local_replay_failures.csv',local)
    print('strip records',len(out),'nonempty all-failure',sum(r['all_fail_cells']>0 for r in out),'short',sum(r['short_span'] for r in out),'local replay counterexamples',len(local));print(local[:1]);print('max strip J with nonempty failure',max((r['J'] for r in out if r['all_fail_cells']),default=0))
if __name__=='__main__':main()
