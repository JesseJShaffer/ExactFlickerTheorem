#!/usr/bin/env python3
"""R025 independently reconstructed centered low-conductor phase and exact tail baseline."""
from pathlib import Path
from fractions import Fraction
import json,sys,math
sys.path.insert(0,'/mnt/data/r025_work')
from r025_conductor_ledger import populations,certify,sieve
OUT=Path('/mnt/data/r025_work')

def squarefree_products_up_to(active,limit):
    # All squarefree products of the active primes up to limit, *including
    # moduli with zero actual prime and cofactor populations*.
    def walk(j,product,mu,phi):
        yield product,mu,phi
        for k in range(j,len(active)):
            p=active[k]
            if product*p>limit:break
            yield from walk(k+1,product*p,-mu,phi*(p-1))
    return list(walk(0,1,1,1))

def run():
    targets=[30,500,2000,10000,50000,100000,250000,500000,1000000,1200000,1500002,2000002,6006002,10000002]
    flags,ps=sieve(max(targets))
    rows=[]
    for E in targets:
        v=populations(E,flags,ps)
        for D in sorted({v['z'],v['z']**2}):
            g=squarefree_products_up_to(v['act'],D)
            alpha=Fraction(1)
            for r in v['act']:alpha*=Fraction(r-2,r-1)
            alphaD=sum((Fraction(mu,phi) for mod,mu,phi in g),Fraction(0))
            alpha=alpha;PminusT=v['P']-v['T']
            low=sum(mu*(v['A'][mod]-v['B'][mod]) for mod,mu,phi in g)
            core=v['core']
            epslow=Fraction(low)-alphaD*PminusT
            eps=Fraction(core)-alpha*PminusT
            charge=certify(v,D)['high_conductor_charge']
            epsBound=epslow-Fraction(charge)-(alpha-alphaD)*PminusT
            marginBound=alpha*PminusT+epsBound+v['s']-v['u']
            assert epsBound<=eps
            assert marginBound==certify(v,D)['certified_lower']
            rows.append(dict(E=E,z=v['z'],D=D,active_primes=len(v['act']),
                all_squarefree_low_moduli=len(g),alpha_exact=str(alpha),alpha_D=str(alphaD),
                eps_low=str(epslow),eps_exact_AUDIT_ONLY=str(eps),
                high_one_sided_charge=charge,eps_lower=str(epsBound),
                margin_lower=str(marginBound),exact_margin=v['margin']))
    report=dict(status='PASS',cases=len(rows),targets=len(targets),centered_exact=True,
        centered_tail_lower_verified=True,no_goldbach_witness_input=True,
        examples=[r for r in rows if r['E'] in (1000000,6006002) and r['D']==r['z']**2])
    (OUT/'R025_Centered_Conductor_Audit.json').write_text(json.dumps(dict(report,all_rows=rows),indent=2)+'\n')
    print(json.dumps(report,indent=2))
if __name__=='__main__':run()
