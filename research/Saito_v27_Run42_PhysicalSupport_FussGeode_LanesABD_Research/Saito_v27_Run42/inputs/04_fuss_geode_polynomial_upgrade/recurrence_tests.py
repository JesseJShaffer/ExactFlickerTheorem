#!/usr/bin/env python3
import sys,json,ast
from pathlib import Path
import engine as g
ROOT=Path(__file__).resolve().parent
if not sys.dont_write_bytecode:raise RuntimeError('use python3 -B')
rows=[]
for K,D in [(k,12) for k in range(2,13)]+[(20,18),(3,64),(5,24),(2,1024),(3,256)]:
    T=g.marked_coeff_table(K,D)
    assert all(v==g.marked_coeff(ms) for ms,v in T.items())
    rows.append({'K':K,'weighted_order':D,'coefficients':len(T),'max_bit_length':max(v.bit_length() for v in T.values())})
# Exact identity for the original collapsed cubic at the discriminant boundary and rational roots.
# Choose alpha=A/B and c=x/y*(alpha-1)/alpha^3, s=(1-x/y)*(alpha-1)/alpha^3.
# Cleared rational calculation: 1-s*alpha^2 = 1/alpha+c*alpha^2.
ct=0
for A in range(2,51):
    for B in range(1,A+1):
        if 2*A>3*B:continue
        for y in range(1,8):
            for x in range(y+1):
                # s=(y-x)*(A-B)*B²/(y*A³), c=x*(A-B)*B²/(y*A³)
                den=y*A;lhs=den-(y-x)*(A-B);rhs=y*B+x*(A-B)
                assert lhs==rhs and lhs>0;ct+=1
# AST gate every local source, not just initial test driver.
for p in ROOT.glob('*.py'):
    for x in ast.walk(ast.parse(p.read_text())):
        assert not isinstance(x,(ast.Pow,ast.Div)),(p.name,type(x).__name__)
        assert not(isinstance(x,ast.Constant) and isinstance(x.value,(float,complex)))
        assert not(isinstance(x,ast.Call) and isinstance(x.func,ast.Name) and x.func.id in {'pow','float','gcd','lcm','complex'})
out={'rows':rows,'total_coefficients':sum(r['coefficients'] for r in rows),'collapsed_pole_guard_tests':ct}
ROOT.joinpath('results','recurrence.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n');print(out)
