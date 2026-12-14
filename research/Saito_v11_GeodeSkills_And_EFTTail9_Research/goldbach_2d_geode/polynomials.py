"""Verbatim Bonferroni-based bivariate polynomials and exact all-rank certificates."""
from fractions import Fraction as F
from hashlib import sha256
from math import comb,factorial
from pathlib import Path
import ast
import json

HERE=Path(__file__).resolve().parent
TAG='asymptotic_zero_pnt_proof'
NAMES=('P3_2D_opt_u4_c2','P5_2D_diag_m2','P7_2D_diag_m3')
DEN={3:10,5:9,7:16}
W5_SHA='3abe7db0e60c0985f1b83c04038a4a15f091042bcd88e06e3cdb625c1743a95d'

def bc(n,k):return comb(n,k) if 0<=k<=n else 0

def bonf(d,r):
    alternate=sum((-1)**k*bc(r,k) for k in range(d+1))
    product=1
    for j in range(1,d+1):product*=j-r
    assert product%factorial(d)==0 and product//factorial(d)==alternate
    assert alternate==(1 if r==0 else -bc(r-1,d))
    return alternate

def factored(d,a,b):
    r=a+b
    if d==3:
        numerator=(4-r)*((1-r)*(5-r)+2*a*b)
        assert numerator%2==0
        return numerator//2
    m=(d-1)//2
    return DEN[d]*bonf(d,r)+bc(a,m)*bc(b,m)*(r-d)

def coefficients(d):
    source=json.loads((HERE/'input_mission.json').read_text())['exact_2d_polynomials_verbatim']
    entry=source[NAMES[(d-3)//2]]
    if d in (3,5):return {(i,j):v for i,j,v in entry['binom_coeffs_ijc']}
    result={(i,j):16*(-1)**(i+j) for i in range(8) for j in range(8-i)}
    for key,value in entry['non_standard_overrides_from_16_alt'].items():
        i,j=map(int,key.strip('()').split(','));result[i,j]=value
    return result

def expanded(d,a,b):return sum(v*bc(a,i)*bc(b,j) for (i,j),v in coefficients(d).items())

def forward_coefficients(values):
    out=[]
    while values:
        out.append(values[0]);values=[b-a for a,b in zip(values,values[1:])]
    return out

def original_w5_check():
    blob=(HERE/'input_w5_source.txt').read_bytes();assert sha256(blob).hexdigest()==W5_SHA
    source=blob.decode();tree=ast.parse(source)
    def value(node,a,b):
        if isinstance(node,ast.Constant):assert type(node.value) is int;return node.value
        if isinstance(node,ast.Name):assert node.id in ('a','b');return a if node.id=='a' else b
        if isinstance(node,ast.UnaryOp):assert isinstance(node.op,ast.USub);return -value(node.operand,a,b)
        if isinstance(node,ast.BinOp):
            l=value(node.left,a,b);r=value(node.right,a,b)
            if isinstance(node.op,ast.Add):return l+r
            if isinstance(node.op,ast.Sub):return l-r
            assert isinstance(node.op,ast.Mult);return l*r
        assert isinstance(node,ast.Call) and isinstance(node.func,ast.Name)
        assert node.func.id in ('G_bonf','binom_int') and not node.keywords
        args=[value(n,a,b) for n in node.args]
        return (bonf if node.func.id=='G_bonf' else bc)(*args)
    rows=[]
    for name,d in zip(NAMES,(3,5,7)):
        matches=[n for n in ast.walk(tree) if isinstance(n,ast.Tuple) and n.elts and
            isinstance(n.elts[0],ast.Constant) and n.elts[0].value==name and isinstance(n.elts[-1],ast.Lambda)]
        assert len(matches)==1
        spec=matches[0];fn=spec.elts[-1];assert spec.elts[2].value==d
        scale=2 if d==3 else 1
        for a in range(d+1):
            for b in range(d+1):assert value(fn.body,a,b)==scale*factored(d,a,b)
        rows.append(dict(name=name,source_line=fn.lineno,source_raw_to_reduced_scale=scale,
            expression=ast.unparse(fn.body),coefficient_identity_verified=True))
    assert '            cur = p\n' in source and '    a = max_head + 1\n' in source
    assert '    while a <= half:\n' in source and '    while a + 2 < U:\n' in source
    return dict(evidence_class=TAG,sha256=W5_SHA,source_polynomials=rows,
        source_head_blocking_starts_at_p=True,source_goldbach_excludes_head_seeds=True,
        source_goldbach_includes_diagonal=True,source_twins_requires_both_arms_below_U=True,
        source_census_reexecuted=False)

def certify():
    source=json.loads((HERE/'input_mission.json').read_text())['exact_2d_polynomials_verbatim']
    rows=[]
    for d,name in zip((3,5,7),NAMES):
        c=coefficients(d);recovered={}
        # Exact two-variable Newton coefficients recover the entire polynomial,
        # whose total degree is at most d in the supplied factored expression.
        for i in range(d+1):
            for j in range(d+1-i):
                v=sum((-1)**(i+j-a-b)*bc(i,a)*bc(j,b)*factored(d,a,b)
                      for a in range(i+1) for b in range(j+1))
                recovered[i,j]=v
        assert recovered==c
        spots=[]
        for key,value in source[name]['spot_checks'].items():
            a,b=map(int,key.strip('()').split(','))
            assert factored(d,a,b)==expanded(d,a,b)==value
            spots.append([a,b,value])
        finite=0
        for a in range(33):
            for b in range(33):
                value=factored(d,a,b)
                assert value==expanded(d,a,b)<=DEN[d]*int(a==b==0)
                finite+=1
        balanced=[]
        if d>3:
            m=(d-1)//2
            for parity in (0,1):
                values=[-factored(d,m+1+n,m+1+n+parity) for n in range(d+1)]
                newton=forward_coefficients(values)
                assert all(v>=0 for v in newton)
                balanced.append(dict(parity=parity,shift=m+1,nonnegative_newton_coefficients=newton))
            # At a fixed sum, the diagonal binomial product rises towards the
            # balanced pair: cross-multiplied adjacent difference is m*(b-a-1).
            for a in range(m,33):
                for b in range(a+1,34):
                    assert (a+1)*(b-m)-(a+1-m)*b==m*(b-a-1)
        rows.append(dict(evidence_class=TAG,name=name,d=d,denominator=DEN[d],
            coefficients=[[i,j,c[i,j]] for i,j in sorted(c)],spot_values=spots,
            polynomial_identity='exact bivariate Newton reconstruction through the known total degree',
            finite_cross_checks=finite,balanced_all_rank_certificates=balanced,
            coefficient_absolute_norm=str(F(sum(abs(v) for key,v in c.items() if key!=(0,0)),DEN[d]))))
    assert factored(5,3,3)==0
    triangular5=15*sum((-1)**k*bc(6,k) for k in range(4))+14*bc(6,4)-10*bc(6,5)
    wrong=9*triangular5+bc(3,2)*bc(3,2)*(6-5)
    assert triangular5==0 and wrong==9>0
    return dict(evidence_class=TAG,source_sha256=sha256((HERE/'input_mission.json').read_bytes()).hexdigest(),
        rows=rows,critical_P5_3_3=0,triangular_substitution_rejected=True,
        rejection_value=wrong,all_rank_proof='small total ranks directly; fixed-sum balancing; nonnegative shifted Newton coefficients',
        original_w5_source_check=original_w5_check())

def evaluate_moments(mixed):
    return [sum(v*mixed[i][j] for (i,j),v in coefficients(d).items()) for d in (3,5,7)]

def main_coefficients(d):
    out=[F(0)]*(d+1)
    for (i,j),v in coefficients(d).items():out[i+j]+=F(v,factorial(i)*factorial(j))
    return out
