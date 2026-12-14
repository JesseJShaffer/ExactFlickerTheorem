"""Read-only source liveness and independent set controls; limited gate is honest."""
from native import *
from controls import direct_factor
import ast,hashlib,re

def ast_inventory():
    files=('native.py','advance.py','count_only_probe.py','controls.py','bilateral.py','spectral.py','spectral_kernel.py','erh.py')
    funcs={};trees={};calls={};bad=[];nff=Counter()
    for f in files:
        tree=ast.parse((ROOT/f).read_text());trees[f]=tree
        for node in ast.walk(tree):
            if isinstance(node,ast.Constant) and isinstance(node.value,(float,complex)):bad.append([f,node.lineno,'numeric literal'])
            if isinstance(node,ast.Call) and isinstance(node.func,ast.Name) and node.func.id in ('float','complex','eval','exec','__import__'):bad.append([f,node.lineno,node.func.id])
            if isinstance(node,ast.Pow):nff['legacy_ast_pow']+=1
            if isinstance(node,ast.Div):nff['legacy_ast_truediv']+=1
            if isinstance(node,ast.Call) and isinstance(node.func,ast.Name) and node.func.id=='pow':nff['legacy_pow_call']+=1
        for node in tree.body:
            if isinstance(node,ast.FunctionDef):funcs[node.name]=node
    def names(node):return {x.func.id for x in ast.walk(node) if isinstance(x,ast.Call) and isinstance(x.func,ast.Name)}
    def reachable(name):
        seen=set();todo=[name]
        while todo:
            k=todo.pop()
            if k in seen or k not in funcs:continue
            seen.add(k);todo+=list(names(funcs[k])-seen)
        return sorted(seen)
    prod={f:reachable(f) for f in ('count_only','relaxed_arc_cap')}
    for f,c in prod.items():
        assert not {'factor','direct_factor','exact_on_mask','prime_bank'}&set(c)
        assert {'grid','decode','affine_clear','arcs','slope'}<=set(c)
    # Verify actual non-assert assignment use; not mere imports or dead stubs.
    def assignment_calls(name):
        return sorted(set().union(*(names(n.value) for n in ast.walk(funcs[name]) if isinstance(n,ast.Assign))))
    active={f:assignment_calls(f) for f in prod}
    assert {'qrmul','witness','grid'}<=set(active['relaxed_arc_cap']);assert {'grid','affine_clear','decode'}<=set(active['count_only'])
    # Full pipeline proof of data flow (including typed RSC, native Newton
    # producer, spectral transfer) not established by this static test.
    return {'local_advance_callgraph_pass':not bad,'full_active_carrier_callgraph_gate_passed':False,'calls':prod,'active_assignment_calls':active,'prohibited_float_or_dynamic_code':bad,'legacy_NFF_construct_counts':dict(nff),'limitations':['Static reachability and assignment checks are not complete semantic taint proof.','Advance strips carry symbolic admissibility rather than full decoded target RSC; no universal signed-Newton bound or bilateral Zone1 producer.','Legacy NFF syntax restrictions not certified.']}

def norm_rep(n,c):return any(root(n-c*y*y)**2==n-c*y*y for y in range(root(n//c)+1))
def run_audit(bank):
    checks=Counter();controls={};
    for A in (6,24,30,120,210,840):
        for lo,hi in ((2,100),(35,151),(99,207),(175,245)):
            S=Mask.full(A,lo,hi)
            for p in (2,3,5,7,11):
                H=S.hit(p);Hs={x for x in range(lo,hi+1) if p*p<=x and x%p==0};assert set(H.values())==Hs
                for q in (2,3,5,7,11):
                    G=S.hit(q);Gs={x for x in range(lo,hi+1) if q*q<=x and x%q==0};assert set(H.had(G).values())==Hs&Gs and set(H.union(G).values())==Hs|Gs and set(H.diff(G).values())==Hs-Gs
                    checks['set_algebra']+=3
    for k in (6,9,12,18,24):
        N=10**k;A=4*210
        for delta in (-1,0,1,17,403):
            x=N*N+delta;E=2*x+N
            for d in (19,4003,N+1):
                t,r,u,v=witness(A,x,d);assert decode(A,grid(A,x))==x==d*u+v
                assert decode(A,reflect(A,E,x))==E-x
                assert decode(A,qrmul(A,grid(A,N),grid(A,N+delta)))==N*(N+delta)
                assert shear(x,7,d)==grid(7*d,x)
                assert bandpass(x,d*d,x+1)==int(d*d<=x)
                checks['intensional_large_coordinate']+=1
    assert not norm_rep(73,27) and not norm_rep(97,27) and 73*97==13*13+27*16*16
    assert not norm_rep(193,64) and not norm_rep(409,64) and 193*409==261*261+64*13*13
    controls['class_pairing']=[{'D':-108,'a':73,'b':97,'principal_product':73*97},{'D':-256,'a':193,'b':409,'principal_product':193*409}]
    for a,b,c in ((2,3,5),(5,7,11),(7,7,13),(175,245,343)):
        s=a+b+c;t=a*b+b*c+c*a;u=a*b*c
        assert s*s*t*t-4*t*t*t-4*s*s*s*u-27*u*u+18*s*t*u==(a-b)**2*(a-c)**2*(b-c)**2
        checks['split_cubic_vandermonde']+=1
    r=direct_factor(5005);assert len(r)==4 and sum(e for _,e in r)==4;controls['fourth_power_guard_5005']={'factors':r,'unguarded_linear_filter':1-4}
    assert (-1)*(-1)>0;controls['signed_minorant']={'product':1,'actual_PA_PA':0}
    manifest={}
    for p in sorted((ROOT/'blueprints').glob('*.lean')):
        s=p.read_text();bad=re.findall(r'\b(?:sorry|admit|omega|decide|native_decide|bv_decide|grind|lia|axiom|Classical|maxHeartbeats|maxRecDepth)\b|[ℝℂ]',s)
        assert not bad and len(s.splitlines())<120
        manifest[p.name]={'lines':len(s.splitlines()),'forbidden':bad,'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'compiled':False}
    astrec=ast_inventory();save('audit',{'checks':dict(checks),'negative_controls':controls,'ast':astrec,'blueprints':manifest,'known_unresolved':['Canonical #166 phase field not bound to the witness phase; proper source does not alone establish least ownership or set turnover.','No general strict margin or strict macro-block compression guarantee.','No complete AST/data-flow certification across all tracks.','Stage 10 high-anchor lag construction reused from sealed v27 input.']})
    print('audit',dict(checks),flush=True)
