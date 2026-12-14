"""Independent source reconstruction and structural audit, not a proof of all-scale surplus."""
from fapa import *
import ast,hashlib

def trial_factor(n,bank):
    assert n>=1;require_prefix(bank,isqrt(n));out=[];v=n
    for p in bank:
        if p*p>v:break
        e=0
        while v%p==0:v//=p;e+=1
        if e:out.append((p,e))
    if v>1:out.append((v,1))
    return out

def independent_gpf(a,U,q0,A,bank):
    require_prefix(bank,U)
    # Source triple (largest prime, exponent, strictly smaller-factor precursor).
    # No destination factorization, no target primality call.
    out={}
    for p in bank:
        if p<q0:continue
        if p>U:break
        pe=p;e=1
        while pe<=U:
            for m in range(max(1,ceildiv(a,pe)),U//pe+1):
                f=trial_factor(m,bank)
                if any(s<q0 or s>=p for s,k in f):continue
                n=m*pe;f.append((p,e));r=record(A,n,f);k=key(A,n)
                assert k not in out
                out[k]=(r['sp'],r['rsc'],r['lpf'],r['gpf'],r['chi4'],signed_coeff(A,n))
            pe*=p;e+=1
    return out

def main():
    b=prime_bank(3000);ct=Counter()
    for A in (24,120,840):
        for q0 in (3,5,7,11,17):
            for a,U in ((q0,350),(121,580),(501,1100),(701,2000)):
                if a<q0:continue
                row,R,rr,hits=exact_window(a,U,q0,b,A)
                p={key(A,n):(r['sp'],r['rsc'],r['lpf'],r['gpf'],r['chi4'],signed_coeff(A,n)) for n,r in rr.items()}
                g=independent_gpf(a,U,q0,A,b);assert p==g
                # Preserve signed weights with the unit mask, do not substitute them for Boolean coefficients.
                evenlane=Mask.from_addresses(A,(n for n in rr if n%4==1));oddlane=Mask.from_addresses(A,(n for n in rr if n%4==3))
                assert evenlane.disjoint(oddlane).pos==R.pos
                ct['gpf_windows']+=1;ct['gpf_address_coefficients']+=len(p)
    # Intensional-boundary controls; no large bank or target enumeration.
    for N in (10,1000,10_000_000,1<<80,ipow(10,24)):
        a,U,L=geom(N);q0=L+1;assert ipow(q0,4)>U
        for q in (q0,max(q0,isqrt(U//q0)),U//(q0*q0),U//(q0*q0)+1,isqrt(U)):
            if q0<=q<=isqrt(U):
                z=zone(q,q0,U);assert z in (1,2,3)
                if z==2:assert q*q*q0>U and q*q0*q0<=U
                if z==3:assert q*q0*q0>U
                ct['intensional_zone_boundary_controls']+=1
        for n in (a,U,U+1,N*N):
            for A in (24,840,N+1):
                witness(A,n,7);shear(n,7,A);ct['large_exact_coordinate_controls']+=1
    # A signed lower bound cannot be multiplied across arms unless its nonnegativity is proved.
    assert (1-3)*(1-3)>0
    files=['fapa.py','advance_fapa.py','deep.py','bands_galois.py','linear_receiver.py','wset.py']
    issues=[];graphs={}
    for name in files:
        source=ROOT.joinpath(name).read_text();tree=ast.parse(source)
        for n in ast.walk(tree):
            if isinstance(n,(ast.Pow,ast.Div)):issues.append([name,type(n).__name__])
            if isinstance(n,ast.Constant) and isinstance(n.value,(float,complex)):issues.append([name,'inexact literal'])
            if isinstance(n,ast.Slice) and n.step is not None:issues.append([name,'stepped slice'])
            if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id in ('pow','float','complex','gcd','lcm'):issues.append([name,n.func.id])
        for fn in (n for n in ast.walk(tree) if isinstance(n,ast.FunctionDef)):
            graphs[name+':'+fn.name]=sorted({(x.func.id if isinstance(x.func,ast.Name) else x.func.attr) for x in ast.walk(fn) if isinstance(x,ast.Call) and isinstance(x.func,(ast.Name,ast.Attribute))})
    adv=graphs['advance_fapa.py:arc_advance'];phase=graphs['advance_fapa.py:phase_support']
    assert all(x in adv for x in ('head','phase_support','arcs','zone','cut_by_support','interval_count','had'))
    assert all(x in phase for x in ('witness','shear'))
    # Do not promote this syntactic check to a global semantic information-conservation proof.
    # The arc receiver has typed Zone-3 admissibility, not full RSC labels of unresolved addresses.
    return {'checks':dict(ct),'ast_forbidden_constructs':issues,'local_advance_callgraph_pass':True,'full_active_carrier_callgraph_gate_passed':False,'remaining_gate_blocker':'Unresolved low-zone full-support cap and unimplemented W2/other W3 producers; exact RSC admissibility does not imply unknown target labels. No full semantic dataflow audit or all-scale surplus established.','signed_minorant_product_negative_control':4,'callgraph':graphs}
if __name__=='__main__':
    r=main();save('wset',r);print({k:v for k,v in r.items() if k!='callgraph'})
