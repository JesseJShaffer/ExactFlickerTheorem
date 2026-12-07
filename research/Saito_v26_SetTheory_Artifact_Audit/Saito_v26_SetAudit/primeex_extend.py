#!/usr/bin/env python3
"""Python exact Euler support extension. Reuses the archived directed MPFR receiver
and slab integration, with its coefficient horizon computed from D, not fixed at 20000.
This is an arithmetic reconstruction + numerical extension, not a second analytic proof."""
import argparse, importlib.util, json, pathlib, subprocess, tempfile
from math import isqrt
from set_audit import read_archive,coeff_sets,class_number,chi,primes

def main():
    ap=argparse.ArgumentParser();ap.add_argument('archive');ap.add_argument('--out',type=pathlib.Path,default=pathlib.Path('results'));ap.add_argument('--conductors',nargs='+',type=int,default=[111763,289963,951043,100003]);args=ap.parse_args();read,obj=read_archive(args.archive);results=[]
    with tempfile.TemporaryDirectory() as tmp:
        t=pathlib.Path(tmp);(t/'tower.py').write_bytes(read('w3_primeex/tower.py'));spec=importlib.util.spec_from_file_location('tower_receiver',t/'tower.py');mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
        src=read('w3_primeex/tower_nodes.cpp').decode();assert 'assert(argc==4)' in src and 'const int nmax=20000;' in src
        src=src.replace('assert(argc==4)','assert(argc==5)').replace('const int nmax=20000;','const int nmax=std::strtoul(argv[4],nullptr,10); assert(nmax>0);').replace('std::cin>>px[n]>>ord[n]; assert','assert(bool(std::cin>>px[n]>>ord[n])); assert')
        (t/'nodes.cpp').write_text(src);exe=t/'nodes';subprocess.run(['c++','-O3','-std=c++17',str(t/'nodes.cpp'),'-lgmpxx','-lgmp','-l:libmpfr.so.6','-o',str(exe)],check=True)
        for D in args.conductors:
            h=class_number(D);P=next(p for p in primes(D) if chi(D,p)!=-1);assert P>=2 and h>0
            # alpha_min=2*pi/sqrt(D)>6/ceil_sqrt(D). This ensures the original
            # alpha*n>104 break is reached, with the explicit remaining tail retained.
            cap=(104*(isqrt(D)+1)+5)//6+1
            ordinary,px=coeff_sets(D,cap);assert not set(px)&set(range(2,P))
            inp=''.join(f'{px.get(n,0)} {ordinary.get(n,0)}\n' for n in range(1,cap+1))
            iv=mod.iv;pi=iv.pi;e=iv.exp(1);rt=iv.sqrt(D);x=2*pi/rt;zeta=pi**2/6;l1=pi*h/rt;fac=2*iv.sqrt(rt)/iv.sqrt(2)
            C=zeta*iv.sqrt(pi)/2*(2/e)**2*(1+mod.toiv(mod.F(9,P)))/(x*iv.sqrt(x)*l1)
            depth=0
            while not mod.iv_lt(C,4**depth):depth+=1
            # Keep inherited 1/32 slab mesh; full tail proof requires x*exp(12)>512.
            assert mod.bounds(x*iv.exp(12))[0]>512
            mesh=32
            rows=[list(map(int,s.split())) for s in subprocess.check_output([str(exe),str(D),str(mesh),'1',str(cap)],input=inp,text=True).splitlines()]
            assert len(rows)==12*mesh+1
            table=mod.supremum(rows,mesh,fac,h,zeta,depth);positive=min(k for k,v in table.items() if v['inf_normalized_M'][0]>0)
            cod1=9*(iv.sqrt(pi)/2)/(e*l1*iv.sqrt(x));cod2=9*iv.sqrt(pi)/2*(2/e)**2/(x*iv.sqrt(x)*l1);red=0
            while not (mod.iv_lt(cod1,2**(2*red+1)) or mod.iv_lt(cod2,4**(2*red+1))):red+=1
            signs={k:mod.enclosure((2**(k+1)*h)-fac*mod.debit(rows,k,2,mesh)) for k in range(0,2*red+1,2)}
            result=dict(D=D,class_number=h,first_noninert=P,coefficient_horizon=cap,ordinary_support=len(ordinary),primeex_support=len(px),first_continuum_positive_depth=positive,inf_at_first_positive=table[positive]['inf_normalized_M'],minimality_certified=all(table[k]['inf_normalized_M'][1]<0 for k in range(positive)),scalar_sufficient_depth=depth,all_v=table,ordinary_boundary_K=red,ordinary_boundary_signs=signs,all_boundary_positive=all(v[0]>0 for v in signs.values()))
            results.append(result);print(D,positive,result['inf_at_first_positive'],flush=True)
            (args.out/'primeex_extended.json').write_text(json.dumps(results,indent=2,sort_keys=True)+'\n')
if __name__=='__main__':main()
