"""Run inside Jh. Use separate cache directories for the two independent runs."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run
import sys

from wide_clocks import root3

HERE = Path(__file__).resolve().parent
STAGES = ((30,7,5),(210,11,7),(2310,13,11),(30030,17,13))


def limit(W,q,h):
    return ((h+1)*(h+1)*q*q*W+3)//4


def parameters():
    for W,q,p in STAGES:
        for h in (2,3):
            T=limit(W,q,h)
            # The packed dual seed extends beyond the nominal 30 horizon.
            old=4483 if (W,h)==(210,2) else limit(W//p,p,h)
            fresh=1 if W==30 else 1+old//p
            z=root3((T+h)*W-1)
            slices=[(1,T)]
            if W==30030:
                starts=[fresh]+[T*i//8 for i in range(1,8)]+[T-T//j for j in (16,32,64,128,256,512)]
                slices=[(a,a+1023) for a in starts]+[(T-1023,T)]
                assert all(b<c-1 for (_,b),(c,_) in zip(slices,slices[1:]))
            yield W,q,p,h,T,z,fresh,slices


def compute(out,alternate):
    out.mkdir(parents=True,exist_ok=True)
    binary=out/'scan'
    run(['g++','-std=c++17','-O3','-Wall','-Wextra','-Werror',HERE/'m6_scan.cpp','-o',binary],check=True)
    def scan(case):
        W,_,_,h,T,z,fresh,slices=case
        args=[W,h,T,z,fresh, (79 if alternate else 128) if W>2310 else (379 if alternate else 512)]
        marks=''.join(f'{a} {b}\n' for a,b in slices)
        with (out/f'{W}-{h}.txt').open('w') as stream:
            run([binary,*map(str,args)],input=marks,text=True,stdout=stream,check=True)
        print('completed',W,h,T,z,fresh,flush=True)
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(scan,parameters()))


if __name__=='__main__':
    assert __debug__
    compute(Path(sys.argv[1]),len(sys.argv)>2)
