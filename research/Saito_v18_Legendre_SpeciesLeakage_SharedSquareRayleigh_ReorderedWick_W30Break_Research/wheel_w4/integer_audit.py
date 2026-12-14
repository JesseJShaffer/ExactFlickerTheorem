"""Reconstruct small shells directly and compare both integer division paths."""
from array import array
from math import isqrt
from pathlib import Path
import subprocess,tempfile
HERE=Path(__file__).resolve().parent
def check():
    nmax=1050;U=(nmax+1)**2-1
    small=array('I',[0])*(U+1)
    for p in range(2,isqrt(U)+1):
        if small[p]:continue
        for m in range(p*p,U+1,p):
            if not small[m]:small[m]=p
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'rank';binary=Path(td)/'small.bin'
        subprocess.run(['g++','-O3','-std=c++17','-fopenmp',str(HERE/'semirank.cpp'),'-o',str(exe)],check=True)
        subprocess.run([str(exe),'8',str(nmax),str(binary),'both'],check=True)
        actual=array('i');actual.frombytes(binary.read_bytes())
    for i,n in enumerate(range(8,nmax+1)):
        upper=n*n+2*n;count=above=0
        for x in range(n*n+1,upper+1):
            p=small[x]
            if p>5:
                count+=1;above+=p**3>upper
        assert list(actual[3*i:3*i+3])==[n,count,above]
    modulus=1<<64;cases=corrections=fast=0
    for n in (2000000,2438993,2504409,2575578,2754135,3500000):
        for p in range(18401,3500001,419):
            inv=(modulus-1)//p+1
            for x in (n*n-1,n*n,n*n+2*n,(n*n//p)*p-1,(n*n//p)*p,(n*n//p)*p+1):
                approximate=(x*inv)>>64;corrected=approximate-(approximate*p>x)
                assert corrected==x//p
                if x<=(modulus-1)//p:
                    assert approximate==corrected;fast+=1
                cases+=1;corrections+=corrected!=approximate
    assert 0<fast<cases and corrections>0
    return dict(small_shells=nmax-7,division_cases=cases,fast_path_cases=fast,necessary_corrections=corrections)
