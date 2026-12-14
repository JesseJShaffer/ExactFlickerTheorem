from array import array
from pathlib import Path
import subprocess,sys
from fapa import prime_bank,exact_shell,save,PrimePrefix
ROOT=Path(__file__).resolve().parent

def load_clock(U):
    # Compiled acceleration of exactly the same clock, verified on a complete small prefix.
    from tempfile import TemporaryDirectory
    with TemporaryDirectory() as tmp:
        exe=Path(tmp).joinpath('clock');binfile=Path(tmp).joinpath('prefix')
        subprocess.run(['g++','-O3','-std=c++17',str(ROOT.joinpath('source_clock.cpp')),'-o',str(exe)],check=True)
        with binfile.open('wb') as f:subprocess.run([str(exe),str(U)],stdout=f,check=True)
        bank=array('I');assert bank.itemsize==4
        with binfile.open('rb') as f:bank.fromfile(f,binfile.stat().st_size//4)
        if sys.byteorder!='little':bank.byteswap()
    from bisect import bisect_right
    check=min(U,1000000)
    assert list(bank[:bisect_right(bank,check)])==list(prime_bank(check))
    assert all(a<b for a,b in zip(bank,bank[1:]))
    return PrimePrefix(bank,U)

def main():
    limit=100000000
    bank=load_clock(limit)
    rows=[]
    for N in (10000000,100000000):
        row,*_=exact_shell(N,bank);rows.append(row);print(row,flush=True)
    save('shells_deep_large',{'bank_horizon':limit,'bank_count':len(bank),'rows':rows})
if __name__=='__main__':main()
