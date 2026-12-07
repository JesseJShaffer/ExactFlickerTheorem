from hashlib import sha256
from pathlib import Path
import sys,subprocess,json,os
from seal import ROOT,check
from archive import digest
def run(work):
    seal=check()
    work.mkdir(exist_ok=True,parents=True)
    exe=work/'gap_census'
    subprocess.run(['g++','-std=c++20','-O3',str(ROOT/'census/scan.cpp'),'-o',str(exe)],check=True)
    path=work/'primes.u64';pending=work/'building.u64'
    lines=subprocess.check_output([str(exe),str(pending)],text=True).splitlines()
    x,extension,count,big_count,root,bank_count=map(int,lines[0].split())
    assert pending.stat().st_size==8*big_count
    first={};hist={}
    for line in lines[1:]:
        g,p,n=map(int,line.split());first[str(g)]=p;hist[str(g)]=n
    assert len(hist)==len(first) and sum(hist.values())==count-1
    result=dict(X=x,extension=extension,prime_count=count,extension_prime_count=big_count,
                bank_limit=root,bank_count=bank_count,first=first,histogram=hist,
                addresses_le_u64_sha256=digest(pending),seal=seal,evidence_class='POST_OPENING_PHYSICAL')
    (ROOT/'receipts/census.json').write_text(json.dumps(result,sort_keys=True,separators=(',',':'))+'\n')
    os.replace(pending,path)
    return path
if __name__=='__main__':print(run(Path(sys.argv[1])),flush=True)
