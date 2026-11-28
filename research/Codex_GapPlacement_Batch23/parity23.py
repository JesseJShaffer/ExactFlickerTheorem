"""Use repeated prime sources and cell parity to improve the square-cutoff floor."""
import json
from math import isqrt
import subprocess
import sys
from native23 import HERE, build, receipt


def exact_rows(exe,s):
    raw=subprocess.check_output([exe,str(s)],text=True)
    out={}
    for row in raw.splitlines():
        h,l,m,c=map(int,row.split())
        out[l,h]=(m,c)
    return out


def independent(s,ans):
    primes=[p for p in range(3,s+1,2) if all(p%j for j in range(3,isqrt(p)+1,2))]
    counts={(l,h):[0,0] for l,h in ans}
    for n in range(s*s+1,(s+1)**2,2):
        rem=n; fs=[]
        for p in primes:
            if p*p>rem:break
            while rem%p==0:fs.append(p);rem//=p
        if rem>1:fs.append(rem)
        if len(fs)!=3 or len(set(fs))==3:continue
        for h in (2,4,8):
            if min(fs)>h*isqrt(s):counts[n%4,h][int(len(set(fs))==1)]+=1
    assert all(tuple(counts[k])==v for k,v in ans.items())


def main():
    exe=build('triple23')
    for s in (1000,10000,30000):independent(s,exact_rows(exe,s))
    shell=json.loads((HERE/'legendre23.json').read_bytes())
    results={}
    for key,v in shell.items():
        s=int(key);products=exact_rows(exe,s);bands={}
        for lane in (1,3):
            for h in (2,4,8):
                m,p=products[lane,h]
                T,Q=v['banks'][f'{lane}/{h}'];prime=v['owners'][lane//2][0]
                remaining=Q-T+prime-m
                assert remaining>=0 and remaining%2==0
                cells={}
                for A in (30,60,210,420,840,2310):
                    r=v['cells'][f'{A}/{lane}/{h}']
                    odd=sum(n for e,n in r['hist'] if e%2)
                    gain=max(0,odd-m)
                    floor=r['floor']+gain
                    assert floor<=prime
                    cells[A]=dict(odd_excess_cells=odd,extra_units=gain,floor=floor)
                bands[f'{lane}/{h}']=dict(mixed_square=m,pure_cube=p,
                          distinct_triprimes_from_owner_identity=remaining//2,cells=cells)
        results[s]=bands
    receipt('parity23',dict(shells=results,independent_full_trial_shells=[1000,10000,30000]))

if __name__=='__main__':main()
