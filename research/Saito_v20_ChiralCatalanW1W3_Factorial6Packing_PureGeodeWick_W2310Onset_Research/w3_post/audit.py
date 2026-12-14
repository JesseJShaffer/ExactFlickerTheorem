"""Post-seal independent progression replay, pointwise witness audit, and owner repricing."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parents[1]
MODES={'unweighted':0,'odd':1,'plus':2,'minus':3}
NATIVE=('uniform','tent_times_N','quadratic')
CAT=('catalan','quadratic_catalan','unit_lane')

def put(path,obj):
    path.write_text(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n')

def source_check():
    seal=(ROOT/'FORECAST_COMMITMENTS.txt').read_text()
    for i in range(1,9):
        f=ROOT/'forecasts'/f'F{i}.json'
        if sha256(f.read_bytes()).hexdigest() not in seal:
            raise ValueError('Aggregate forecast seal mismatch')

@lru_cache(maxsize=32)
def physical(n,m):
    L=n*n; H=2*n*m+m*m-1; U=L+H
    bank=bytearray([1])*(isqrt(U)+1);bank[:2]=bytes(2)
    for p in range(2,isqrt(isqrt(U))+1):
        if bank[p]:bank[p*p::p]=bytes(len(range(p*p,len(bank),p)))
    # For this audit LPF and large-cofactor primality suffice on the subcubic carrier.
    from array import array
    lpf=array('Q',[0])*(H+1)
    for p in range(2,len(bank)):
        if bank[p]:
            for u in range(p-L%p,H+1,p):
                if lpf[u]==0:lpf[u]=p
    return L,H,lpf

def independent(a,row,mode):
    vals=list(map(int,subprocess.check_output([a,str(row['N']),str(row['M']),
        str(row['W']),str(mode),str(row['z_requested'])],text=True).split()))
    ns=NATIVE if mode==0 else CAT
    expected=[row['shapes'][name][key] for key in ('L_wick','U_owner','U_pure_geode','Wick_terminal') for name in ns]
    if vals!=expected:raise ValueError(('independent replay',row['N'],row['M'],mode,vals,expected))

def checked_square(address,lane):
    if isqrt(address)**2!=address or (lane==3 and address%4!=3):
        raise ValueError('unplaced square')
    if lane==3:raise ValueError('square on negative chirality')

def physical_check(exe,alt,row,mode,points,sign_mutation=False):
    n,m,w=row['N'],row['M'],row['W'];z=row['z_requested'];tip=row['prefix_through']
    b=row['lane_modulus'];r=row['lane_residue'];L,H,lp=physical(n,m)
    S=(L*L*65536 if mode else 1)
    text=subprocess.check_output([exe,str(n),str(w),str(mode),str(m),str(m),str(z),'1'],text=True)
    owners={}
    for line in text.splitlines()[:-1]:
        tag,p,*v=line.split();p=int(p)
        if tag!='owner' or p in owners or not z<p<=isqrt(L+H):raise ValueError('owner record')
        owners[p]=list(map(int,v))
    actual=defaultdict(list); legal={}; prime=0
    for u in range(1,H+1):
        addr=L+u
        if addr%b!=r:continue
        sq=isqrt(addr)**2==addr
        if sq and b==4:checked_square(addr,r)
        if sq:continue
        first=lp[u]
        if points:legal[u]=int(first==0 or first>tip)
        if first==0:prime+=1
        elif first>tip:
            if first not in owners:raise ValueError('missing physical owner')
            actual[first].append(u)
    band=[0,0,0]
    for p,slots in actual.items():band[0 if p<=H//30 else 1 if p<=H//6 else 2]+=len(slots)
    for p,cap in owners.items():
        lows=[0,0,0];high=[0,0,0];slots=actual.get(p,[])
        for u in slots:
            if mode:
                nums=(S,S*u*(H-u),(L+u)**2);d=(L+u)**2
            else:nums=(1,n*min(u,H-u),u*(H-u));d=1
            for j,s in enumerate(nums):lows[j]+=s//d;high[j]+=(s+d-1)//d
        for j,c in enumerate(cap):
            k=j%3
            if high[k]<=c:continue
            if c<lows[k]:raise ValueError(('underpriced owner',p,n,m,mode,k,c,lows[k]))
            if mode and k<2:
                exact=sum((Fraction(S*(u*(H-u) if k else 1),(L+u)**2) for u in slots),Fraction())
                if c<exact:raise ValueError('rational owner violation')
    checks=0
    if points:
        result=subprocess.check_output([alt,str(n),str(m),str(w),str(mode),str(z),'witness'],text=True)
        for line in result.splitlines():
            tag,k,*v=line.split();assert tag=='basis'
            v=list(map(int,v)); assert len(v)%2==0
            terms=dict(zip(v[::2],v[1::2]));assert len(terms)==len(v)//2
            if sign_mutation:
                # Reverse the first negative divisor coefficient, then evaluate the changed
                # formal polynomial on the same physical carrier as the submitted witness.
                d=next(d for d in sorted(terms) if terms[d]<0)
                terms[d]=-terms[d]
            placed=[0]*(H+1)
            for d,a in terms.items():
                if d<=0 or b*d>H:raise ValueError('inadmissible physical period')
                for u in range(d-L%d,H+1,d):placed[u]+=a
            if any(placed[u]>bit for u,bit in legal.items()):raise ValueError('pointwise Wick')
            assert terms.get(1)==1
            checks+=len(legal)
    return {'N':n,'M':m,'W':w,'lane':mode,'cutoff':z,'actual_head_clear_nonprime_by_band':band,
            'physical_primes':prime,'verified_owner_count':len(owners),'pointwise_compared':checks}

def historical_comparison(f5):
    import gzip
    hist_bytes=gzip.decompress((ROOT/'w3_post'/'parent_f6.json.gz').read_bytes())
    expected=json.loads((ROOT/'w3_post'/'v19_comparator.json').read_bytes())
    assert expected['parent']==json.loads((ROOT/'inputs'/'PARENT.json').read_bytes())
    assert sha256(hist_bytes).hexdigest()==expected['source_sha256']
    def records(obj):
        if isinstance(obj,dict):
            if 'Chen_first' in obj:yield obj
            else:
                for v in obj.values():yield from records(v)
        elif isinstance(obj,list):
            for v in obj:yield from records(v)
    old={(r['N'],r['W']):r['Chen_first'] for r in records(json.loads(hist_bytes))}
    comparisons=[]
    for x in f5['unweighted']:
        key=(x['N'],x['W']);curr=[x['first_positive_M'][t] for t in NATIVE]
        comparisons.append([*key,old[key],curr])
    assert len(comparisons)==12 and all(a==b for n,w,a,b in comparisons)
    return comparisons

def main():
    source_check()
    f5,f6=[json.loads((ROOT/'forecasts'/f'F{i}.json').read_text()) for i in (5,6)]
    atlas=f5['unweighted']+f5['catalan']+f6['chiral']+f6['meter']
    jobs={};audit={}
    for sub in atlas:
        N=sub['N']; mode=MODES[sub['mode']];mvals={1} if sub['specific_cutoff'] else {
            t for m in sub['first_positive_M'].values() for t in (max(1,m-1),m)}
        for row in sub['rows']:
            m=row['M'];k=(N,m,row['W'],mode,row['z_requested'])
            if m in mvals:jobs[k]=(row,mode)
            if sub['specific_cutoff'] or (N==1024 and row['W']==1 and (
                    mode<2 and m in (7,8,9) or mode>=2 and m in mvals)):
                audit[k]=(row,mode,N==1024)
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'main'; alt=Path(td)/'alternate'
        subprocess.run(['g++','-O3','-std=c++17',str(ROOT/'w3'/'chain.cpp'),'-o',exe],check=True)
        subprocess.run(['g++','-O3','-std=c++17',str(ROOT/'w3_post'/'independent.cpp'),'-o',alt],check=True)
        with ThreadPoolExecutor(2) as pool:list(pool.map(lambda t:independent(alt,*t),jobs.values()))
        audits=[physical_check(exe,alt,*args) for args in audit.values()]
        mutant=next(args for k,args in audit.items() if k[:4]==(1024,8,1,0))
        errors=[]
        try:physical_check(exe,alt,*mutant,sign_mutation=True)
        except ValueError as err:
            assert str(err)=='pointwise Wick';errors.append('wick_sign_flip')
        try:checked_square(1025**2,3)
        except ValueError:errors.append('minus_square')
        assert len(errors)==2
    comparisons=historical_comparison(f5)
    receipt={'evidence_class':'POST_OPENING_AUDIT','independent_cpp_boundaries':len(jobs),
       'all_independent_lower_upper_pure_and_terminal_exact':True,'physical_controls':audits,
       'total_pointwise_comparisons':sum(a['pointwise_compared'] for a in audits),
       'total_owner_checks':sum(a['verified_owner_count'] for a in audits),
       'HISTORICAL_V19_COMPARATOR':comparisons}
    put(ROOT/'receipts'/'w3_geode_catalan_chains.json',receipt)
    put(ROOT/'receipts'/'w3_single_shell_262144.json',{'cells':[a for a in audits if a['N']==262144],
        'forecasts':[a['rows'][0] for a in f6['meter']]})
    put(ROOT/'receipts'/'mutation_w3.json',{'rejected':errors,'bounds_emitted':0})
if __name__=='__main__':main()
