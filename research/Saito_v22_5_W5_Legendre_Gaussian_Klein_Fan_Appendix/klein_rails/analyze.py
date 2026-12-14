"""Exact #030 rank and unordered physical semiprime rail tables on three primitive norm forms."""
import argparse,gzip,json,subprocess,sys,tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from math import gcd,isqrt
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'b'))
from tomography import G
DEPTH=(0,1,2,4,8)
RES=(1,5,7,11)
NAMES=('unit_shell','G_i','G_minus3')+tuple(f'G_plus3_{sign}_M{m}' for m in DEPTH for sign in ('positive','negative','union'))
CLASSES=('Lower2','Lower3','Lower5','R1','R5','R7','R11');MOD=(2,3,5,1,5,7,11)
PLAIN=((1,100),(101,1000),(1001,10000),(10001,25000),(25001,50000),(50001,99900),(99901,100000),(100001,150000),(150001,200000),(200001,249900),(249901,250000))
BANDS=PLAIN+((1,10000),(1,100000),(1,250000))
def specs():
    return [(a,min(a+2499,b)) for v,b in PLAIN for a in range(v,b+1,2500)]
def norm_channels(N,n):
    L=N*N;channels={0}
    for ch,d in ((1,1),(2,3)):
        u=n-L
        if u%d==0:
            k=isqrt(u//d)
            if k>0 and d*k*k==u and gcd(k,N)==1:channels.add(ch)
    for j in range(9):
        a=N+j
        for sh,norm in ((0,n),(1,-n)):
            t=a*a-norm
            if t<=0 or t%3:continue
            k=isqrt(t//3)
            if 3*k*k!=t or gcd(a,k)!=1:continue
            for h,M in enumerate(DEPTH):
                if j<=M:channels.update((3+3*h+sh,5+3*h))
    return sorted(channels)
def cls(p):return (2,3,5).index(p) if p<=5 else 3+RES.index(p%12)
def form_view(n):
    r=n;f=[]
    for d in range(2,isqrt(n)+1):
        if d*d>r:break
        while r%d==0:r//=d;f.append(d)
    if r>1:f.append(r)
    return f

def small():
    expected={(c,r):[0]*121 for c in range(len(NAMES)) for r in range(4)}
    for N in range(1,101):
        L=N*N;individual=Counter()
        for n in range(L+1,L+2*N+1):
            if gcd(n,6)>1:continue
            fs=form_view(n);rank=sum(p*p<=n for p in set(fs));r=RES.index(n%12)
            for c in norm_channels(N,n):
                x=expected[c,r];x[rank]+=1;individual[c,r,rank]+=1
                if len(fs)==2:
                    a,b=sorted(cls(p) for p in fs);x[13+7*a+b]+=1
                    if fs[0]==fs[1]:x[62+7*a+b]+=1
        for c in range(len(NAMES)):
            for r in range(4):
                x=expected[c,r];rh=[individual[c,r,k] for k in range(13)];truth=rh[0]
                x[114]+=truth>0
                for i,(d,den) in enumerate(((5,15),(6,21),(7,28))):
                    num=sum(a*b for a,b in zip(rh,G[d]));v=max(0,-(-num//den)) if d%2 else min(sum(rh),num//den)
                    x[111+i]+=v;x[115+i]+=v>0;x[118+i]+=v==truth
    return expected

def make_row(x,c,residue,lower5):
    rh=x[:13];sq=Counter();pairs=Counter();same=common=0
    for a in range(7):
        for b in range(7):
            h=x[13+7*a+b];s=x[62+7*a+b];assert 0<=s<=h
            if not h:continue
            assert a<=b and MOD[a]*MOD[b]%12==residue
            if a==b:common+=h
            if MOD[a]==MOD[b]:same+=h
            key=CLASSES[a]+'*'+CLASSES[b];pairs[key]=h
            if s:assert a==b;sq[key]=s
    if c:
        allowed=({1,5} if c==1 else {1,7} if c==2 else {1,11})
        assert not any(v for i,v in enumerate(x[13:62]) if MOD[i//7] not in allowed or MOD[i%7] not in allowed)
        if c==1 and residue not in (1,5) or c==2 and residue not in (1,7):assert not sum(rh)
        if c>=3 and (c-3)%3<2 and residue!=(1 if (c-3)%3==0 else 11):assert not sum(rh)
    geodes={}
    for d,den in ((5,15),(6,21),(7,28)):
        num=sum(f*g for f,g in zip(rh,G[d]));bd=max(0,-(-num//den)) if d%2 else min(sum(rh),num//den)
        assert bd<=rh[0] if d%2 else bd>=rh[0]
        geodes[('G' if d%2 else 'U')+str(d)]=[num,den,bd]
    total=sum(pairs.values());return dict(slots=sum(rh),physical_prime=rh[0],P_lower_prime5=lower5,prime_above_5=rh[0]-lower5,proper_source_rank=rh,geode=geodes,sum_per_shell_integer_bounds={d:x[111+i] for i,d in enumerate(('G5','U6','G7'))},shells_true_prime_nonzero=x[114],shells_bound_positive={d:x[115+i] for i,d in enumerate(('G5','U6','G7'))},shells_bound_matches_truth={d:x[118+i] for i,d in enumerate(('G5','U6','G7'))},Omega2=total,Omega2_squares=sum(sq.values()),Omega2_distinct_factors=total-sum(sq.values()),same_residue= same,mixed_residue=total-same,same_named_class=common,mixed_named_class=total-common,unordered_factors=dict(pairs),unordered_squares=dict(sq))

def analyze(paths,full):
    joined={};expect=small();control=0
    for p in paths:
        for line in p.read_text().splitlines():
            a,b,c,r,*x=map(int,line.split());assert len(x)==121
            if a==1 and b==100:assert x==expect[c,r];control+=1
            for A,B in BANDS:
                if A<=a<=b<=B:
                    key=A,B,c,r
                    if key not in joined:joined[key]=[[0]*121,0]
                    row=joined[key];row[0]=[u+v for u,v in zip(row[0],x)];row[1]+=b-a+1
    assert control==72
    total={};lower_channels=norm_channels(2,5)
    for A,B in BANDS:
        if (A,B,0,0) not in joined or joined[A,B,0,0][1]!=B-A+1:continue
        table={}
        for c,name in enumerate(NAMES):
            rows={}
            for r,res in enumerate(RES):
                x,n=joined[A,B,c,r];assert n==B-A+1
                rows[str(res)]=make_row(x,c,res,int(A<=2<=B and c in lower_channels and res==5))
            table[name]=rows
        total[f'{A}..{B}']=table
    if full:
        assert len(total)==len(BANDS)
        sibling=json.loads((HERE.parent/'b/tomography.json').read_text())['bands']
        controls=json.loads((HERE.parent/'b/artifact_audit.json').read_text())['prefix_prime_crosscheck']
        for band,t in total.items():
            if band not in sibling:continue
            g=t['G_i'];baseline=sibling[band]['0']
            assert sum(z['slots'] for z in g.values())==baseline['slots']
            assert sum(z['physical_prime'] for z in g.values())==baseline['primes']
            assert sum(z['Omega2'] for z in g.values())==baseline['P2_plus_plus']
            for d in ('G5','G7','U6'):
                local=sum(z['sum_per_shell_integer_bounds'][d] for z in g.values())
                ref=baseline[d]['sum_of_per_shell_integer_bounds']
                assert local<=ref if d=='U6' else local>=ref
        for ctl in controls:
            n=ctl['N'];seg=total[f'1..{n}']['unit_shell']
            assert sum(z['physical_prime'] for z in seg.values())==ctl['prime_1_mod4']+ctl['prime_3_mod4']-1
        independent=json.loads((HERE.parent/'klein_hits/receipt.json').read_text())['signed_sheets']['bounded_sensitivity']
        for track in independent:
            sign=track['sheets'];m=track['max_m']
            if sign not in ('positive','negative') or m not in DEPTH:continue
            rail='1' if sign=='positive' else '11'
            cell=total['1..250000'][f'G_plus3_{sign}_M{m}'][rail]
            assert cell['shells_true_prime_nonzero']==track['sheet_alone_N_hits']
    low=[]
    for n,N in ((2,1),(3,1),(5,2)):
        algebraic=[NAMES[c] for c in norm_channels(N,n) if c!=0]
        low.append(dict(value=n,N=N,unit_rail=gcd(n,6)==1,native_class='P_Lower',coprime_algebraic_norm_channels=algebraic,
                        opposite_parity_primitive_channels=algebraic if n%2 else [],unit_table_channels=algebraic if gcd(n,6)==1 else []))
    payload=dict(evidence_class='EXACT_PHYSICAL_SQUARE_CUTOFF_AND_NORMALIZED_PRIMITIVE_NORM_RAIL_FACTOR_TABLE',channels=NAMES,operand_classes=CLASSES,output_rails=RES,lower_primes=low,semiprime_policy='Ω=2 including q²; physical residue classes count all unit addresses, 5 prime separately labeled P_Lower. A factor 5 is Lower5 with product residue 5. Difference in class labels and mod-12 rails tabulated.',geode_layout=['weighted_sum','denominator','physical_stratum_integer_bound'],small_independent_cells=control,tables=total)
    outfile=HERE/('semi_rail_tables.json.gz' if full else 'semi_rail_preview.json.gz')
    with outfile.open('wb') as f,gzip.GzipFile(filename='',mode='wb',fileobj=f,mtime=0,compresslevel=9) as z:z.write((json.dumps(payload,sort_keys=True,separators=(',',':'))+'\n').encode())
    cols=[]
    for band,tabs in total.items():
        for n in ('unit_shell','G_i','G_minus3','G_plus3_positive_M8','G_plus3_negative_M8','G_plus3_union_M8'):
            rs=tabs[n];cols.append(dict(band=band,carrier=n,slots=sum(t['slots'] for t in rs.values()),true_primes=sum(t['physical_prime'] for t in rs.values()),Omega2=sum(t['Omega2'] for t in rs.values()),mixed_residue=sum(t['mixed_residue'] for t in rs.values()),same_residue=sum(t['same_residue'] for t in rs.values()),G5=sum(t['geode']['G5'][2] for t in rs.values()),G7=sum(t['geode']['G7'][2] for t in rs.values()),U6=sum(t['geode']['U6'][2] for t in rs.values()),per_shell_then_rail={d:sum(t['sum_per_shell_integer_bounds'][d] for t in rs.values()) for d in ('G5','U6','G7')}))
    (HERE/('rail_summary.json' if full else 'rail_preview.json')).write_text(json.dumps(cols,indent=2,sort_keys=True)+'\n')

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--parts',type=Path);ap.add_argument('--preview',action='store_true');ap.add_argument('--jobs',type=int,default=3);v=ap.parse_args()
    if v.parts:analyze(sorted(v.parts.glob('*.rows')),not v.preview);return
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp);exe=tmp/'census';subprocess.run(['g++','-std=c++17','-O3',str(HERE/'census.cpp'),'-o',str(exe)],check=True)
        def gen(span):
            a,b=span;p=tmp/f'{a:06d}_{b:06d}.rows'
            with p.open('wb') as f:subprocess.run([str(exe),str(a),str(b)],stdout=f,check=True)
            return p
        with ThreadPoolExecutor(max_workers=v.jobs) as pool:analyze(list(pool.map(gen,specs())),True)
if __name__=='__main__':main()
