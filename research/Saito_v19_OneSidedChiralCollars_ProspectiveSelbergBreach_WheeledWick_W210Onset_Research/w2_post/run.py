"""Retrospective physical Selberg comparison. Verify all eight commitments before opening."""
from pathlib import Path
import hashlib,json,sys,zipfile
from collections import Counter
from functools import cache
if __name__=='__main__':sys.modules['run']=sys.modules[__name__]
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/'w2'))
from frontier import Mixed,divisor_amp,ln,primes,gcd,moment_matrix,F,S,T,directed,generalized_upper,old_standard,ceildiv,ticks,mixed_matrix
from negative_controls import run as mutations
def verify_seal():
    path=ROOT/'FORECAST_COMMITMENTS.txt';lines=path.read_text().splitlines()
    assert len(lines)==8
    for i,line in enumerate(lines,1):
        h,f=line.split()
        assert f==f'forecasts/F{i}.json' and hashlib.sha256((ROOT/f).read_bytes()).hexdigest()==h
    return hashlib.sha256(path.read_bytes()).hexdigest()
def blob(f):return json.loads(f.read_bytes())
def write(f,data):
    f.parent.mkdir(exist_ok=True,parents=True)
    f.write_text(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')
@cache
def inventory(n):
    N=n*n;H=2*n;u=N+H
    rem=list(range(N+1,u+1));heads=[1]*H
    for p in primes(n):
        for i in range((-N-1)%p,H,p):
            while rem[i]%p==0:rem[i]//=p;heads[i]*=p
    assert all(d*r==N+i+1 and (r==1 or r>n)and(d<=n or r==1)for i,(d,r)in enumerate(zip(heads,rem)))
    assert (n+1)**2>u
    tally=Counter(heads)
    return tally,dict(target_prime=tally.get(1,0),mixed=sum(v for h,v in tally.items()if 1<h<=n),smooth=sum(v for h,v in tally.items()if h>n),shell_length=H)
def matrix(n,b,es):
    heads,_=inventory(n);a,c=ln(n*n);lo={};hi={}
    for h,mass in heads.items():
        if gcd(h,b)>1:continue
        hl,hu=ln(h);lo[h]=mass*(a-hu);hi[h]=mass*(c-hl)
    return moment_matrix(n,b,es,lo),moment_matrix(n,b,es,hi)
def evaluate(v,A):return F(sum(x*y*k for x,row in zip(v,A)for y,k in zip(v,row)),S*v[0]**2)
def input_data():
    p=next((ROOT/'inputs').glob('*v18*zip'))
    with zipfile.ZipFile(p) as z:
        def extract(t):return json.loads(z.read(next(f for f in z.namelist()if f.endswith('/'+t+'.json'))))
        parent=extract('forecasts/F2')['rows']
        sign=extract('receipts/selberg_physical_sign')['rows'];opts=extract('receipts/selberg_minimax')['rows']
    by=lambda rows:{(r['N'],r['base']):r for r in rows}
    return by(parent),by(sign),by(opts)
def quadratics(row):
    for k in ['common_G_lower_190','additional_G_lower_190','independent_G_lower_190','alternate_saturated_G_lower_190']:
        if k in row:yield k,1,row[k]
    for i,A in enumerate(row.get('repaired_G_lower_190',[])):yield f'repaired/{i}',1,A
    for k in ['paired_G_lower_rational','global_mixture_G_lower_rational','responsive_G_lower_rational']:
        if k in row:yield k,*row[k]
def cell(row,prior,sign,f4):
    n,b=row['N'],row['base'];es=row['head_basis'];std=list(divisor_amp(n,b)[1].values())
    low,hi=matrix(n,b,es);track=row['tracks']['p2']
    info={};common=[];upper=F(row['physical_uniform_upper']);bestupper='target-cap/constant-head'
    lower=F(track['global_ratio'][0],T);bestlower='committed one-sided source'
    def add(k,v,G):
        nonlocal lower,bestlower
        assert len(v)==len(es) and v[0]>0 and G>0
        B=evaluate(v,low);BH=evaluate(v,hi);val=B/G
        info[k]=dict(B_ticks=directed(B,BH),G_upper_tick=-ticks(-G),physical_ratio_lower_tick=ticks(val))
        if val>lower:lower=val;bestlower=k
    add('standard',std,F(row['combined_full_ticks'][1],T))
    if row.get('candidate'):add('first-prospective-alternate',row['candidate']['direction'],F(row['candidate']['g']['full_ticks'][1],T))
    if row.get('searched_candidate'):add('searched-prospective-alternate',row['searched_candidate']['direction'],F(row['searched_candidate']['g']['full_ticks'][1],T))
    if 'alternative_repriced'in row:add('high-scale-prospective-alternate',row['alternative_repriced']['direction'],F(row['alternative_repriced']['G_upper'],T))
    # Every chiral mixed population projects into the parent unsplit feasible set.
    add('parent-optimized-direction',prior['selector'],F(prior['G_ticks'][1],T))
    assert info['parent-optimized-direction']['B_ticks']==prior['B_physical_ticks']
    if sign and 'selector' in sign:add('parent-physical-sign-direction',sign['selector'],F(sign['G_joint_ticks'][1],T))
    from combine import banks,exact
    raw=banks(n,b,row)
    for name,(den,A) in raw.items():
        B=hi if den==1 else [[v*den for v in rr] for rr in hi]
        u=generalized_upper(B,A)
        if u is not None:
            common.append([name,str(u)])
            if u<upper:upper=u;bestupper=name
    if len(es)==1:
        H=row['combined_full_ticks'][0]
        if H>0:
            uu=evaluate(std,hi)/F(H,T)
            if uu<upper:upper=uu;bestupper='singleton normalized selector'
    mixture=HERE/'seeds'/f'mixture_{n}_{b}.json'
    if mixture.exists():
        obj=blob(mixture);u=exact(row,hi,obj['names'],obj['counts'],raw)
        if u is not None:
            common.append([mixture.name,str(u)])
            if u<upper:upper=u;bestupper=mixture.name
    more=HERE/'seeds'/f'direction_{n}_{b}.json'
    if more.exists():
        from post_price import check
        v,g=check(n,b,more);add('post-optimized-direction',v,g)
    assert lower<=upper
    if f4:
        lo4,hi4=f4['global_physical_ratio_ticks']
        assert lo4<=ticks(lower) and -ticks(-upper)<=hi4
    return dict(N=n,base=b,evidence_class='RETROSPECTIVE_CONTROL',global_ratio_ticks=directed(lower,upper),lower_witness=bestlower,upper_witness=bestupper,all_selector_upper_certificates=common,fixed_direction_prices=info,v18_open=f4 is not None,status='CERTIFIED_ABOVE'if lower>1 else 'CERTIFIED_BELOW'if upper<1 else 'OPEN')
def run():
    seal=verify_seal();parent,sign,old=input_data()
    F2=blob(ROOT/'forecasts/F2.json')['rows'];F3=blob(ROOT/'forecasts/F3.json')['rows'];F4=blob(ROOT/'forecasts/F4.json')['rows'];openings={(r['N'],r['base']):r for r in F4}
    replay=[]
    for r in F2:
        if r['collar']=='b1'and not r['moduli']:
            a=parent[r['N'],r['base']];assert [a['lo'],a['hi']]==r['ticks']
            replay.append([r['N'],r['base'],r['ticks']])
    assert len(replay)==36
    receipts=ROOT/'receipts';write(receipts/'w2_parent_calibration.json',dict(exact=36,rows=replay,seal=seal))
    out=[]
    for row in F3:
        if row['tracks']:
            k=row['N'],row['base'];out.append(cell(row,old[k],sign.get(k),openings.get(k)))
    assert len(out)==32 and sum(r['v18_open'] for r in out)==6
    for n in {r['N']for r in out}:
        cls=inventory(n)[1];assert cls['target_prime']+cls['mixed']+cls['smooth']==2*n
    write(receipts/'w2_physical.json',dict(evidence_class='RETROSPECTIVE_CONTROL',scale=66,seal=seal,
      physical_queries=sum(2*n for n in {r['N']for r in out}),counts={str(n):inventory(n)[1]for n in sorted({r['N']for r in out})},rows=out))
    write(receipts/'w2_mutations.json',mutations())
if __name__=='__main__':run()
