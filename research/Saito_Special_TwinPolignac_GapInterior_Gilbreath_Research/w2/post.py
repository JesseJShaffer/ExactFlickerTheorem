"""Open only after the eight forecast commitments exist and verify."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json,tempfile,subprocess
from forecast import put, ROOT,HERE
from moments import polys
def seal():
    commitments=(ROOT/'FORECAST_COMMITMENTS.txt').read_text().strip().splitlines()
    found={}
    for line in commitments:
        if not line.strip() or line.startswith('#'):continue
        fields=line.split()
        if len(fields)!=2:continue
        h,k=fields
        k=k.lstrip('*')
        if k.startswith('forecasts/F'):
            assert (ROOT/k).is_file() and sha256((ROOT/k).read_bytes()).hexdigest()==h;found[k]=h
    assert set(found)=={'forecasts/F'+str(i)+'.json'for i in range(1,9)}
def main():
    seal()
    f3=json.loads((ROOT/'forecasts/F3.json').read_text());f4=json.loads((ROOT/'forecasts/F4.json').read_text())
    rows={(r['L'],r['Q'],r['d']):r for r in f3['rows']}
    f4by={(r['Q'],r['d'],r['p']):r for r in f4['rows']}
    sizes={(r['L'],r['Q'],r['d']):r['prefixes'][-1][0]for r in f3['prefixes']}
    req=[]
    for key,row in rows.items():
        p=row['prices'];req.append(' '.join(map(str,[*key,p['signed_W0']['z'],p['signed_W1']['z'],sizes[key]])))
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'w2post'
        subprocess.run(['g++','-O3','-std=c++17',str(HERE/'census.cpp'),'-o',str(exe)],check=True)
        data=subprocess.check_output([exe],input=('\n'.join(req)+'\n').encode()).decode().splitlines()
    hh={};rr={};diag=[]
    for line in data:
        char,*v=line.split();v=list(map(int,v))
        if char=='H':
            low,up,w,d,c,i,j,m=v;cell=hh.setdefault((low,up,w,d),[{},{}]);cell[c][i,j]=m
        elif char=='R':
            L,Q,d,z,h1,h3,t1,t3,a,b,r=v;cell=rr.setdefault((L,Q,d),{})
            for name in ('signed_W0','signed_W1'):
                pre=rows[L,Q,d]['prices'][name]
                if z!=pre['z']:continue
                assert a<=pre['arm_max_Omega'][0] and b<=pre['arm_max_Omega'][1] and r<=sum(pre['arm_max_Omega'])
                assert pre['score']<=(h1+h3 if name=='signed_W0'else t1+t3)
                cell[name]=dict(z=z,rough_slots_chiral_R1_R3=[h1,h3],tent_chiral_R1_R3=[t1,t3],observed_arm_max_Omega=[a,b],observed_joint_max_Omega=r,small_prime_violations=0)
        else:
            L,Q,d,p,n0,*obs=v;w=f4by[Q,d,p];vals={}
            for name,x in zip(('P3','Bonf3','P5','Bonf5','P7','Bonf7'),obs,strict=True):
                known,lo,hi,den,_,_=w['prices'][name];assert lo<=x<=hi and x<=den*n0
                vals[name]=[x,x-known]
            diag.append(dict(Q=Q,d=d,p=p,zero_rank=n0,numerator_and_true_omitted=vals))
    assert len(rr)==len(rows) and len(diag)==len(f4by) and all(len(x)==2 for x in rr.values())
    geodes=[]
    for (l,u,w,d),hist in hh.items():
        rank=sum(h.get((0,0),0)for h in hist);lower={};fractions={}
        for name in ('P3','P5','P7'):
            denom=polys(0,0)[name];n=sum(polys(a,b)[name]*v for h in hist for(a,b),v in h.items());lower[name]=-(-n//denom)
            assert lower[name]<=rank;fractions[name]=str(F(lower[name],rank))
        geodes.append(dict(L_inclusive=l,U_exclusive=u,W=w,d=d,zero_rank_pairs=rank,lower=lower,coverage=fractions,
                  bilateral_rail_size=sum(sum(h.values())for h in hist),zero_rank_by_x_mod4=[h.get((0,0),0)for h in hist],
                  rank_histograms_by_x_mod4=[[[i,j,v]for(i,j),v in sorted(h.items())]for h in hist]))
    assert len(geodes)==12
    put(ROOT/'receipts/w2_geodes.json',dict(evidence_class='RETROSPECTIVE_CONTROL',independent_sieve_agrees=True,rows=geodes))
    put(ROOT/'receipts/w2_locks.json',dict(evidence_class='RETROSPECTIVE_CONTROL',rows=[dict(L=l,Q=q,d=d,locks=pr)for(l,q,d),pr in rr.items()]))
    put(ROOT/'receipts/w2_remainders.json',dict(evidence_class='RETROSPECTIVE_CONTROL',cells=len(diag),checked_polynomial_intervals=6*len(diag),rows=diag))
if __name__=='__main__':main()
