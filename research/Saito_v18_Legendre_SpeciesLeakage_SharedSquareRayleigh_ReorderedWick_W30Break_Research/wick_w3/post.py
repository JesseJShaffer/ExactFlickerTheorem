"""After eight matching commitments: physical species and full pointwise witness tests."""
from forecast import *
from math import gcd
class Violation(Exception):pass
def seen_seal():
    lines=(ROOT/'FORECAST_COMMITMENTS.txt').read_text().splitlines();assert len(lines)==8
    for s in lines:
        h,p=s.split();assert sha256((ROOT/p).read_bytes()).hexdigest()==h
@cache
def physical(n):
    L=n*n;q=2*n
    least=[0]*q; num=[0]*q;res=list(range(L+1,L+q+1))
    for p in prime_bank(n):
        for u in range((-L-1)%p,q,p):
            if not least[u]:least[u]=p
            while res[u]%p==0:res[u]//=p;num[u]+=1
    for i,r in enumerate(res):
        num[i]+=r>1
        if not least[i]:least[i]=L+1+i
    return least,num
def surviving(n,w,z,low,omega,k):
    out=[0,0];L=n*n;q=2*n
    for i,p in enumerate(low):
        if p<=z:continue
        u=i+1;m=L+u
        if gcd(m,w)>1:continue
        s=omega[i]
        assert s in (1,2)
        if s==2:assert m//p>n
        out[s-1]+=(1,n*min(u,q-u),u*(q-u))[k]
    return out
def evaluate(n,w,z,terms,least):
    v=[0]*(2*n);L=n*n
    for d,c in terms.items():
        assert d<=2*n and c in (-1,1)
        for i in range((-L-1)%d,2*n,d):v[i]+=c
    for i,t in enumerate(v):
        m=L+i+1;target=int(least[i]>z and gcd(w,m)==1)
        if t>target:raise Violation(m,t,target)
    return len(v)
def main():
    seen_seal();f5=json.loads((ROOT/'forecasts/F5.json').read_bytes());f7=json.loads((ROOT/'forecasts/F7.json').read_bytes())['rows']
    post=[];point=[];canary=None
    for row,cap in zip(f5['rows'],f7,strict=True):
        r=row['reordered'];n,w=r['N'],r['W'];assert (n,w)==(cap['N'],cap['W'])
        least,om=physical(n);shapes=[]
        for k,(s,entry) in enumerate(zip(r['shapes'],cap['shapes'])):
            p,y=surviving(n,w,s['z'],least,om,k)
            assert p+y>=s['last_positive'] and y<=entry['U_P2']
            shapes.append(dict(shape=NAMES[k],z=s['z'],P1=p,P2_mix=y,L=s['last_positive'],U_P2=entry['U_P2'],
                L_over_P2=str(Fraction(s['last_positive'],y)),actual_minus_Wick=p+y-s['last_positive'],
                certified_cap_slack=entry['U_P2']-y))
        post.append(dict(N=n,W=w,shapes=shapes))
    for r in f5['ablations']:
        n,w,k=r['N'],r['W'],r['K'];rr,sn,_=case(n,w,k,True)
        assert rr==r;least,_=physical(n)
        for j,(s,terms) in enumerate(zip(r['shapes'],sn)):
            count=evaluate(n,w,s['z'],terms,least);point.append([n,w,k,NAMES[j],count])
            if canary is None:
                bad=dict(terms);d=next(d for d,c in sorted(terms.items())if c==-1);bad[d]=1
                try:evaluate(n,w,s['z'],bad,least)
                except Violation as e:
                    m,v,t=e.args;canary=dict(N=n,W=w,K=k,shape=NAMES[j],z=s['z'],changed_divisor=d,
                        pristine_coefficient=-1,mutant_coefficient=1,violating_m=m,mutant_value=v,indicator=t,
                        pristine_value=v-2*int(m%d==0),rejected=True,bounds_emitted=0)
                else:raise AssertionError('sign mutation was accepted')
    assert canary and canary['pristine_value']<=canary['indicator']<canary['mutant_value']
    dump(ROOT/'receipts/wick_post_species.json',dict(evidence_class='RETROSPECTIVE_CONTROL',rows=post))
    dump(ROOT/'receipts/wick_pointwise.json',dict(evidence_class='RETROSPECTIVE_CONTROL',rows=point,slot_checks=sum(r[-1]for r in point),
        tested_all_open_shell_slots=True,mutation=canary))
if __name__=='__main__':main()
