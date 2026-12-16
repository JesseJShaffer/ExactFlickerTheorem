"""Physical pulse and first-label ledger. Finite tests always retain the diagonal."""
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.dont_write_bytecode=True
sys.path.insert(0,str(HERE.parent/'OppositeRails'))
from replay_rails import frozen,pulse,towers,src,U,LARGE,CASES,Counter,Q,json,sha256,isqrt
src.cells.replay_fold.HERE=HERE
K=16384
names=['all','diagonal','shared','short','long','repeat','both_depth2',
       'early','upper','late','before_root','off','unscaled','all_hits_fixed']


def direct(n,b,r,ops,examples):
    bank=frozen(n)
    assert list(r[8::22])==[p for p in bank if p>b]
    seen={p:[] for p in bank if p>b}
    m=[0,0,0]
    l=n*n
    for x in range(l+1,l+2*n+1):
        if any(pulse(p,x) for p in bank if p<=b): continue
        labels=towers(x,bank)
        p=labels[0][0]
        d=0
        for q,val in labels:
            for i in range(x.bit_length()):
                if val==1:break
                assert pulse(q,val)
                val//=q
                d+=1
            assert val==1
        weights=[1,int(d>1),2*(d%2==0)]
        for i in range(3):m[i]+=weights[i]
        ops['direct_wave_addresses']+=1
        if d==1:
            assert p==x
            continue
        assert p<=n and p*p<=x and pulse(p,x)
        assert all(not pulse(q,x) for q in bank if q<p)
        seen[p].append((x,x//p,weights,d,labels))
    assert m==r[2:5]
    for idx in range(8,len(r),22):
        p=r[idx]
        raw=[0]*21
        for x,u,w,d,labels in seen[p]:
            for i in range(3):
                raw[i]+=w[i]
                raw[3+i]+=w[i]**2
            for y,v,w2,e,other in seen[p]:
                if x>=y:continue
                assert v-u==2*((y-x)//(2*p))
                lag=(v-u)//2
                twins=[q for q in bank if pulse(q,u) and pulse(q,v)]
                assert len(twins)<=1
                q=twins[0] if twins else 1
                assert q==1 or q>=p and p*q<n and pulse(q,lag)
                assert pulse(p*q,x) and pulse(p*q,y)
                assert all(not (pulse(a,u//q) and pulse(a,v//q)) for a in bank)
                tag='square' if q==p else 'shared' if q!=1 else 'short' if lag<=4 else 'long'
                if tag not in examples:
                    examples[tag]=dict(N=n,b=b,W=30,p=p,q=q,lag=lag,
                        rows=[dict(address=t,wave=t//30,slot=t%30,cofactor=t//p,labels=lab)
                              for t,lab in ((x,labels),(y,other))])
                for i in range(3):
                    a=2*w[i]*w2[i]
                    raw[(6 if q!=1 else 9 if lag<=4 else 12)+i]+=a
                    raw[15+i]+=(q==p)*a
                    raw[18+i]+=(d==e==2)*a
                ops['direct_lag_returns']+=1
        assert raw==r[idx+1:idx+22]


def read(r,full,ops,stats,examples,peaks):
    n,b=r[:2]
    assert [n,b]==full[:2] and r[2:5]==full[20:23] and r[5:8]==full[2:5]
    assert r[8::22]==full[80::4]
    if n<=160 or n in (210,511,1030,2310,3500,10000):direct(n,b,r,ops,examples)
    primes=r[8::22]
    rho=Q(sum(U//p for p in primes)+len(primes),U)
    items={}
    for j,key in enumerate(CASES):
        m=r[2+j]
        R=m
        E=[0]*len(names)
        sz=0
        for z,p in enumerate(primes):
            start=9+22*z+j
            h,diag,shared,short,far,rep,p2=r[start:start+21:3]
            allhits=full[81+4*z+j]
            if not allhits:continue
            sz+=1
            assert 0<=h<=allhits and h*h==diag+shared+short+far and diag==(1+(j==2))*h
            assert rep<=shared and p2<=short+far and (p*p<n or not shared)
            assert p*(diag+short+shared)<=(1+(j==2))*(p+8*p+10*(n//b))*h
            v=m+K*R
            R-=h
            assert R>=0
            u=m+K*R
            w=U*K*K*p
            den=u*v
            E[0]+=w*h*h//den
            for a,f in enumerate((diag,shared,short,far,rep,p2),1):E[a]+=w*f//den
            E[7 if p*p<=n else 8 if p**3<=n*n+2*n else 9]+=w*h*h//den
            if p*p<=n:E[10]+=w*far//den
            E[11]+=w*allhits*allhits//den
            E[12]+=U*p*h*h//(m*m)
            E[13]+=U*p*allhits*allhits//(m*m)
            if n<=160 and h:
                assert Q(h*K*K,u*v)==K*(Q(1,u)-Q(1,v))
                ops['reciprocal_telescope']+=1
        assert R==r[5+j] and (not j or not R)
        for ids in ((1,2,3,4),(7,8,9)):
            assert sum(E[k] for k in ids)<=E[0]+sz and E[0]<=sum(E[k] for k in ids)+len(ids)*sz
        upper={k:Q(a+sz,U) for k,a in zip(names,E)}
        assert upper['all']<=upper['off'] and upper['unscaled']<=upper['all_hits_fixed']
        tests={'weighted':upper['all']+49*rho<98,'off':upper['off']+49*rho<98,
               'first_moment_gram':rho*upper['unscaled']<1,
               'all_hits_gram':rho*upper['all_hits_fixed']<1,
               'wrong_onset':upper['long']<Q(49024,1000),
               'fourfold':upper['all']+Q(16,9)*rho<Q(32,9)}
        for tag,ok in tests.items():
            stats[key+'_'+tag]+=int(ok)
            if ok and tag!='wrong_onset':assert not j
        if tests['weighted']:assert m<2000*R
        cost=upper['all']+49*rho
        if not j:
            for label,value in list(upper.items())+[('full_floor_cost',cost)]:
                if label not in peaks or peaks[label][0]<value:peaks[label]=(value,n)
        ops['same_arm_ledgers']+=1
        items[key]=dict(M=m,primes=R,upper={a:str(v) for a,v in upper.items()},
            width=str(Q(sz,U)),threshold_charge=str(cost),tests=tests)
    return dict(b=b,rate_hi=str(rho),cases=items)


def main():
    ns=list(range(30,3501))+LARGE
    cuts=[max(b for b in range(1,isqrt(n)+1) if b**19<=n**7) for n in ns]
    (HERE/'.work/cuts.txt').write_text(''.join(f'{n} {b}\n' for n,b in zip(ns,cuts)))
    sweep=src.cells.replay_fold.sweep
    active=sweep('owner_scan.cpp')
    full=sweep('../KorialHeight/height_scan.cpp')
    digest=sha256(full).hexdigest()
    assert digest==json.loads((HERE.parent/'KorialHeight/receipt_height.json').read_text())['digest']
    examples,samples,peaks={},{},{}
    ops,stats=Counter(),Counter()
    for n,line,base in zip(ns,active.splitlines(),full.splitlines(),strict=True):
        r=list(map(int,line.split()))
        assert r[0]==n
        item=read(r,list(map(int,base.split())),ops,stats,examples,peaks)
        if n in LARGE+[30,60,210,661,1030,2310,3500]:samples[n]=item
    return dict(all_checks_ok=True,native_operator_receipts=ops,stats=stats,samples=samples,
        examples=examples,peaks={t:[str(x),n] for t,(x,n) in peaks.items()},unit=U,
        occupancy=digest,stream=sha256(active).hexdigest(),shells=len(ns),
        scope='N=30..3500 plus nine, exact full support. wrong_onset omits charges without license. No asymptotic inference.')
if __name__=='__main__':
    assert __debug__
    print(json.dumps(main(),sort_keys=True,separators=(',',':')))
