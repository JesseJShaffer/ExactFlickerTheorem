"""Same physical carrier read in address order and by conic columns."""
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.dont_write_bytecode=True
sys.path.insert(0,str(HERE.parent/'ProjectiveGram'))
from replay_fano import U,CASES,src,Q,Counter,LARGE,sha256,isqrt,json
from replay_powers import frozen,pulse,cube_root,towers
src.cells.replay_fold.HERE=HERE
labels='M R Lraw I Iall J reps K P F B bad H H0'.split()


def direct(n,raw,ops,ex):
    bank=frozen(n)
    counts=Counter()
    b=cube_root(n)
    cells=src.cells.direct(n)
    for x in range(n*n+1,n*n+2*n+1):
        if any(pulse(p,x) for p in bank if p<=b): continue
        counts['M']+=1
        powr=towers(x,bank)
        counts['Lraw']+=sum(p<=isqrt(n) for p,v in powr)
        t=x%12 if x%12!=1 else 5
        hits=[p for p,v in powr if isqrt(n)<p<=n]
        bad=[p for p in hits if p%12 not in (1,t)]
        counts['Iall']+=len(bad)
        if powr[0][0]<=isqrt(n):continue
        counts['R']+=1
        h=len(hits)
        f=sum(Q(2*a*c,x).denominator==x for a,c in cells.get(x,[]))
        assert (not f)==bool(bad)
        counts['I']+=len(bad)
        counts['J']+=h-len(bad)
        counts['bad']+=int(not f)
        counts['P']+=int(h==0)
        counts['K']+=int(h==1 and x==hits[0]**3)
        counts['F']+=f
        counts['B']+=h*f
        counts['H']+=h
        counts['H0']+=1 if bad else h
        counts['reps']+=sum(p<v for p,v in powr)
        ops['independent_screened_rows']+=1
        if bad and n==210 and len(bad) not in ex:
            ex[len(bad)]=dict(x=x,n=n,slot=x%30,wave=x//30,p=bad[0],u=x//bad[0],t=t,
                              short=hits,inert=bad,phase=powr,cells=f)
    assert all(counts[t]==raw[t] for t in labels)


def read(n,row,tokens,stats,ops,ex):
    s=isqrt(n)
    F=row[9:18]
    H=row[18:27]
    m=[0]*3
    nz=[0]*3
    low=[0]*9
    live=[0]*9
    abs_err=[0]*9
    raw=[0]*9
    width=[0]*9
    for idx in range(27,len(row),10):
        p=row[idx]
        if p<=s:continue
        for k in src.SPLIT[p%12]:
            m[k]+=2*U//(p+1)
            nz[k]+=1
            for i in range(3):
                j=3*k+i
                h=row[idx+1+j]
                raw[j]+=h
                v=2*F[j]*U//(p+1)
                abs_err[j]+=abs(h*U-v)+1
                if p+1<=2*F[j]:
                    low[j]+=v
                    live[j]+=h
                    width[j]+=1
    assert raw==H
    small={}
    for i,z in enumerate(CASES):
        a=dict(zip(labels,tokens[i::3]))
        if not i and (n<=140 or n in (210,511,1024,2310)): direct(n,a,ops,ex)
        M,R,L,I,Iall,J,reps,K,P,f,bill,bad,h,h0=a.values()
        assert f==sum(F[i::3]) and bill==sum(H[i::3])
        assert f==R+J-I-reps and 2*(R-I)<=f+P+K and K<=1 and bill+P>=f
        assert M-R<=L and I<=Iall and h0<=h
        ops['coincident_chart_and_address']+=1
        lo=sum(m[k]*F[3*k+i] for k in range(3))
        hi=lo+sum(nz[k]*F[3*k+i] for k in range(3))
        err=Q(bill*U-lo,U)
        rat=Q(max(a+b for a,b in zip(m,nz)),U)
        spare=1-rat
        cost0=Q(M-R+I)+Q(K,2)
        dh=Q(sum(live[i::3])*U-sum(low[i::3]),U)
        dl=dh-Q(sum(width[i::3]),U)
        abs_late=Q(sum(abs_err[i::3]),U)
        assert 2*spare*(M-cost0)<=(1+spare)*P+err
        for label,check in [
                ('unweighted_bill',R>h),
                ('flat_early',L+Iall<M),('first',cost0<M),
                ('no_inert',M-R+h+Q(K,2)<M),
                ('no_orientation',2*spare*(R-h-Q(K,2))>err),
                ('unsigned',2*spare*(M-cost0)>abs_late),
                ('off_unmatched',2*spare*(M-L-Iall-Q(K,2))>err),
                ('signed',2*spare*(M-cost0)>err),
                ('per_address',2*spare*(R-bad-Q(K,2))>err),
                ('dense_naive',cost0+2*dh<Q(15,16)*M),
                ('dense_actual',cost0+2*(dh+bill-sum(live[i::3]))<M and rat<=Q(3,4)),
                ('character',spare*(R+J-I-reps)>err)]:
            good=bool(check and spare>0)
            stats[z+'_'+label]+=int(good)
            if i and label not in ('flat_early','first','dense_naive'):assert not good
        small[z]=dict(**a,rUpper=str(rat),Dupper=str(err),Dlower=str(Q(bill*U-hi,U)),
            dense=[str(dl),str(dh)],directed_rhs=str(cost0+2*dh),abs_upper=str(abs_late),
            reserve=str(2*spare*(M-cost0)-err))
    return small


def main():
    angular=src.cells.replay_fold.sweep('../RailPressure/pressure_scan.cpp')
    digest=sha256(angular).hexdigest()
    assert digest==json.loads((HERE.parent/'RailPressure/receipt_pressure.json').read_text())['sha256']
    inv=src.cells.replay_fold.sweep('rail_scan.cpp')
    samples={}
    stats,ops=Counter(),Counter()
    ns=[]
    ex={}
    for line,other in zip(angular.splitlines(),inv.splitlines(),strict=True):
        n,*r=map(int,line.split())
        m,*u=map(int,other.split())
        assert n==m and len(u)==3*len(labels)
        ns.append(n)
        a=read(n,r,u,stats,ops,ex)
        if n in [30,60,210,2310,3500]+LARGE:samples[n]=a
    assert ns==list(range(30,3501))+LARGE
    return dict(all_checks_ok=True,counts=stats,examples=ex,samples=samples,unit=U,
        native_operator_receipts=ops,source=digest,ledger=sha256(inv).hexdigest(),shells=len(ns),
        scope="The dense-only shortcut is tested below its proved onset solely to detect false positives.")
if __name__=='__main__':
    assert __debug__
    print(json.dumps(main(),sort_keys=True,separators=(',',':')))
