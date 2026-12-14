"""After opening, test head-component splitting as a constructive null-law algorithm."""
from fractions import Fraction as F
from pathlib import Path
import sys,json
HERE=Path(__file__).resolve().parent
from post import factor_interval
from arithmetic import logtick,logquot,QLOG,SHOW,box

def marked_divisors(factors,Q):
    ids=[1]
    for p,e in factors:
        new=[];pk=1
        for _ in range(e):
            pk*=p
            if pk>Q:break
            new.extend(pk*d for d in ids if pk*d<=Q)
        ids.extend(new)
    return set(ids[1:])

def split_one(n,b,fs,P,idx):
    Q=2*n;L=n*n;benefits=[];free=0;perfect=0;divisor_checks=0;addresses=0
    for i in idx:
        f=fs[i]
        if any(b%p==0 for p,e in f):continue
        lm=f[0][0];main=1;other=[]
        for p,e in f:
            v=1
            for j in range(e):
                if v*p<=Q:v*=p
            if p==lm or lm*p<=Q:main*=v
            else:other.append(v)
        blocks=other+[main];small=[x for x in blocks if x<=n]
        old=marked_divisors(f,Q);seen=set()
        for part in blocks:
            v=part;pows=[]
            for p,_ in f:
                e=0
                while v%p==0:v//=p;e+=1
                if e:pows.append((p,e))
            assert v==1
            ids=marked_divisors(pows,Q)
            assert not seen.intersection(ids)
            seen.update(ids)
        assert seen==old
        addresses+=1;divisor_checks+=len(old)
        if len(blocks)==1:
            if small:free+=logquot(L,small[0])[1]
        elif len(small)==len(blocks):
            best=sum(logquot(L,x)[1] for x in small)
            # Fractional last use may expose extra endpoints. This group
            # optimisation exactly prices the algorithm's full-split move.
            benefits.append((F(best,len(small)-1),len(small)-1))
            perfect+=len(small)-1
        else:
            for x in small:benefits.append((F(logquot(L,x)[1]),1))
    least=P;cap=F(free)
    for price,k in sorted(benefits,reverse=True):
        x=min(least,k);cap+=x*price;least-=x
        if not least:break
    # R < 2 for both rough rails. This lower gap is conservative.
    miss=P*logtick(L)[0]-cap-2*QLOG
    return dict(N=n,W=b,P=P,all_mixed_split_slots=perfect,remaining_slots=least,distinct_divisor_row_marks=divisor_checks,smooth_address_checks=addresses,
                algorithm_shortfall_lower_times_1e9=box(miss.numerator,miss.numerator,QLOG*miss.denominator)[0])
def main():
    rs=[]
    for n in (4096,8192,16384,32768):
        fs,P,_,idx=factor_interval(n)
        for b in (2,6):
            row=split_one(n,b,fs,P,idx);assert row['algorithm_shortfall_lower_times_1e9']>0
            rs.append(row)
    (HERE/'component_post.json').write_text(json.dumps(dict(evidence_class='CERTIFIED_FINITE',
        measurement_stage='post_census',rows=rs),sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
