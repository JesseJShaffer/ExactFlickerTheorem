"""Prescribed target F=E+d: intersect actual physical owner sheets with both banks."""
from fractions import Fraction
from math import factorial
import json
import numpy as np
from gold_factors23 import ranges,narrow_clips,widths
from native23 import HERE,WORK,receipt
from widths23 import Sheets,six,pieces

CHARTS=[(w,m) for w in (60,240,840,2310,4620,30030) for m in (30,210)]

def iroot3(n):
    a,b=0,1<<((n.bit_length()+2)//3)
    while b-a>1:
        m=(a+b)//2
        if m**3<=n:a=m
        else:b=m
    return a

def occupancy(cell,stock,tail):
    size=int(cell.max())+1
    count=np.bincount(cell[stock],minlength=size)
    losing=np.bincount(cell[stock&tail],minlength=size)
    assert (losing<=count).all()
    return [int(np.count_nonzero((count!=0)&(count==losing))),int(np.count_nonzero(count)),
            int((count-losing).sum())]

def catalog(n,sheets):
    source=Sheets(WORK/f'narrow{n}.bin',ranges(n))
    assert source.hashes==[v[:3] for v in sheets]
    rows=[]
    for native,r,d,A,lo,hi,g in narrow_clips(n):
        E=factorial(n)+r;F=E+d
        L=source.get(lo,hi);O=source.get(E-hi,E-lo)[::-1];N=source.get(F-hi,F-lo)[::-1]
        before=six(L[:-g],O[:-g]);after=six(L[g:],N[g:])
        exit_w=six(L[:g],O[:g])[-1];new_w=six(L[-g:],N[-g:])[-1]
        l=L[g:-g];o=O[g:-g];p=N[g:-g];a=lo+2*g;delta=2*np.arange(len(l),dtype=np.int64)
        held=(l==0)&(o==0);release=(l==0)&(o!=0)&(np.gcd((E-a)%d-delta,d)==1)
        cut=iroot3(F-a);head=(p!=0)&(p<=cut);tail=p>cut
        charts=[]
        for w,mod in CHARTS:
            cell=((a%w+delta)//w)*(mod//2)+(a%mod+delta)%mod//2
            banks=[occupancy(cell,mask&~head,tail) for mask in (held,release)]
            charts.append([w,mod,sum(v[0] for v in banks),sum(v[1] for v in banks),sum(v[2] for v in banks)])
        banks=[]
        for mask in (held,release):
            post=mask&~head;loss=int(np.count_nonzero(post&tail))
            banks.append([int(mask.sum()),int(post.sum()),loss,int(post.sum())-loss])
        ids=np.flatnonzero((l==0)&(p==0));win=len(ids);stock=sum(v[1] for v in banks);loss=sum(v[2] for v in banks)
        assert all(v[-1]==win for v in charts) and win==stock-loss
        assert before[-1]==int(held.sum())+exit_w and after[-1]==win+new_w
        address=[a+2*int(i) for i in ids]
        ledger=[]
        for start,last,tl,tu,borrow in pieces(F,a,hi-2*g,A):
            i=(start-a)//2;j=(last-a)//2+1
            for lane in (1,3):
                k=i+((lane-start)%4)//2
                if k>=j:continue
                ll=l[k:j:2];uu=p[k:j:2];x=a+2*k
                owners=[]
                for v,own in ((x,int(ll[0])),(F-x,int(uu[0]))):
                    own=own or v;co,rem=divmod(v,own);assert not rem
                    owners.append([own,co,rem])
                ledger.append([tl,tu,borrow,lane,(F-lane)%4,six(ll,uu),owners])
        assert sum(v[5][-1] for v in ledger)==win and sum(v[5][0] for v in ledger)==len(l)
        rows.append(dict(n=n,native=native,rail=r,d=d,A=A,clip=[a,hi-2*g],width=widths(n)[A],
                         omc=[before,after],enter_exit=[new_w,exit_w],banks=banks,charts=charts,
                         post_loss=str(Fraction(loss,stock)),reserve=win,winners=address,ledger=ledger))
    return rows

if __name__=='__main__':
    data=json.loads((HERE/'gold_sheets23.json').read_text())
    receipt('gold23',dict(chart_fields=['wave','mod','saturated','occupied','reserve'],
       bank_fields=['initial','post_head','tail_loss','reserve'],
       rows=[row for n in range(23,26) for row in catalog(n,data[str(n)])]))
