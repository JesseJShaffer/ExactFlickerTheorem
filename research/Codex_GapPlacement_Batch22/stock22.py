"""Recover per-bank stock and the two chiral void coefficients from the exact factor sheets."""
from collections import Counter
import hashlib
import json
import numpy as np
from common22 import HOME_DIR, WORK, receipt
from gold22 import cube, layouts


def main():
    gold = json.loads((HOME_DIR/'gold22.json').read_bytes())
    minimum=min(row['reserve'] for v in gold['factorials'] for row in v['rows'])
    output = []
    for level in gold['factorials']:
        n = level['n']
        base, g, widths, sheets = layouts(n)
        arr = np.memmap(WORK/f'gold{n}.bin', dtype='<u8', mode='r').reshape(-1,5)
        lookup = {}
        start = 0
        for (m, off, count), (x, length, digest) in zip(sheets,level['source_sheets'],strict=True):
            sheet = arr[start:start+count]
            assert x==m*(base//8)+off and length==count and hashlib.sha256(sheet).hexdigest()==digest
            lookup.setdefault(m,[]).append((x,x+2*(count-1),sheet))
            start += count
        assert start==len(arr)
        def at(m,x,count):
            for left,right,sheet in lookup[m]:
                if left<=x and x+2*(count-1)<=right and (x-left)%2==0:
                    j=(x-left)//2
                    return sheet[j:j+count]
            raise ValueError('Physical clip has no source sheet')
        for row in level['rows']:
            E,d,A,low = base+row['rail'],row['d'],row['A'],row['low']
            size=widths[A]//2-g
            m=3 if row['native'] else 0
            lower=at(m,low,size)[:,0]
            def reflected(target):
                return at(8-m,target-low-2*(size-1),size)[::-1]
            old=reflected(E)[:,0]
            upper=reflected(E+d)
            new=upper[:,0]
            delta=2*np.arange(size)
            release=(lower==0)&(old!=0)&(np.gcd((E-low)%d-delta,d)==1)
            held=(lower==0)&(old==0)
            losses=(new!=0)&(new<=cube(E+d-low))
            ledgers=[]
            for bank in (held,release):
                stock=bank&~losses
                loss=stock&(new!=0)
                L=int(loss.sum()); H=int(stock.sum())
                assert L<=H
                ledgers.append([int(bank.sum()),H,L,H-L])
            assert sum(v[3] for v in ledgers)==row['reserve']
            upper_rough=new>row['mid']
            wheel=(lower==0)|(lower>29)
            top=upper_rough&wheel
            squares=top&((upper[:,4]&255)==3)
            assert (top&~(squares|((upper[:,4]&255)==2))).sum()==0
            assert list(map(int,(upper_rough.sum(),top.sum())))==row['top'][1:3]
            # Positive and negative lower-arm signs remain separated in each coefficient.
            void=[]
            for r in (1,3):
                selected=(lower==0)&((low%4+delta)%4==r)
                void.append([int((selected&(new==0)).sum()),int((selected&(new!=0)).sum())])
            assert [v[0] for v in void]==row['chiral']
            ids=np.flatnonzero((lower==0)&(new==0))
            assert len(ids)==row['reserve']
            selected=ids if len(ids)==minimum else ids[:1]
            addresses=[low+2*int(i) for i in selected]
            output.append(dict(witness_lower=addresses,n=n,native=row['native'],rail=row['rail'],A=A,d=d,banks=ledgers,
                               top=[int(squares.sum()),int(top.sum()-squares.sum())],void=void))
    receipt('stock22',dict(rows=output,bank_fields=['candidate','post_head','distinct_tail_loss','reserve'],
                           top_fields=['square','distinct_semiprime'],void_fields=['degree_zero','degree_one']))


if __name__=='__main__':
    main()
