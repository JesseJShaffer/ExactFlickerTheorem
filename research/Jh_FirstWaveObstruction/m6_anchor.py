"""Reproduce the packed witnesses. Lean checks each digit without trusting the search."""
from pathlib import Path
from probe_native_wave_turnover import generated_primes, unit_slots, pulse


def packets():
    bank=generated_primes(370)
    unit=unit_slots(30,(2,3,5))
    for h,a,b,label in ((1,1,360,'before'),(1,361,523,'after'),(2,1,4484,'dual')):
        lo=a
        indices=0
        while lo<b:
            group=min(13 if lo==1 else lo+512,b)
            yield f'theorem packet_{label}_{indices} : Covers30 {h} {lo} {group} :='
            while lo<group:
                end=min(group,lo+64)
                code=0
                for t in reversed(range(lo,end)):
                    address=next(x for i in range(h) for r in unit if (x:=(t+i)*30+r)
                                 and all(not pulse(p,x) for p in bank if p*p<=x))
                    code=code*(30*h)+(address-t*30)
                anchor='30 '+str(code)+' (F := Nat.factorial 30) rfl' if lo==1 else '367 '+str(code)+' packet_anchor_eq'
                term=f'packet_cover {h} {lo} {end} {anchor}'+' (Nat.le_of_ble_eq_true rfl)'*3+' (by rfl)'
                yield '  '+('Covers30.join ('+term+') <|' if end<group else term)
                lo=end
            indices+=1
            yield ''
        tree=' <| '.join(f'Covers30.join packet_{label}_{i}' for i in range(indices-1))
        if tree:
            tree+=' <| '
        yield f'theorem packet_{label} : Covers30 {h} {a} {b} :='
        yield f'  {tree}packet_{label}_{indices-1}'
        yield ''


if __name__=='__main__':
    path=Path(__file__).with_name('JhM6Thirty.lean')
    assert '\n'.join(packets()) in path.read_text()
    print('Matched all 5,004 packed witness digits')
