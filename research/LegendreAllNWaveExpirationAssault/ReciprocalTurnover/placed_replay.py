"""Independent lower-bank read on physical shell addresses with their actual offsets."""
from collections import Counter
from hashlib import sha256
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from replay import frozen, cube_root, pulse
from energy_replay import gram
from projected_replay import projection


def digit_rows(n,b,w,z):
    # Always use the shell itself, with the #171 bank frozen at b.
    lo,hi=n*n,n*n+2*n
    bank=frozen(b)
    assert bank[-1]<=b if bank else b<2
    grid={x:[[],[],[]] for x in range(lo+1+lo%2,hi+1,2)
          if all(not pulse(p,x) for p in bank)}
    # Transpose bPulse d lo a = 1. Composite d are included.
    for d in range(b+1+b%2,n+1,2):
        t=lo//d+1
        for u in range(t+1-t%2,hi//d+1,2):
            x=d*u
            address=grid.get(x)
            if address is None:
                continue
            assert pulse(d,x) and d>1
            early,middle,late=address
            if d<=w:
                early.append(d)
            elif d<=z:
                middle.append(d)
            elif not any(pulse(p,d) for p in early):
                late.append(d)
    return grid


def placed(n, full=False):
    w,z,b = isqrt(n),cube_root(n*n+2*n),cube_root(n)
    grid=digit_rows(n,b,w,z)
    change,raw_change,removed=Counter(),Counter(),Counter()
    j,score,loss,terminal=0,0,0,0
    digest=sha256()
    for x,(early,middle,late) in grid.items():
        m=len(early)
        v=(1-len(middle))*(1-len(late))
        j+=v
        score+=(1-m)*v
        adverse=int(m>1 and v<0)
        if adverse:
            assert m==2 and v==-1
        loss+=adverse
        rebate=max(0,m-1)*max(0,v)
        if early:
            q=early[0]
            removed[q]+=1
            change[q]+=rebate
            raw_change[q]+=v
        else:
            terminal+=v
        assert (1-m)*v-adverse+rebate==int(not early+middle+late)
        digest.update(f'{x} {early} {middle} {late} {adverse} {rebate}\n'.encode())
    j0=j
    f=score-loss
    assert f+sum(change.values())==terminal
    start=f
    rows=[]
    for q in sorted(removed):
        c=j-q*raw_change[q]
        rows.append([q,removed[q],c,f,change[q]])
        f+=change[q]
        j-=raw_change[q]
    assert f==j==terminal
    record=dict(b=b,addresses=len(grid),score=score,raw=j0,linear=j0-score,loss=loss,initial=start,
                terminal=terminal,head_steps=rows,digits_sha256=digest.hexdigest())
    record['gram']=gram(n,grid,b,j0+sum(change.values())-loss,terminal,full)
    record['projection']=projection(n,grid,record['gram']['supply'],terminal,full)

    if full:
        from board_replay import column_choice,wave_run
        record['promotion']=wave_run(n,grid,b)
        record['choice']=column_choice(n,grid,b)
        assert record['choice']['debt']==terminal-start
    return record


def cross_read(row):
    p=placed(row['n'],True)
    assert p['b']==row['b'] and p['addresses']==row['totals']['active']
    assert (p['raw'],p['linear'])==(row['totals']['raw'],row['totals']['raw_linear'])
    assert p['loss']==row['split_slots'] and p['initial']==row['split_floor']
    assert p['terminal']==row['EFT_ON']
    row['head_only']=p
