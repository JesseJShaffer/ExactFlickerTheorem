"""Exposure unions for the indexed species and overlapping pronic clips."""
from collections import Counter,defaultdict


def families(n,rows,tags):
    # The lower and upper halves cover the shell. A third clip straddles the seam.
    left=n*n+n
    bins={x: (('lower',) if x<=left else ('upper',))+
          (('middle',) if 2*abs(x-left)<=n else ()) for x in rows}
    return {"species":{x:(tags[x],) for x in rows},"pronic":bins}


def expose(rows,groups,columns,W,depths,pilots):
    """Split actual positions and preserve the witnessing clip for each strike."""
    by_key=defaultdict(list)
    for (p,r),col in columns.items():
        for x in col:
            for color in groups[x]:
                by_key[p,p*r,color].append(x)
    check=defaultdict(list)
    for x in rows:
        for color in groups[x]:
            for p in rows[x]:
                check[p,x%(W*p),color].append(x)
    assert check==by_key
    for M,reading in zip(depths,pilots,strict=True):
        interior=set()
        for (p,rem,color),col in by_key.items():
            interior.update((x,color) for x in col[M:-M])
        for x,colors in groups.items():
            if any((x,c) not in interior for c in colors):
                reading.add(x)


def score_frame(rows,E,marks,groups,owners,bound,primes):
    assert primes<=E<=marks<=set(rows)
    num=len(set(c for cs in groups.values() for c in cs))
    spent=Counter(rows[x][0] for x in marks-primes)
    cap=bound*num
    assert all(count<=min(owners[p],cap) for p,count in spent.items())
    bill=sum(min(v,cap) for v in owners.values())
    assert len(marks)-len(primes)<=bill
    return dict(frames=num,exposed=len(marks),added=len(marks-E),prior_floor=len(marks)-bill)
