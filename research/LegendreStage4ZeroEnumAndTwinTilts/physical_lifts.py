"""Rebuild the post-17 cyclic gap histograms without using the older producer."""
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate
from math import prod
from twin_replay import strike, unpack, LABELS


def rails(p):
    s={k for k in range(p) if strike(p,p+k)}
    assert s=={(p+1)//6,p-(p+1)//6}
    return s


def channel(left,right):
    if left and right:
        return 2
    if left+right>=2:
        return 3
    return left+right


def direct(gaps,p):
    """Take p copies with the same physical phase on both arms. Close at the seam."""
    struck=rails(p)
    out=bytearray()
    merges=bytearray()
    start=last=0
    W=sum(gaps)
    for i,at in enumerate(accumulate(gaps*p),1):
        if at%p not in struck:
            out.append(at-start)
            merges.append(i-last-1)
            start,last=at,i
    assert start==p*W and last==p*len(gaps) and len(out)==(p-2)*len(gaps)
    cols=[Counter() for _ in range(4)]
    for i,b in enumerate(out):
        cols[channel(merges[i-1],merges[i])][out[i-1],b]+=1
    return bytes(out),cols


def lifted_words(gaps,primes):
    """Group equal prefixes. Carry two phase masks and the previous-child
    deletion counters until two consecutive child gaps are known.
    """
    p=primes[-1]
    qs=primes[:-1]
    W=sum(gaps)
    F=prod(qs)
    strikes={q:rails(q) for q in primes}
    # Both digit maps are bijections, so a left-endpoint translation only
    # permutes copies. For a fixed first digit the #163 carry permutes the last.
    assert len({W*j%F for j in range(F)})==F
    assert len({F*W*j%p for j in range(p)})==p
    @cache
    def prefix(d):
        return sum(1<<j for j in range(F)
                   if all((W*j+d)%q not in strikes[q] for q in qs))
    @cache
    def last(d):
        return sum(1<<j for j in range(p) if (W*F*j+d)%p not in strikes[p])
    assert prefix(0).bit_count()==prod(q-2 for q in qs)
    assert last(0).bit_count()==p-2
    # A state counts an exact rectangle of phase digits. A missing old
    # center contributes no deletion in the new promotion.
    cols=[Counter() for _ in range(4)]
    n=len(gaps)
    maxdepth=0
    totalnodes=0
    def walk(indices,d,depth,states):
        nonlocal maxdepth,totalnodes
        by_gap=defaultdict(list)
        for i in indices:
            by_gap[gaps[(i+depth)%n]].append(i)
        for jump,ids in by_gap.items():
            end=d+jump
            before,after=prefix(end),last(end)
            rest=[]
            totalnodes+=1
            maxdepth=max(maxdepth,depth+1)
            for U,V,mid,a,b in states:
                old_mask=U & ~before
                if old_mask:
                    rest.append((old_mask,V,mid,a,b))
                u=U & before
                if not u:
                    continue
                deleted=V & ~after
                if deleted:
                    rest.append((u,deleted,mid,a+(mid==0),b+(mid!=0)))
                v=V & after
                if not v:
                    continue
                if not mid:
                    rest.append((u,v,end,a,b))
                else:
                    cols[channel(a,b)][mid,end-mid]+=len(ids)*u.bit_count()*v.bit_count()
            if rest:
                assert depth<n
                walk(ids,end,depth+1,rest)
    walk(range(n),0,0,[(prefix(0),last(0),0,0,0)])
    assert sum(sum(h.values()) for h in cols)==n*prod(q-2 for q in primes)
    return cols,dict(words=totalnodes,max_depth=maxdepth,first_digits=F,last_digits=p)


def rebuild(d):
    gaps=bytes([1])
    record={}
    for p in (5,7,11,13,17,19):
        old=gaps
        gaps,h=direct(gaps,p)
        if p>=17:
            name={17:"13->17",19:"17->19"}[p]
            assert h==unpack(d["counts"][name])
    W=sum(old)
    # Fully addressed isolated merge on the first post-17 promotion.
    start=0
    for i,delta in enumerate(old):
        mid=start+delta
        end=mid+old[(i+1)%len(old)]
        for j in range(1,19):
            points=[j*W+v for v in (start,mid,end)]
            if [strike(19,v) for v in points]==[0,1,0]:
                assert all(not strike(q,v) for v in points for q in (5,7,11,13,17))
                record["17->19"]=dict(parent_period=W,wave=j,slot=mid,indices=points,
                    width_pair=[mid-start,end-mid],
                    arms=[dict(address=x,source=19,cofactor=x//19,remainder=x%19)
                          for x in (6*points[1]-1,6*points[1]+1)])
                break
        if record:
            break
        start=mid
    assert record
    for i,key in enumerate(LABELS[1:],1):
        primes=(23,29,31,37)[:i]
        hist,stats=lifted_words(gaps,primes)
        assert hist==unpack(d["counts"][key]),key
        record[key]=stats
    return record


if __name__=="__main__":
    from twin_replay import load
    print(rebuild(load()))
