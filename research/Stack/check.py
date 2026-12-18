import csv,json
from bisect import bisect_right
from refine import recursive_prime_wave_bank
from math import isqrt
from collections import Counter
stats=Counter()
def prefix(x,P):
    # Independent two-array version of retained-prime endpoint ranks.
    h=isqrt(x)
    S=list(range(-1,h));B=[0]+[x//i-1 for i in range(1,h+1)]
    ops=0
    for p in P:
        if p>h:break
        k=S[p-1]
        for i in range(1,min(h,x//(p*p))+1):
            j=i*p
            B[i]-=(B[j] if j<=h else S[x//j])-k
            ops+=1
        for v in range(h,p*p-1,-1):
            S[v]-=S[v//p]-k
            ops+=1
    stats['post_prefix_updates']+=ops
    return B[1]
rows=list(csv.DictReader(open('ledger.csv')))
out=csv.writer(open('post.csv','w'),lineterminator='\n')
out.writerow('N W tag prime_count actual_tail K double_hits post_source_count'.split())
for r,s in zip(rows,csv.DictReader(open('refined.csv')),strict=True):
    n,w,L,end,R,lo,hi=[int(r[k]) for k in 'N W start end rough lo hi'.split()]
    assert all(r[k]==s[k] for k in ('N','W','tag'))
    U=end-1;c=n//2
    P=recursive_prime_wave_bank(U//(c+1))
    m=prefix(U,P)-prefix(L-1,P)
    tail=double=0
    for q in P[bisect_right(P,c):bisect_right(P,n)]:
        f=bisect_right(P,U//q)-bisect_right(P,(L-1)//q)
        assert f<=2
        tail+=f;double+=int(f==2)
        stats['post_owner_rank_differences']+=1
    assert R==m+tail and tail<=int(s['K']) and double<=int(s['K'])-int(s['D'])
    for M in (30,210):
        a=Counter(t%M for t in P if lo<=t<=hi)
        b=Counter((t-2)%M for t in P if lo+2<=t<=hi+2)
        assert sum((a&b).values())==int(s['mod'+str(M)])
    out.writerow([n,w,r['tag'],m,tail,s['K'],double,len(P)])
    stats['post_source_entries']+=len(P)
    stats['rows']+=1
    for key in ['source_count','quotient_updates','crt_terms','target_queries','target_singletons']:
        stats[key]+=int(r[key])
    stats['rank_updates']+=int(s['rank_updates'])
    if r['tag'] in ('old','new'):
        assert int(s['margin'])>0
        stats['positive_stacks']+=1
print(json.dumps(dict(stats),sort_keys=True))
