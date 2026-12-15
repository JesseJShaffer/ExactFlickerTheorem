"""Price and integer grid on identical shifts. All interval endpoints are rational."""
from fractions import Fraction as Q
from transfer_replay import physical_area


def run(towers,ranks,pulse,crest):
    out=[]
    ncheck=0
    # 69314718/10^8 < ln 2 < 69314719/10^8 via atanh(1/3).
    part=Q(0)
    t=Q(1,3)
    for i in range(12):
        part+=2*t/(2*i+1)
        t/=9
    lo=Q(69314718,100000000)
    hi=Q(69314719,100000000)
    assert lo<part<part+2*t*Q(9,8)<hi
    for row in towers["rows"]:
        n=row["n"]
        x=n*n
        L,H=row['L'],row['H']
        a=[0]+[physical_area(x,H,L,j) for j in range(1,n+1)]
        cells={d:sum(a[j] for j in range(1,n+1) if pulse(d,j)) for d in row["columns"]}
        assert cells[1]==sum(a)
        grids={}
        for d in cells:
            # Independent vertical return through the periodic remainder primitive.
            assert cells[1]-d*cells[d]==sum((j%d-(j-1)%d)*a[j] for j in range(1,n+1))
        for W,item in row['rulers'].items():
            D=item['D']
            head=[p for p in (2,3,5,7,11,13) if pulse(p,W)]
            full=sum(a[j]*(W*int(all(not pulse(p,j) for p in head))-(W-D)
                       -D*(crest(j)-crest(j-1))) for j in range(1,n+1))
            def unit(prefix,d):
                return cells[d] if not prefix else unit(prefix[1:],d)-unit(prefix[1:],d*prefix[0])
            c=cells[1]-cells[2]-cells[3]-cells[5]+cells[30]
            assert full==W*unit(head,1)-(W-D)*cells[1]-D*c
            r=ranks['rows'].get(n,ranks['rows'].get(str(n)))
            if r is not None:
                b=r['by_W'].get(W,r['by_W'].get(str(W)))
                assert sum(x['grid'] for x in b.values())==29*full
                ncheck+=1
            # Correct the rounded owner readings outwards by the actual signed hits.
            # Tighter direct physical brackets use the positive and negative holding times.
            raw=item['raw']
            pos=item['counts']['plus_hold']
            neg=item['counts']['minus_hold']
            v=Q(raw-neg,row['K'])
            u=Q(raw+pos,row['K'])
            denom=D*L*H
            l=min(lo*v,hi*v)/denom
            h=max(lo*u,hi*u)/denom
            assert l<=h
            grid=Q(full,denom)
            def bracket(x,y):
                return [x*1000000//1,-(-y*1000000//1)]
            grids[W]=dict(off=bracket(l,h),reference=bracket(grid,grid),on=bracket(l-grid,h-grid))
        out.append(dict(N=n,grids=grids))
    return dict(rows=out,checked=ncheck,scope="Units 1/1000000 of D*L*H. OFF is the uncentered log-weighted exterior change, ON subtracts the unit-price integer grid on identical held shifts. Signs use the whole crest including j=1 whose correction vanishes. Independent check uses the prior #026 rank ledger and strips its reference multiplier 29. These intervals enclose natural logarithms directly, not the integer price of earlierBill.")
