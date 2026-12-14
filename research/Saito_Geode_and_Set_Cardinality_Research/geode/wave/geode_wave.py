"""Compare Boolean incidence moments and a hyper-Catalan specialization on true waves."""
from argparse import ArgumentParser
from fractions import Fraction
from math import comb, isqrt
from quartic_geode import quartic_count
from pathlib import Path
import json
import sys

def intersection_ranks(counter, first, last, depth):
    # If k distinct residual owners hit a physical slot, their product divides it.
    k = 0
    d = 1
    for p in counter.primes[depth:]:
        if p*p > last or d*p > last:
            break
        d *= p
        k += 1
    return k

def rank_three_interval(m, cap):
    size, singles, pairs = m[:3]
    if cap > 3:
        raise ValueError('This two-moment formula needs rank <=3.')
    min_triples = max(0,-((singles-2*pairs)//3))
    max_triples = min(pairs//3, size-singles+pairs)
    if cap < 3:
        min_triples = max_triples = 0
    assert min_triples <= max_triples
    return size-singles+pairs-max_triples, size-singles+pairs-min_triples

def catalan(d):
    return comb(2*d,d)//(d+1)

def signed_layer(tuples, bank, score_key, tick):
    score = 0
    for c in tuples:
        weight = bank(c['j'])
        l,u=c[score_key]
        score+=weight*(tick(c['last'])+1)*u if weight>0 else weight*tick(c['first'])*l
    return score

def run(set_wave, n, a, b):
    beta=Fraction(9,8)
    L=n*n; P=L+n; U=L+2*n
    cube = set_wave.SetCounter.for_endpoint(U//a)
    depth = sum(p<=97 for p in cube.primes)
    cutoff=set_wave.floor_root(n**beta.numerator,beta.denominator)
    out={}
    for name,(x,y) in {'both':(L,U),'lower':(L,P),'upper':(P,U)}.items():
        rows=[]
        for j in range(a,b+1):
            A,B=max(cutoff,x//j)+1,y//j
            if A>B:continue
            rank=intersection_ranks(cube,A,B,depth)
            if rank>3:
                raise ValueError(f'Cell {j} has potential rank {rank}; split or use higher moments.')
            m=cube.moments(A,B,depth)
            h3=m[3];h2=m[2]-3*h3;h1=m[1]-2*h2-3*h3;h0=m[0]-h1-h2-h3
            hist=[h0,h1,h2,h3]
            assert h0 == cube.cube_count(A,B) and min(hist)>=0
            bilinear = quartic_count(cube,A,B,97)
            adaptive_head = set_wave.floor_root(B,4)
            adaptive = quartic_count(cube,A,B,adaptive_head)
            assert bilinear['prime_count']==adaptive['prime_count']==h0
            assert bilinear['moments']==m[:3] and bilinear['square_branch']==h2
            # Integrate S=1+z*h*S^2 and G=(S-1)/(z*h) symbolically at each rank.
            # The G series is S^2, including the h=0 fibre by formal substitution.
            sums=[sum(value*(k**d) for k,value in enumerate(hist)) for d in range(4)]
            slayers=[catalan(d)*sums[d] for d in range(4)]
            glayers=[catalan(d+1)*sums[d] for d in range(4)]
            assert slayers[0]==m[0] and glayers[1]==2*m[1]
            assert sum((-1)**d*m[d] for d in range(4))==h0
            low,high=rank_three_interval(m,rank)
            assert low<=h0<=high
            rows.append({'j':j,'first':A,'last':B,'moments':m[:4],
                         'hist':hist,'rank_cap':rank,'S_layers':slayers,'G_layers':glayers,
                         'square_branch':bilinear['square_branch'],'adaptive_head':adaptive_head,
                         'adaptive_square_branch':adaptive['square_branch'],
                         'ordinary':[max(0,m[0]-m[1]),min(m[0],m[0]-m[1]+m[2])],
                         'rank_two_moment':[low,high],'point':[h0,h0]})
        scores={}
        for bank,f in set_wave.make_banks().items():
            score={key:signed_layer(rows,f,key,set_wave.floor_log_tick)
                   for key in ('ordinary','rank_two_moment','point')}
            assert score['point']<=score['rank_two_moment']<=score['ordinary']
            scores[bank]=score
        out[name]={'scores':scores,'rows':rows,
           'totals':{key:[sum(row[key][d] for row in rows) for d in range(4)]
                     for key in ('hist','moments','S_layers','G_layers')},
           'second_order_exact_cells':sum(l==u for row in rows
                                          for l,u in [row['rank_two_moment']])}
    return out

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('--sets',type=Path,required=True,help='Directory containing refactored set_wave.py')
    p.add_argument('--n',type=int,default=10000);p.add_argument('--j',nargs=2,type=int,default=[31,60])
    p.add_argument('--output',type=Path)
    args=p.parse_args()
    sys.path.insert(0,str(args.sets.resolve()))
    import set_wave
    result=run(set_wave,args.n,*args.j)
    check = set_wave.SetCounter.for_endpoint(415)
    barriers = [quartic_count(check,low,low+86,3) for low in (239,329)]
    assert barriers[0]['moments']==barriers[1]['moments']==[30,18,3]
    assert [obj['square_branch'] for obj in barriers]==[3,0]
    assert [obj['prime_count'] for obj in barriers]==[15,14]
    # Independent address oracle over small and custom intervals only.
    class_tests=0
    for a in range(2,4200,29):
        b = a+28
        c = set_wave.SetCounter.for_endpoint(b)
        prime_count=sum(all(q%d for d in range(2,isqrt(q)+1)) for q in range(a,b+1))
        fit = quartic_count(c,a,b,max(2,set_wave.floor_root(b,4)))
        assert fit['prime_count']==prime_count
        class_tests+=1
    receipt={'N':args.n,'j':args.j,'bank_unit':'log(2)/(256*20)','finite_projections':result,
             'contiguous_equal_moment_barrier':dict(intervals=[[239,325],[329,415]],head=3,results=barriers),
             'independent_small_interval_checks':class_tests}
    if args.output:args.output.write_text(json.dumps(receipt,indent=2)+'\n')
    for name,data in result.items():
        print(name,data['scores']['canonical_30'],data['second_order_exact_cells'],data['totals'])
if __name__=='__main__':main()
