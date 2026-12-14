"""Nonempty probability models verifying global obstructions to supported minorants."""
from fractions import Fraction as F
from math import isqrt,prod
from functools import lru_cache
from geometry import primes_to

@lru_cache(None)
def block_best(tracked, level, p):
    # Free coordinates are independent and all multi-source constraints involve
    # at most one member of each nested block. Exact enumeration of tested block
    # families; ungrouped sources remain independent. The certificate only needs
    # one feasible family, irrespective of optimality in this search.
    choices=[]; available=tracked[:11];fixed=tracked[11:]
    def visit(i,groups,cost):
        if i==len(available):
            groups=groups+[(q,) for q in fixed]
            empty=prod((F(q[0]-1,q[0]) for q in groups),start=F(1));choices.append((empty,tuple(groups)));return
        q=available[i];visit(i+1,[*groups,(q,)],cost)
        for j,g in enumerate(groups):
            if g[0]*q<=level or cost*g[-1]>p:continue
            visit(i+1,groups[:j]+[(*g,q)]+groups[j+1:],cost*g[-1])
    visit(0,[],1)
    return max(choices)

def enclosure(n,Q,small=None):
    small=primes_to(isqrt(Q)) if small is None else tuple(small);mass=prod((F(q-1,q) for q in small),start=F(1));running=F(0);rows=[]
    for p in primes_to(n):
        if p in small:continue
        if p>Q:
            return {'cutoff':p,'method':'unsupported singleton','rows':rows,'empty_mass':str(mass),'cover':str(running)}
        level=Q//p;tracked=tuple(q for q in small if q<=level);conditional,groups=block_best(tracked,level,p)
        cap=prod(prod(g[:-1]) for g in groups);assert cap<=p
        assert all(g[i]*g[j]>level for g in groups for i in range(len(g)) for j in range(i))
        assert sorted(q for g in groups for q in g)==list(tracked)
        contribution=conditional/p
        # In this parameter range every empty allocation fits the small empty cell.
        assert contribution<=mass
        running+=contribution
        rows.append([p,[list(g) for g in groups],str(contribution)])
        if running>=mass:return {'cutoff':p,'method':'nonempty exact CRT moment model','rows':rows,'empty_mass':str(mass),'cover':str(running)}
    return {'cutoff':None,'method':'attempted cover below unit requirement','rows':rows,'empty_mass':str(mass),'cover':str(running)}

def cube_refinement(n,Q,record,head=None):
    # Move alternating mass on a Boolean face whose complete product exceeds Q.
    # All visible divisor moments annihilate this move by pairing one free bit.
    head=primes_to(isqrt(Q)) if head is None else tuple(head); m=len(head); mass=F(record['empty_mass']);cover=F(record['cover']); required=mass-cover
    if required<=0 or m>8: return record
    patterns=range(1<<m);before=[];lower=[]
    for code in patterns:
        used={q for i,q in enumerate(head) if code>>i&1};total=prod((F(1,q) if q in used else F(q-1,q) for q in head),start=F(1));before.append(total)
        max_y=F(0)
        for p,groups,empty in record['rows']:
            tracked={q for g in groups for q in g};active=used&tracked
            if not active:
                val=0 if used else F(empty)
            else:
                val=F(1,p)*prod((F(1,q) if q in used else F(q-1,q) for q in head if q not in tracked),start=F(1))
                for g in groups:
                    j=sum(q in used for q in g)
                    if set(g[:j])!=(set(g)&used):val=0;break
                    val*= (F(1,g[j-1]) if j else 1)-(F(1,g[j]) if j<len(g) else 0)
            max_y=max(max_y,val)
        assert max_y<=total;lower.append(max_y)
    for mask in range(1,1<<m):
        if prod(q for i,q in enumerate(head) if mask>>i&1)<=Q:continue
        subtract=[s for s in patterns if s&mask==s and s.bit_count()%2==0]
        if min(before[s]-lower[s] for s in subtract)>=required:
            record.update(cutoff=record['rows'][-1][0],method='nonempty exact CRT moment model plus alternating face',
                          cube_mask=[q for i,q in enumerate(head) if mask>>i&1],cube_shift=str(required),
                          corrected_empty_mass=str(cover));return record
    return record

def test_all_marginals(record,Q):
    """Independent atom-by-atom reconstruction for the corrected 200-support law."""
    head=primes_to(isqrt(Q));ceiling=record['cutoff'];sources=primes_to(ceiling)
    face=set(record['cube_mask']);shift=F(record['cube_shift']);small={};big={p:{} for p,_,_ in record['rows']}
    for mask in range(1<<len(head)):
        atom=frozenset(p for i,p in enumerate(head) if mask>>i&1)
        s=prod((F(1,p) if p in atom else 1-F(1,p) for p in head),start=F(1))
        if atom<=face:s+=shift if len(atom)%2 else -shift
        small[atom]=s
        for p,groups,empty in record['rows']:
            tracked={q for g in groups for q in g}; seen=atom&tracked
            if seen:
                y=F(1,p)*prod((F(1,q) if q in atom else 1-F(1,q) for q in head if q not in tracked),start=F(1))
                for g in groups:
                    values=[F(1,q) for q in g]; selected=[x for q,x in zip(g,values) if q in atom]; absent=[x for q,x in zip(g,values) if q not in atom]
                    y*=max(0,min(selected,default=1)-max(absent,default=0))
            else:y=F(empty) if not atom else F(0)
            assert 0<=y<=s;big[p][atom]=y
    assert sum(small.values())==1 and sum(x[frozenset()] for x in big.values())>=small[frozenset()]
    checked=0
    for d in range(1,Q+1):
        factors={p for p in sources if d%p==0}
        if prod(factors)!=d: continue
        large=factors-set(head);assert len(large)<=1
        measure=big[next(iter(large))] if large else small
        assert sum(v for subset,v in measure.items() if subset>=factors.intersection(head))==F(1,d)
        checked+=1
    return checked
