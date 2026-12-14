"""Independent interval-atom construction for the level-200 exclusion."""
from fractions import Fraction as F
from math import prod
from collections import defaultdict
from itertools import product
small=(2,3,5,7,11,13)
def independent(head):
 ans={}
 for flags in product((False,True),repeat=len(head)):
  s=frozenset(p for present,p in zip(flags,head) if present)
  ans[s]=prod(F(1,p) if present else 1-F(1,p) for present,p in zip(flags,head))
 return ans
def certify(r):
    base=independent(small);delta=F(r['cube_shift']);mask=frozenset(r['cube_mask'])
    for key in base:
     if key <= mask:base[key]+=delta if len(key)%2 else -delta
    assert sum(base.values())==1 and min(base.values())>0
    premass=defaultdict(dict)
    for p,groups,empty in r['rows']:
     groups=list(map(tuple,groups))
     tracked=set().union(*groups)
     rows=[(frozenset(),F(1))]
     for g in groups:
      cuts=sorted(set([F(0),F(1)]+[F(1,q) for q in g]))
      slices=[(frozenset(q for q in g if v<=F(1,q)),v-u) for u,v in zip(cuts,cuts[1:])]
      rows=[(s|a,m*b) for s,m in rows for a,b in slices]
     for s,x in rows:
      if s:
       for t,v in independent(sorted(set(small)-tracked)).items():
        premass[s|t][p]=x*v/p
      else:
       assert x/p==F(empty)
       premass[frozenset()][p]=x/p
    joint=defaultdict(F)
    for s,capacity in base.items():
     cover=premass[s]
     if not s:
      used=F(0)
      for p,m in cover.items():
       joint[frozenset([p])]+=m;used+=m
      assert used==capacity
     else:
      cuts=sorted(set([F(0),capacity]+list(cover.values())))
      assert cuts[0]==0 and cuts[-1]==capacity
      for u,v in zip(cuts,cuts[1:]):
       state=s|frozenset(p for p,m in cover.items() if v<=m)
       joint[state]+=v-u
    assert sum(joint.values())==1 and all(joint.values()) and all(joint)
    count=0
    for d in range(1,201):
     factors=frozenset(q for q in (*small,*(row[0] for row in r['rows'])) if d%q==0)
     if prod(factors)!=d:continue
     actual=sum(m for s,m in joint.items() if factors<=s)
     assert actual==F(1,d),(d,actual)
     count+=1
    return {'evidence_class':'CERTIFIED_FINITE', 'positive_atoms':len(joint),
            'smallest_atom':str(min(joint.values())), 'empty_mass':'0',
            'unit_mass':'1', 'exact_visible_marginals':count}
