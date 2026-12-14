"""Verify a proposed nonempty law by exact rational checks of every visible moment."""
from fractions import Fraction
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
from math import prod
from geometry import primes_to,supported


@cache
def validate(Q):
    path=Path(__file__).with_name('canonical_laws.txt')
    proposals=json.loads(path.read_bytes())
    if str(Q) not in proposals:return None
    doc=proposals[str(Q)]
    return check_law(Q,doc)


def check_law(Q,doc):
    assert doc['Q']==Q
    ps=primes_to(doc['z'])
    s=tuple(doc['small']);t=tuple(p for p in ps if p not in s)
    assert doc['type']=='nonempty' and s==ps[:len(s)] and len(t)>=2 and t[0]*t[1]>Q
    x={int(i):Fraction(v) for i,v in doc['base'].items()}
    assert sum(x.values())==1 and all(v>=0 and 0<=i<(1<<len(s)) for i,v in x.items())
    y={int(p):{int(i):Fraction(v) for i,v in ys.items()} for p,ys in doc['events'].items()}
    assert set(y)==set(t)
    for ys in y.values():
        assert all(0<=v<=x.get(i,0) for i,v in ys.items())
    assert sum(ys.get(0,0) for ys in y.values())>=x.get(0,0)
    # Moment checks with common-denominator integer ticks. This preserves every
    # proposed capacity; all comparisons before here used exact fractions too.
    # Divisibility directly on the tuple of rational denominators. One growing
    # common multiplier is sufficient. Fraction division cancels common factors.
    den=1
    for v in [*x.values(),*(v for ys in y.values() for v in ys.values())]:
        den*=Fraction(v.denominator,den).numerator
    atoms={0:{k:(v*den).numerator for k,v in x.items()}}
    for p,ys in y.items():atoms[p]={k:(v*den).numerator for k,v in ys.items()}
    bit={p:1<<i for i,p in enumerate(s)}
    count=0
    for d,fs in supported(ps,Q):
        cond=next((p for p in fs if p in y),0)
        mask=sum(bit.get(p,0) for p in fs)
        total=sum(a for k,a in atoms[cond].items() if k&mask==mask)
        assert total*d==den
        count+=1
    return {'evidence_class':'CERTIFIED_FINITE','Q':Q,'z':doc['z'],'visible_marginals':count,
            'positive_small_atoms':sum(v>0 for v in x.values()),
            'positive_conditional_events':sum(v>0 for ys in y.values() for v in ys.values()),
            'small_empty_mass':str(x.get(0,0)),'total_large_cover':str(sum(ys.get(0,0) for ys in y.values())),
            'law_sha256':sha256(json.dumps(doc,sort_keys=True,separators=(',',':')).encode()).hexdigest()}


def frontier(n,Q,single_table,baseline):
    proof=validate(Q)
    low=single_table['canonical_main_only']['subtree']['largest_integer_z']
    bound=baseline['best_certificate_from_two_splits']
    if proof and proof['z']<=n:bound=min([proof['z']]+([bound] if bound else []))
    assert bound is None or low<bound
    return {'evidence_class':'CERTIFIED_FINITE','largest_head_proved_positive':low,
            'nonempty_construction_excludes_from':bound,
            'earliest_exact_nonempty_head':bound if bound==low+1 else None,
            'all_allowed_heads_have_positive_minor':low==n,
            'candidate_law':proof if proof and proof['z']<=n else None}
