from b10_gap import *
from b9_t3 import compute,windows as old
from b9_t3width import windows as old_width
from math import factorial
def cases():
    for tag,X,label,lo,hi in old():
        if tag=='prime_square':yield 'T1a',tag,X,label,lo,hi
    for n in range(9,13):
        a=factorial(n);yield 'T1a','factorial_interior',n,'10sqrt',a+n+1,a+10*isqrt(a)
    for tag,X,label,lo,hi in old_width():
        if label=='alpha65':yield 'T1a',tag,X,label,lo,hi
    for X in (10**7,10**8,10**9,10**10):
        shift=X
        for a in range(60,66):
            width=root(X**a,100)
            yield 'T1b','common_origin',X,str(a),X+1,X+width
            yield 'T1b','disjoint',X,str(a),shift+1,shift+width
            shift+=width
def controls(tag,X,lo):
    return (tag in ('common_origin','disjoint') and X<=10**8 or tag=='prime_square' and X<=10**4
            or tag=='factorial_interior' and lo<10**8)
def build():
    rows=[]
    for topic,tag,X,label,lo,hi in cases():
        h=compute((tag,X,label,lo,hi),'native');ps=conductors(isqrt(hi),'native')
        pinned=run(lo,hi,6,h['z4'],ps)
        assert pinned['totals']['survivors']==h['OMC'][5] and pinned['totals']['first_other_arm']==h['H1']['J_both']
        tests=[]
        if topic=='T1a' and controls(tag,X,lo):
            for mode,seed in [(1,0),(2,17),(2,271),(2,65537)]:
                tests.append(run(lo,hi,6,h['z4'],ps,mode,seed,depth=0))
        rows.append(dict(topic=topic,twin=h,pinned=pinned,controls=tests))
    return rows
def audit(rows):
    checked=control_checked=0
    for r,case in zip(rows,cases(),strict=True):
        topic,tag,X,label,lo,hi=case
        h=compute((tag,X,label,lo,hi),'audit');assert h==r['twin']
        first,n=lattice(lo,hi,6);lp,gp,_,truth=owners(first,first+6*(n-1)+2,'audit')
        a,b=lp[::3],lp[1::3];z=h['z4']
        head=((a==0)|(a>z))&((b==0)|(b>z))
        win=truth[::3].astype(bool)&truth[1::3].astype(bool)
        state=(2*head.astype(np.uint8)-win.astype(np.uint8))
        q=r['pinned'];assert masksha(state)==q['mask_sha256'] and tiles(state,first,6,lo,hi,4)==q['tiles']
        # On pinned sites the first dying conductor is the minimum of the two arm LPFs.
        minimum=np.where(a==0,b,np.where(b==0,a,np.minimum(a,b)))
        death=np.bincount(minimum[head].astype(np.int64),minlength=isqrt(hi)+1)
        for row in stage_rows(q):assert row[2]+row[3]==death[row[0]]
        for control in r['controls']:
            # Independent replay of the recorded shared translations, rebuilding the mask in slot space.
            phys=first+6*np.arange(n,dtype=np.int64); ids=np.flatnonzero(head);live=np.ones(len(ids),bool)
            for row in stage_rows(control):
                p,phase=row[:2]
                x=phys[ids];hit=((x>=p*p)&(x%p==phase))|((x+2>=p*p)&((x+2)%p==phase))
                assert int((live&hit).sum())==row[2]+row[3];live&=~hit
            state=np.zeros(n,np.uint8);state[ids]=2-live
            assert masksha(state)==control['mask_sha256'];control_checked+=1
        checked+=n
    return dict(soundness_violations=0,windows=len(rows),twin_slots=checked,translated_controls=control_checked)
