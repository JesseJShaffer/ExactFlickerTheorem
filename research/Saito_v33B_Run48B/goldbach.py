"""Prospective LPF-cofactor source rows. No destination-indexed bitmap.
The schedule is fixed before row evaluation; costs exclude no discovery work.
"""
from collections import Counter
from bisect import bisect_right
from common import root,prod,ceildiv,count_ap,crt,mask
CASES=((518400,30031,150149,13,59,59),(250000000,510511,600599,17,59,59),(1000000000,1021021,1201199,17,499,997),(10000000000,510511,600599,17,499,499))

def head_residues(head,E):
    R=[0];W=1
    for p in head:
        i=pow(W,p-2,p)  # prime inverse (no extended Euclid)
        R=[r+W*((b-r)*i%p) for r in R for b in range(p) if b and b!=E%p]
        W*=p
    return W,R

def row_cutoff(E,a,b,q,cL,cU):
    # Entirely a priori; upper-arm cofactor horizon plus base prefix.
    return min(root(E-a),cU+root((E-a)//q)) if q>cL else cU

def source_rows(E,a,b,head,P,cL,cU):
    schedules={q:row_cutoff(E,a,b,q,cL,cU) for q in P if head[-1]<q<=root(b)}
    count=Counter(); out={}
    for arm,lo,hi,c,opp in ((0,a,b,cL,cU),(1,E-b,E-a,cU,cL)):
        rr=[]
        for q in P:
            if q<=head[-1]:continue
            if q*q>hi:break
            l=max(q,ceildiv(lo,q));h=hi//q
            if l>h:continue
            count['source_rows']+=1
            base=(1<<(h-l+1))-1
            for p in head:
                base &= ~mask(l,h,p,0)
                base &= ~mask(l,h,p,E*pow(q%p,p-2,p)%p)
                count['head_phase_masks']+=2
                if not base:break
            if not base:continue
            for p in P:
                if p<=head[-1]:continue
                if p>min(q-1,root(h)):break
                base &= ~mask(l,h,p,0);count['cofactor_earlier_masks']+=1
                if not base:break
            if not base:continue
            raw=base.bit_count();cur=base;cut=schedules[q] if arm==0 else opp
            prefix=raw;credits=[]
            for p in P:
                if p<=head[-1]:continue
                if p>cut:break
                if p>opp and not credits:prefix=cur.bit_count()
                top=min(h,(E-p*p)//q)
                if top<l or not cur:continue
                before=cur.bit_count()
                if p==q:
                    if E%q==0:cur &= ~((1<<(top-l+1))-1)
                else:cur &= ~mask(l,h,p,E*pow(q%p,p-2,p)%p,clip_b=top)
                count['opposite_phase_masks']+=1
                if p>opp and before>cur.bit_count():credits.append((p,before-cur.bit_count()))
            if not credits:prefix=cur.bit_count()
            # Prefix is recorded exactly, even if early cutoff extensions had no hits.
            rr.append({'q':q,'base':raw,'residual':prefix,'extension_credit':sum(z for p,z in credits),'d':cut,'credits':credits})
        out[arm]=rr
    return out,dict(count),schedules

def symbolic_pair(E,a,b,q,p,head,P,W,K):
    """Exact CRT progression with a conservative union exclusion. No mask.
    A complete 4W tile in the progression index has 4*K_W head-clear positions.
    For the clipped fragment we charge every forbidden phase, hence a lower bound.
    """
    a=max(a,q*q);b=min(b,E-p*p)
    if a>b:return 0,0,0
    if q==p:
        if E%q:return 0,0,0
        r,d=0,q
    else:r,d=crt(0,q,E%p,p)
    l=ceildiv(a-r,d);h=(b-r)//d
    if l>h:return 0,0,0
    n=h-l+1;checks=0
    # Full 4W index tiles have exactly 4K eligible head phases because d
    # is invertible mod W, and the extra factor four only repeats head support.
    full,rem=divmod(n,4*W);tail=l+full*4*W
    head_loss=0
    for s in head:
        inv=pow(d%s,s-2,s)
        head_loss+=sum(count_ap(tail,h,s,(t-r)*inv%s) for t in {0,E%s});checks+=len({0,E%s})
    cap=full*4*K+max(0,rem-head_loss)
    if not cap:return 0,n,checks
    # On the cofactor progression all raw intersection sites already satisfy square onset.
    # Prior owner checks can be contracted to sqrt(cofactor) with q/u >= q.
    forbidden={}
    for s in P:
        if s>max(min(q-1,root(b//q)),min(p-1,root((E-a)//p))):break
        if s not in head and s<q and s*s<=b//q:forbidden.setdefault(s,set()).add(0)
        if s not in head and s<p and s*s<=(E-a)//p:forbidden.setdefault(s,set()).add(E%s)
    # count each residue-class debit, not its destination list.
    for s,ph in sorted(forbidden.items()):
        if d%s==0:
            debit=n if r%s in ph else 0;checks+=1
        else:
            inv=pow(d%s,s-2,s)
            debit=sum(count_ap(l,h,s,(t-r)*inv%s) for t in ph);checks+=len(ph)
        cap-=debit
        if cap<=0:return 0,n,checks
    return cap,n,checks

def run_one(spec,P):
    E,a,b,hm,cL,cU=spec;head=P[:bisect_right(P,hm)];W,Rmod=head_residues(head,E);K=len(Rmod)
    R=sum(count_ap(a,b,W,r) for r in Rmod)
    rows,ops,schedule=source_rows(E,a,b,head,P,cL,cU)
    F=R-sum(r['base'] for r in rows[0] if r['q']<=cL)-sum(r['residual'] for r in rows[1] if r['q']<=cU)
    L=sum(r['residual'] for r in rows[0] if r['q']>cL);U=sum(r['residual'] for r in rows[1] if r['q']>cU)
    credit=sum(r['extension_credit'] for r in rows[0] if r['q']>cL)
    # Independent symbolic CRT credit over the predetermined schedule, with no use of row hit identities.
    sym=0;raw=0;checks=0;pairvisits=0;positive=[]
    for q,d in schedule.items():
        if q<=cL:continue
        for p in P[bisect_right(P,cU):bisect_right(P,d)]:
            z,n,k=symbolic_pair(E,a,b,q,p,head,P,W,K);sym+=z;raw+=n;checks+=k;pairvisits+=1
            if z:positive.append([q,p,z])
    assert 0<=sym<=credit and F>=max(L,U)
    # Exact 4W-lift of bilateral head coset and shared-source square absorber tested via divisibility valuations.
    assert K==prod(p-len({0,E%p}) for p in head)
    tile=4*W;lifted=4*K
    return {'E':E,'clip':[a,b],'head':head,'W':W,'K_W':K,'K_4W':lifted,'tile_width':tile,'R':R,'cL':cL,'cU':cU,'F':F,'L_tail':L,'U_tail':U,'base_floor':F-L-U,'schedule_credit':credit,'floor':F-L-U+credit,'symbolic_credit':sym,'symbolic_floor':F-L-U+sym,'schedule':sorted(schedule.items()),'discovery_ops':0,'target_label_queries':0,'source_ops':ops,'symbolic_pair_visits':pairvisits,'symbolic_raw_AP_sites':raw,'symbolic_exclusion_checks':checks,'symbolic_positive_pairs':positive,'rows':rows}

def audit_one(r,P):
    E=r['E'];a,b=r['clip'];head=r['head'];cL=r['cL'];cU=r['cU'];sch=dict(r['schedule']);R=F=L=U=credit=actual=overlap=0
    rows={0:Counter(),1:Counter()}
    def owner(n):
        for p in P:
            if p*p>n:return 0
            if n%p==0:return p
        return 0  # generated bank covers the entire square cutoff
    for x in range(a,b+1):
        if any(x%p==0 or (E-x)%p==0 for p in head):continue
        R+=1;l,u=owner(x),owner(E-x);actual+=not l and not u
        if 0<l<=cL or 0<u<=cU:continue
        F+=1;L+=bool(l);U+=bool(u);overlap+=bool(l and u)
        if l and u and u<=sch[l]:credit+=1
    assert (R,F,L,U,credit)==(r['R'],r['F'],r['L_tail'],r['U_tail'],r['schedule_credit']), (E,(R,F,L,U,credit),(r['R'],r['F'],r['L_tail'],r['U_tail'],r['schedule_credit']))
    assert r['symbolic_credit']<=credit<=overlap and r['floor']<=actual
    return {'E':E,'actual_PA_PA':actual,'actual_tail_overlap':overlap,'scheduled_overlap':credit,'symbolic_gap':overlap-r['symbolic_credit'],'verified':True,'post_open_labels':2*R}
