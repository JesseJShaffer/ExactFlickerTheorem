"""Promoted prefix counts and exact disjoint same-arm cofactor filtering.
Advance never opens a global destination mask or iterates individual products.
Local quotient masks are count-only CRT progressions; singleton intersections
are recorded, not called macro compression. Physical openings follow forecast.
"""
from core import *

def rank(ps,V):
    d=0;v=1
    for p in ps:
        if v*p>V:break
        v*=p;d+=1
    return d

def head_supply(E,a,b,head):
    terms=[(1,0,1)]
    for p in head:
        new=[]
        for d,r,s in terms:
            for v in sorted({0,E%p}):new.append((d*p,r+d*((v-r)*inv(d,p)%p),-s))
        terms+=new
    return sum(s*((b-r)//d-(a-1-r)//d) for d,r,s in terms),len(terms)

def arm_mask(E,a,b,head,q,arm):
    lo=max(a,q*q) if arm==0 else a;hi=b if arm==0 else min(b,E-q*q);r=0 if arm==0 else E%q
    j=ceildiv(lo-r,q);k=(hi-r)//q;n=max(0,k-j+1);st=r+q*j
    if not n:return 0,st,n,0
    z=(1<<n)-1;ops=0
    for p in head:
        z &= ~affine(n,st,q,p,0);z &= ~affine(n,st,q,p,E%p);ops+=2
        if not z:break
    return z,st,n,ops

def advance(E,a,b,h,cuts,bank):
    head=tuple(p for p in bank if p<=h);ps=tuple(p for p in bank if p>h and p*p<=E-a)
    assert all(p*p<=min(a,E-b) for p in head) and all(E%q!=0 for q in ps)
    # All smaller primes of the same arm have square onset automatically.
    # A prior p cannot strike q*u unless p<=u (p!=q).
    # Since u>=q, a prime u cannot have a smaller owner. If u is composite,
    # its first prime is <=sqrt(u); the incorporated head is already clear.
    R,hcost=head_supply(E,a,b,head);maxcut=max(cuts)
    C={c:[0,0] for c in cuts};block={c:{} for c in cuts};removed={};op=oldop=0;other=0;headops=0;single=0;rank_savings=0;rank_base=0
    for i,q in enumerate(ps):
        for arm in (0,1):
            z,st,n,ho=arm_mask(E,a,b,head,q,arm);headops+=ho
            if not z:continue
            armU=b if arm==0 else E-a
            old=z;now=z
            # Baseline counts previous checks with identical short circuit.
            for p in ps[:i]:
                oldop+=1;old &= ~affine(n,st,q,p,0 if arm==0 else E%p)
                if not old:break
            lim=min(q-1,root(armU//q))
            prior=ps[:bisect_right(ps,lim)]
            for p in prior:
                op+=1;now &= ~affine(n,st,q,p,0 if arm==0 else E%p)
                if not now:break
            assert old==now
            if not now:continue
            single+=int(n==1)
            rank_base+=rank(ps,armU);rank_savings+=rank(ps,armU)-rank(tuple(p for p in ps if p!=q),armU//q)
            # For the prefix transition at q, retain earlier opposite-arm
            # strikes only as exclusions. q does not divide E on these banks.
            targets=sorted(set([c for c in cuts if c<q]+([q-1] if q<=maxcut else [])))
            j=0;mask=now
            for c in targets:
                while j<len(ps) and ps[j]<=c and mask:
                    p=ps[j];j+=1
                    l=a if arm==0 else max(a,p*p);u=min(b,E-p*p) if arm==0 else b
                    cl=clip(n,st,q,l,u);other+=1
                    if cl:mask &= ~(cl&affine(n,st,q,p,E%p if arm==0 else 0))
                v=mask.bit_count()
                if c in C and c<q:
                    C[c][arm]+=v;block[c][q]=block[c].get(q,0)+v
                if c==q-1 and q<=maxcut:removed[q]=removed.get(q,0)+v
    supplies={c:R-sum(v for q,v in removed.items() if q<=c) for c in cuts}
    rows=[]
    for c in cuts:
        base=supplies[c]-sum(C[c]);credits=[]
        for d in cuts:
            if d<=c:continue
            D=sum(v for q,v in block[c].items() if q<=d)
            credit=D-supplies[c]+supplies[d];assert credit>=0
            # Independent intervals can be less precise; lower and upper
            # endpoints are generated outward from the exact count receiver.
            loose=max(0,D-1-(supplies[c]+1)+max(0,supplies[d]-1))
            assert loose<=credit
            credits.append({'d':d,'D':D,'credit':credit,'interval_credit':loose,'floor':base+credit})
        rows.append({'cut':c,'supply':supplies[c],'owner_L':C[c][0],'owner_U':C[c][1],'base_floor':base,'prefix_credits':credits,'best_floor':max([0,base]+[v['floor'] for v in credits])})
    return {'E':E,'a':a,'b':b,'head':h,'R':R,'rank_caps':[rank(ps,b),rank(ps,E-a)],'rows':rows,'cost':{'same_arm_unpruned_checks':oldop,'same_arm_pruned_checks':op,'other_arm_clipped_checks':other,'head_phase_checks':headops,'head_crt_terms':hcost,'singleton_local_progressions':single,'rank_degree_total':rank_base,'rank_degree_saved':rank_savings},'advance_no_destination_products':True}

def open_labels(E,a,b,bank):
    # Post-opening reference; source raster to physical first-owner labels.
    L=[0]*(b-a+1);U=L.copy()
    for p in bank:
        if p*p>E-a:break
        for x in range(ceildiv(max(a,p*p),p)*p,b+1,p):
            if not L[x-a]:L[x-a]=p
        for x in range(a+(E-a)%p,min(b,E-p*p)+1,p):
            if not U[x-a]:U[x-a]=p
    return L,U

def main():
    out=[];checks=0
    for E,a,b,h,cuts in PLAN['bilat']:
        bank=prime_bank(root(E-a));row=advance(E,a,b,h,cuts,bank)
        save('bilateral_forecast_'+str(E),row)
        L,U=open_labels(E,a,b,bank);pairs=list(zip(L,U));assert row['R']==sum(not(0<p<=h or 0<q<=h) for p,q in pairs)
        W=sum(not(p or q) for p,q in pairs)
        for v in row['rows']:
            c=v['cut'];S=[(p,q) for p,q in pairs if not(0<p<=c or 0<q<=c)]
            assert len(S)==v['supply'] and sum(p>c for p,q in S)==v['owner_L'] and sum(q>c for p,q in S)==v['owner_U']
            assert v['base_floor']+sum(p>c and q>c for p,q in S)==W
            for k in v['prefix_credits']:
                d=k['d'];assert k['credit']==sum(c<p<=d and c<q<=d for p,q in S);assert k['floor']<=W;checks+=1
            # telescoping block credits cannot exceed their combined rectangle.
            cc={k['d']:k['credit'] for k in v['prefix_credits']}
            for d,g in cc.items():
                for e,j in cc.items():
                    if e>d:
                        mid=next(x for x in row['rows'] if x['cut']==d);k=next(x['credit'] for x in mid['prefix_credits'] if x['d']==e);assert g+k<=j
        row['PA_PA']=W;row['best_floor']=max(v['best_floor'] for v in row['rows']);row['post_open_verified']=True;out.append(row)
        print('BILAT',E,W,[(v['cut'],v['base_floor'],v['best_floor']) for v in row['rows']],row['cost'],flush=True)
    save('bilateral',{'rows':out,'credit_checks':checks})
if __name__=='__main__':main()
