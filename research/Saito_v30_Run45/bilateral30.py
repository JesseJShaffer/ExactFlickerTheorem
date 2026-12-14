from native import *
from itertools import combinations
PLAN=json.loads((ROOT/'PLAN.json').read_text())

def rank_cap(ps,U):
    v=1;d=0
    for p in ps:
        if v*p>U:break
        v*=p;d+=1
    return d

def affine_filter(n,start,step,p,r):
    # quotient-grid mask of t in [0,n), where start+step*t == r mod p.
    if step%p==0:return (1<<n)-1 if start%p==r%p else 0
    return ap_bits(n,((r-start)*pow(step%p,-1,p))%p,p)

def count_progression(E,a,U,d,r,head,extra=(),return_cost=False):
    if a>U:return (0,0) if return_cost else 0
    t0=ceildiv(a-r,d);t1=(U-r)//d;n=max(0,t1-t0+1)
    if not n:return (0,0) if return_cost else 0
    # x=r+d*t is intensional; we do not iterate x or q*u.
    s=r+d*t0;z=(1<<n)-1;ops=0
    for p in head:
        z &= ~affine_filter(n,s,d,p,0);z &= ~affine_filter(n,s,d,p,E%p);ops+=2
        if not z:break
    for p,arm,lo,hi in extra:
        if not z:break
        j=max(0,ceildiv(lo-s,d));k=min(n-1,(hi-s)//d)
        if j>k:continue
        clip=((1<<(k-j+1))-1)<<j
        z &= ~(clip&affine_filter(n,s,d,p,0 if arm==0 else E%p));ops+=1
    return (z.bit_count(),ops) if return_cost else z.bit_count()

def events(E,a,U,ps):
    return [(p,arm,max(a,p*p) if arm==0 else a,U if arm==0 else min(U,E-p*p)) for p in ps for arm in (0,1) if (p*p<=U if arm==0 else p*p<=E-a)]

def head_count(E,a,U,head):
    # Disjoint prefix-phase intersection recurrence: no full-window bitmap.
    assert a>=2 and U<E and all(p*p<=min(a,E-U) for p in head)
    terms=[(1,0,1)]
    for p in head:
        new=[]
        for d,r,sg in terms:
            for v in {0,E%p}:
                rr=r+d*(((v-r)*pow(d%p,-1,p))%p)
                new.append((d*p,rr,-sg))
        terms+=new
    return sum(s*((U-r)//d-(a-1-r)//d) for d,r,s in terms)

def moments(E,a,U,head,early,degree):
    ev=events(E,a,U,early);res=[head_count(E,a,U,head)]+[0]*degree;visited=[0]*(degree+1);single=[0]*(degree+1);ops=0
    def walk(i,d,r,l,h,k):
        nonlocal ops
        for j in range(i,len(ev)):
            p,arm,lo,hi=ev[j];l1=max(l,lo);h1=min(h,hi)
            if l1>h1:continue
            rr=0 if arm==0 else E%p
            if d%p==0:
                if r%p!=rr:continue
                dd,rv=d,r
            else:
                rv=r+d*(((rr-r)*pow(d%p,-1,p))%p);dd=d*p
            if ceildiv(l1-rv,dd)>(h1-rv)//dd:continue
            visited[k]+=1;single[k]+=int((h1-rv)//dd==ceildiv(l1-rv,dd))
            c,o=count_progression(E,l1,h1,dd,rv,head,return_cost=True);ops+=o
            if not c:continue
            res[k]+=c
            if k<degree:walk(j+1,dd,rv,l1,h1,k+1)
    if degree:walk(0,1,0,a,U,1)
    return res,visited,single,ops

def tail_all_cuts(E,a,U,head,ps,cuts):
    res={c:{'raw':0,'owner':0,'arms':[0,0],'supports':[],'phase_ops':0,'owner_phase_ops':0} for c in cuts}
    for q in ps:
        cs=[c for c in cuts if c<q]
        if not cs:continue
        for _,arm,lo,hi in events(E,a,U,(q,)):
            r=0 if arm==0 else E%q;t0=ceildiv(lo-r,q);t1=(hi-r)//q;n=max(0,t1-t0+1)
            if not n:continue
            st=r+q*t0;z=(1<<n)-1
            for p in head:
                z &= ~affine_filter(n,st,q,p,0);z &= ~affine_filter(n,st,q,p,E%p)
                if not z:break
            if not z:continue
            raw=z;own=z;op=0
            # All prior same-arm owners are removed in quotient coordinates.
            for p in ps:
                if p>=q or not own:break
                own &= ~affine_filter(n,st,q,p,0 if arm==0 else E%p);op+=1
            idx=0;ops=0
            for c in cs:
                while idx<len(ps) and ps[idx]<=c:
                    p=ps[idx];idx+=1
                    for _,aa,ll,hh in events(E,a,U,(p,)):
                        j=max(0,ceildiv(ll-st,q));k=min(n-1,(hh-st)//q)
                        if j>k:continue
                        mask=((1<<(k-j+1))-1)<<j
                        mask &= affine_filter(n,st,q,p,0 if aa==0 else E%p)
                        raw &= ~mask;own &= ~mask;ops+=1
                rc=raw.bit_count();oc=own.bit_count();row=res[c];row['raw']+=rc;row['owner']+=oc;row['arms'][arm]+=oc
                row['phase_ops']+=ops;row['owner_phase_ops']+=op
                if oc:row['supports'].append([q,arm,lo,hi,oc,grid(840,lo),grid(840,hi)])
    return res

def main():
    out=[]
    for E,l,h,z,cuts in PLAN['bilateral']:
        a=l+1;U=h-1;head=prime_bank(z);ps=tuple(p for p in prime_bank(root(E-a)) if p>z)
        rankL=rank_cap(ps,U);rankU=rank_cap(ps,E-a);degree=rankL+rankU;rows=[];tails=tail_all_cuts(E,a,U,head,ps,cuts)
        for c in cuts:
            early=tuple(p for p in ps if p<=c);tail=tuple(p for p in ps if p>c)
            # Exact rank ceiling: terminate inclusion-exclusion after all possible faces.
            M,vis,sg,ops=moments(E,a,U,head,early,degree);supply=sum((-1)**i*v for i,v in enumerate(M));low3=sum((-1)**i*M[i] for i in range(4));low5=sum((-1)**i*M[i] for i in range(min(5,degree)+1))
            tr=tails[c];T=tr['raw'];To=tr['owner'];ar2=tr['arms'];op=tr['phase_ops'];op2=tr['owner_phase_ops'];sup2=tr['supports']
            assert 0<=To<=T and low3<=supply and low5<=supply
            row={'cut':c,'M':M,'face_ops':vis,'singleton_progressions':sg,'head_phase_ops':ops,'early_surplus':supply,'early_g3':low3,'early_g5':low5,'raw_conditional_tail':T,'owner_conditional_tail':To,'owner_arm_counts':ar2,'tail_phase_ops':op,'owner_phase_ops':op2,'raw_floor':supply-T,'owner_floor':supply-To,'tail_supports':sup2,'no_destination_product_generation':True}
            rows.append(row);print('BILAT',E,c,supply,T,To,supply-To,sum(vis),flush=True)
        save('bilat_forecast_'+str(E),rows)
        # Separate exact physical opening, check every cut against same carrier.
        R=head_mask(840,a,U,head,E);compL=R.new(0);compU=R.new(0)
        for p in ps:compL=compL.union(R.hit(p));compU=compU.union(R.hit(p,E))
        winners=R.diff(compL.union(compU)).count()
        for r in rows:
            e=r['cut'];early=tuple(p for p in ps if p<=e);tail=tuple(p for p in ps if p>e);S=R
            for p in early:S=S.diff(R.hit(p).union(R.hit(p,E)))
            assert S.count()==r['early_surplus'];LL=S.new(0);UU=S.new(0);raw=0
            for p in tail:
                L=S.hit(p);V=S.hit(p,E);raw+=L.count()+V.count();LL=LL.union(L);UU=UU.union(V)
            assert raw==r['raw_conditional_tail'] and LL.count()+UU.count()==r['owner_conditional_tail']
            assert S.diff(LL.union(UU)).count()==winners and r['owner_floor']<=winners
            r['opened_overlap']=LL.had(UU).count();r['opened_OMC6']=[S.count(),S.diff(LL).count(),S.diff(UU).count(),S.diff(LL).had(UU).count(),LL.had(UU).count(),winners]
        out.append({'E':E,'range':[a,U],'R':R.count(),'rank_caps':[rankL,rankU],'PA_PA':winners,'rows':rows,'best_floor':max(0,max(r['owner_floor'] for r in rows))})
    save('bilateral',out)
if __name__=='__main__':main()
