"""Full-head source/cofactor rectangle relaxation, no singleton strip evaluation.
Both axes carry all head phases, with packed bitsets (not free operations).
The secant/tangent strip envelope is split twice. Its marginal counts need not
retain the correlation between source and cofactor, hence this is an upper cap.
"""
from core import *
from collections import Counter

def apfast(n,off,p):
    if off>=n:return 0,1,0
    k=(n-1-off)//p+1;pat=1;span=p;v=0;shift=0;ops=0;words=0
    while k:
        if k&1:
            v|=pat<<shift;shift+=span;ops+=2;words+=(v.bit_length()+63)//64
        k>>=1
        if k:
            pat|=pat<<span;span*=2;ops+=2;words+=(pat.bit_length()+63)//64
    return v<<off,ops+1,words

def phases(lo,hi,head,step,res):
    st=lo+(res-lo)%step;n=max(0,(hi-st)//step+1);z=(1<<n)-1;ops=0;words=0
    for p in head:
        if step%p==0:
            if st%p==0:z=0
            ops+=1;continue
        off=(-st*inv(step,p))%p;b,j,w=apfast(n,off,p);z&=~b;ops+=j+3;words+=w+(n+63)//64
        if not z:break
    return (st,n,z),ops,words

def cnt(rec,lo,hi,step):
    st,n,z=rec;l=max(0,ceildiv(lo-st,step));h=min(n-1,(hi-st)//step)
    if l>h:return 0
    return ((z>>l)&((1<<(h-l+1))-1)).bit_count()

def floors(n,m,a,b):
    assert n>=0 and m>0;s=0;j=0
    while True:
        qa,a=divmod(a,m);qb,b=divmod(b,m);s+=qa*n*(n-1)//2+qb*n;j+=1
        y=a*n+b
        if y<m:return s,j
        n,b=divmod(y,m);m,a=a,m

def envelope(a,U,l,h,step,r,s):
    # q=first+step*i, u=s+step*j; U/q bounded above by secant,
    # a/q bounded below by tangent at midpoint m. Both rational.
    first=l+(r-l)%step;n=max(0,(h-first)//step+1)
    if not n:return 0,0
    assert n>=2
    m=(l+h)//2;du=l*h;dl=m*m
    upper,o=floors(n,du*step,-U*step,U*(l+h-first)-s*du)
    lower,t=floors(n,dl*step,-a*step,a*(2*m-first)-s*dl-1)
    assert upper>=lower
    return upper-lower,o+t

def cap(A,U,N,q0,head,mode):
    # Pure aggregate head phases on the source and cofactor coordinates.
    # q0 is the first admissible integer, not a destination-label query.
    assert q0>U-A+1 and N*N<A and U<(N+1)*(N+1)
    step=6;rs=(1,5);qrecs={};urecs={};ops=0;words=0
    ulo=ceildiv(A,N);uhi=U//q0
    for r in rs:
        qrecs[r],o,w=phases(q0,N,head,step,r);ops+=o;words+=w
        urecs[r],o,w=phases(ulo,uhi,head,step,r);ops+=o;words+=w
    phase_ops=ops;raw=0;blocks=[];l=q0;fssteps=0;single=0
    while l<=N:
        # Bound curvature through two levels, never query individual cells.
        outer=max(288,24*root(max(1,l*l*l//U)))
        h=min(N,l+outer-1)
        if N-h<144:h=N
        inner=[];j=l
        while j<=h:
            k=min(h,j+max(72,outer//4)-1)
            if h-k<48:k=h
            assert k-j+1>=48
            vl=ceildiv(A,k);vh=U//j
            total=0
            for r in rs:
                qc=cnt(qrecs[r],j,k,step);ops+=5
                paircap=0
                for s in rs:
                    uc=cnt(urecs[s],vl,vh,step);ops+=5
                    ec,eo=envelope(A,U,j,k,step,r,s);fssteps+=eo
                    # Since L<q and L<u, both coordinates are injective.
                    paircap+=min(ec,uc,qc)
                total+=min(paircap,qc)
            raw+=total;inner.append([j,k,total]);j=k+1
        blocks.append([l,h,sum(z[2] for z in inner),inner]);l=h+1
    return {'raw_cap':raw,'phase_mask_ops':phase_ops,'marginal_ops':ops-phase_ops,'floor_descent_steps':fssteps,'total_internal_ops':ops+fssteps,'bitword_work_lower_proxy':words,'outer_blocks':len(blocks),'inner_blocks':sum(len(b[3]) for b in blocks),'singleton_cells_counted':single,'blocks':blocks,'mode':mode}

def geom(N):
    h=2*root(N);a=N*(N+1)-h;U=N*(N+1)+h
    return a,U,U-a+1

def main():
    out=[]
    for N in PLAN['strip_N']+[100000]:
        zone=(len(out)==len(PLAN['strip_N']));A,U,L=geom(N) if not zone else (N*(N+1)-15000,N*(N+1)-15000+29984,29985)
        head=prime_bank(L);R,rc=rough_count(A,U,head);q0=L+1
        d=cap(A,U,N,q0,head,'zone3' if zone else 'centered_pronic');d['R']=R;d['N']=N;d['window']=[A,U];d['head_cut']=L;d['cap']=min(R,d['raw_cap']);d['floor']=R-d['cap'];d['carrier_head_ops']=rc
        # Sealed before opening. Source bank and exact target labels only now.
        save('strip_forecast_'+str(N)+('_zone3' if zone else ''),d)
        bank=prime_bank(N);miss=Counter();M1=0;Rref=0
        for x in range(A,U+1):
            if any(x%p==0 for p in head):continue
            Rref+=1;f=factor(x,bank);assert f and all(p>L for p,e in f)
            r,s,c=species(f);assert r*s*s*c*c*c==x
            if len(f)!=1 or f[0][1]!=1:
                q=f[0][0];miss[q]+=1;M1+=sum(p*p<=x for p,e in f)
        assert R==Rref and sum(miss.values())<=d['cap']
        for _,_,_,bs in d['blocks']:
            for l,h,v in bs:assert sum(k for q,k in miss.items() if l<=q<=h)<=v
        act=sum(p%24==1 for p in bank if p>=q0);d['active_1mod24']=act;d['PA']=R-sum(miss.values());d['M1']=M1;d['post_open_verified']=True
        if N==104300:
            x=10878594697;q=3889;assert A<=x<=U and x%q==0 and q in miss
            assert any(l<=q<=h and v>0 for _,_,_,bs in d['blocks'] for l,h,v in bs);d['tile_regression']=True
        print('STRIP',N,d['mode'],R,d['PA'],d['cap'],d['raw_cap'],d['total_internal_ops'],act,flush=True)
        out.append({k:v for k,v in d.items() if k!='blocks'})
    save('strip',{'rows':out,'scope':'full-head phase restrictions on both coordinates; conservative rectangular correlation relaxation; exact secant/tangent lattice upper bounds; two levels; no singleton physical factor-pair evaluation in advance; packed bit work separately priced'})
if __name__=='__main__':main()
