from native import *
PLAN=json.loads((ROOT/'PLAN.json').read_text())
def floor_sum(n,m,a,b):
    assert m>0 and n>=0
    s=steps=0
    while True:
        qa,a=divmod(a,m);qb,b=divmod(b,m);s+=qa*n*(n-1)//2+qb*n;steps+=1
        y=a*n+b
        if y<m:return s,steps
        n,b=divmod(y,m);m,a=a,m

def residues(W):return tuple(r for r in range(W) if all(r%p for p in prime_bank(W) if W%p==0))
def interval_count(l,h,W,rs):return sum((h-r)//W-(l-1-r)//W for r in rs)
def macro(a,U,l,h,W,rs):
    m=(l+h)//2; dl=m*m;du=l*h; total=ops=steps=single=0
    for r in rs:
        q=l+(r-l)%W
        if q>h:continue
        n=1+(h-q)//W;single+=int(n==1)
        for s in rs:
            up,j=floor_sum(n,du*W,-U*W,U*(l+h-q)-s*du)
            low,k=floor_sum(n,dl*W,-a*W,a*(2*m-q)-s*dl-1)
            assert up>=low;total+=up-low;ops+=2;steps+=j+k
    return min(total,interval_count(l,h,W,rs)),ops,steps,single,total

def strip_cap(N,a,U,qlo,head):
    L=U-a+1;assert qlo>L
    R=head_mask(840,a,U,head);rows=[]
    for W in PLAN['strip_wheels']:
        rs=residues(W);assert all(p in head for p in prime_bank(W) if W%p==0)
        for mult in (2,8,32):
            l=qlo;tot=ops=steps=sr=0;blocks=[]
            while l<=N:
                span=max(mult*W,mult*root(max(1,l*l*l//U)));h=min(N,l+span-1)
                if N-h<2*W:h=N
                if h-l+1<2*W:v=interval_count(l,h,W,rs);o=len(rs);st=0;s=0;raw=v;mode='whole_interval'
                else:v,o,st,s,raw=macro(a,U,l,h,W,rs);mode='affine_floor_sum'
                tot+=v;ops+=o;steps+=st;sr+=s;blocks.append([l,h,v,o,st,raw,mode]);l=h+1
            assert sr==0
            rows.append({'wheel':W,'mult':mult,'uncapped':tot,'cap':min(tot,R.count()),'floor':max(0,R.count()-tot),'macro_ops':ops,'qr_steps':steps,'blocks':len(blocks),'singleton_cells_counted':0,'support_blocks':blocks})
    return R,rows

def main():
    tests=0
    for n in range(1,17):
        for m in range(1,13):
            for a in (-31,-4,0,5,22):
                for b in (-23,-1,0,3,17):
                    assert floor_sum(n,m,a,b)[0]==sum((a*i+b)//m for i in range(n));tests+=1
    out=[]
    for N in PLAN['strip_N']:
        a,U,L=geom(N);head=prime_bank(L);q0=L+1;R,plans=strip_cap(N,a,U,q0,head)
        save('strip_forecast_'+str(N),{'N':N,'R':R.count(),'plans':plans})
        bank=prime_bank(N);truth,ss=exact_on_mask(R,bank);miss=[r for r in truth.values() if r[4]!='P_A'];act=sum(q%24==1 for q in bank if q>=q0)
        for p in plans:
            assert len(miss)<=p['cap'];bs=p['support_blocks'];ends=[b[1] for b in bs];cnt=Counter()
            for r in miss:
                q=r[2][0][0];j=bisect_left(ends,q);assert bs[j][0]<=q<=bs[j][1];cnt[j]+=1
            assert all(cnt[j]<=b[2] for j,b in enumerate(bs))
        eligible=[p for p in plans if p['macro_ops']<act];best=min(eligible,key=lambda p:(p['cap'],p['macro_ops'])) if eligible else min(plans,key=lambda p:(p['macro_ops'],p['cap']))
        tile=None
        if N==104300:
            x=10878594697;q=3889;assert R.contains(x) and q in ss[x];assert all(any(b[0]<=q<=b[1] and b[2]>0 for b in p['support_blocks']) for p in plans);tile=True
        out.append({'N':N,'a':a,'U':U,'R':R.count(),'PA':R.count()-len(miss),'M1':sum(map(len,ss.values())),'active_1mod24':act,'best_budget_qualified':{k:v for k,v in best.items() if k!='support_blocks'},'budget_qualified_count':len(eligible),'best_unrestricted':min(p['cap'] for p in plans),'tile_ok':tile,'post_open_LPF_injection':len(miss)})
        print('STRIP',N,R.count(),act,best['cap'],best['macro_ops'],best['qr_steps'],len(eligible),flush=True)
    save('strip',{'floor_sum_checks':tests,'rows':out,'scope':'head-only affine strip aggregate; no actual source labels before forecast; compact subwheel relaxation; budget measured both calls and descent steps'})
if __name__=='__main__':main()
