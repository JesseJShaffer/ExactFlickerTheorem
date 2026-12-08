"""Advance caps from relaxed source/cofactor lattice strips (no tail labels).
The bitsets represent necessary source-coordinate sets, not destination hits.
"""
from native import *
def arcs(a,U,l,h,b,c):
    if c*h*h<=b*a:t0=ceildiv(b*a+c*h*h,h)
    elif c*l*l>=b*a:t0=ceildiv(b*a+c*l*l,l)
    else:
        v=4*b*c*a;z=root(v);t0=z+int(z*z<v)
    t1=max((b*U+c*l*l)//l,(b*U+c*h*h)//h)
    for t in range(t0,t1+1):
        dh=t*t-4*b*c*a
        if dh<0:continue
        z=root(dh);lo=max(l,ceildiv(t-z,2*c));hi=min(h,(t+z)//(2*c),t//(b+c))
        if lo>hi:continue
        dl=t*t-4*b*c*U
        if dl<=0:
            mid=t//(2*c)
            if lo<=min(hi,mid):yield t,lo,min(hi,mid)
            if max(lo,mid+1)<=hi:yield t,max(lo,mid+1),hi
        else:
            z=root(dl);z+=int(z*z<dl)
            if lo<=min(hi,(t-z)//(2*c)):yield t,lo,min(hi,(t-z)//(2*c))
            if max(lo,ceildiv(t+z,2*c))<=hi:yield t,max(lo,ceildiv(t+z,2*c)),hi
def slope(a,U,l,h):
    m=(a+U)//2;q=(l+h)//2;best=None
    for b in (1,2,3,4,6,8,12):
        c=max(1,(b*m+q*q//2)//(q*q));e=abs(c*q*q-b*m)
        cost=e+b*q*q//max(2,h-l+1)
        if best is None or cost<best[0]:best=(cost,b,c)
    return best[1:]
def affine_clear(n,x0,step,head):
    mask=(1<<n)-1
    for p in head:
        if not mask:break
        r=x0%p;s=step%p
        if s==0:
            if r==0:return 0
        else:mask &= ~ap_bits(n,(-r*pow(s,-1,p))%p,p)
    return mask
def cut_groups(R,groups):
    merged=Counter()
    for support,c in groups:
        if c and support:merged[support]+=c
    joined=0;outside=0;nc=0
    for s,k in sorted(merged.items(),key=lambda item:(-item[1],item[0])):
        new=(s&~joined).bit_count()
        if new<=k:joined|=s;nc+=1
        else:outside+=min(k,s.bit_count())
    return min(R.count(),joined.bit_count()+outside),{'support_types':len(merged),'cut_groups':nc,'cut_union':joined.bit_count(),'outside':outside}
def relaxed_arc_cap(N,R,q0,bank,cutoff):
    a,U=R.lo,R.hi;assert q0>U-a
    h0=tuple(p for p in bank if p<=cutoff and p<q0)
    groups=[[],[]];strict=[[],[]];stats=Counter();totals=[0,0];rail=R.phase(24,1)
    walls=(root(U//q0),U//(q0*q0),root(U,3))
    l=q0
    while l<=N:
        h=min(N,l+max(4,4*root(max(1,l*l*l//U)))-1)
        for wall in walls:
            if l<=wall<h:h=wall
        nprime=pcount(bank,l,h)
        if nprime==0:l=h+1;continue
        b,c=slope(a,U,l,h);stats['blocks']+=1
        bc=[0,0];bu=[0,0];arc_num=0
        for t,ql,qh in arcs(a,U,l,h,b,c):
            stats['arcs']+=1;arc_num+=1
            x1=decode(R.A,qrmul(R.A,grid(R.A,ql),grid(R.A,t-c*ql)));x2=decode(R.A,qrmul(R.A,grid(R.A,qh),grid(R.A,t-c*qh)))
            al=max(a,ceildiv(min(x1,x2),b));au=min(U,max(x1,x2)//b)
            if al>au:continue
            support=R.clip(al,au)
            if not support.bits:continue
            for j in range(b):
                if (t-c*j)%b:continue
                qf=ql+(j-ql)%b
                if qf>qh:continue
                n=1+(qh-qf)//b;uf=(t-c*qf)//b
                live=affine_clear(n,qf,b,h0)&affine_clear(n,uf,-c,h0)
                if not live:continue
                for z in range(min(24,n)):
                    xres=witness(R.A,decode(R.A,qrmul(R.A,grid(R.A,qf+b*z),grid(R.A,uf-c*z))),24)[3]
                    V=support.phase(24,xres)
                    if not V.bits:continue
                    k=(live&ap_bits(n,z,24)).bit_count()
                    if not k:continue
                    bc[0]+=k;bu[0]|=V.bits
                    if xres==1:bc[1]+=k;bu[1]|=V.bits
                    stats['positive_phase_cells']+=1
                    stats['singleton_geometry_capacity']+=k*int(n==1)
        for i in range(2):
            k=min(nprime,bc[i],bu[i].bit_count());totals[i]+=k
            if k:groups[i].append((bu[i],k))
            if arc_num+1<nprime:
                if k:strict[i].append((bu[i],k))
            else:
                whole=R if i==0 else rail
                strict[i].append((whole.bits,min(whole.count(),nprime)))
        stats['compressed_blocks']+=int(arc_num+1<nprime)
        stats['compressed_sources']+=nprime*int(arc_num+1<nprime)
        stats['sources']+=nprime;stats['relaxed_pair_cap_before_block_min']+=bc[0]
        l=h+1
    cap,cert=cut_groups(R,groups[0]);cap1,cert1=cut_groups(rail,groups[1])
    strict_cap,_=cut_groups(R,strict[0]);strict_rail,_=cut_groups(rail,strict[1])
    return {'strict_macro_cap':strict_cap,'strict_macro_floor':R.count()-strict_cap,'strict_macro_rail_floor':rail.count()-strict_rail,'cap':cap,'floor':R.count()-cap,'rail_cap':cap1,'rail_floor':rail.count()-cap1,'stats':dict(stats),'cut':cert,'rail_cut':cert1,'raw_block_caps':totals,'cofactor_head_max':cutoff,'target_label_queries':0,'actual_tail_product_queries':0,'evidence_class':'ADVANCE_RELAXED_LATTICE_CAP; no individual actual tail source queries within arcs; singleton geometry and uncompressed bands reported'}
def pronic(bank):
    out=[]
    for N in (10000,100000,262144,1000000,104300):
        a,U,L=geom(N);q0=nextp(L,bank);R=head_mask(840,a,U,tuple(p for p in bank if p<q0));rail=R.phase(24,1)
        assert q0**4>U
        cap=relaxed_arc_cap(N,R,q0,bank,97)
        rows,ss=exact_on_mask(R,bank);Q=sum(row[3][8]==3 and len(row[2])==2 for row in rows.values());T=sum(row[3][8]==3 and len(row[2])==3 for row in rows.values());M1=sum(map(len,ss.values()));P=sum(row[4]=='P_A' for row in rows.values());assert P==R.count()-M1+Q+2*T
        actual=R.count()-P;rail_actual=sum(rows[x][4]!='P_A' for x in rail.values());assert actual<=cap['cap'] and rail_actual<=cap['rail_cap']
        tile=None
        if N==104300:
            x=10878594697;p=3889;l=10878594680;h=10878594711
            assert R.contains(x) and proper(p,x) and p in ss[x]
            V=R.clip(l,h);z12=V.new(0)
            for q in bank:
                if q<q0:continue
                if q>U//(q0*q0):break
                z12=z12.union(V.hit(q))
            assert z12.contains(x);tile={'span':[l,h],'x':x,'source':p,'R':V.count(),'after_low_zones':V.diff(z12).count(),'truth_PA':sum(rows[y][4]=='P_A' for y in V.values())}
        out.append({'N':N,'a':a,'U':U,'L':L,'q0':q0,'R':R.count(),'R_mod24_1':rail.count(),'advance':cap,'post_open':{'M1':M1,'Q':Q,'T':T,'A_miss':actual,'PA':P,'rail_miss':rail_actual},'tile':tile})
        print('pronic',N,R.count(),cap['cap'],cap['rail_cap'],P,flush=True)
    return out
