"""Advance groups use source-rank intervals, not destination labels or hit enumeration.
Intensional (q,u,t) constraints kept; image masks are necessary phase supports.
"""
from bisect import bisect_right,bisect_left
from collections import Counter,defaultdict
from fapa import *
from deep import load_clock

def sqrtceil(n):
    z=isqrt(n);return z+int(z*z<n)

def slope(q,a,U):
    m=(a+U)//2;q2=q*q
    best=None
    for b in range(1,9):
        c=max(1,(m*b+q2//2)//q2);e=abs(c*q2-m*b)
        if best is None or e*best[1]<best[2]*b:best=(c,b,e)
    return best[:2]

def arcs(a,U,l,h,b,c):
    # Exact range of t=b*u+c*q, from endpoint convexity and AMGM.
    if c*h*h<=b*a:t0=ceildiv(b*a+c*h*h,h)
    elif c*l*l>=b*a:t0=ceildiv(b*a+c*l*l,l)
    else:t0=sqrtceil(4*b*c*a)
    t1=max((b*U+c*l*l)//l,(b*U+c*h*h)//h)
    for t in range(t0,t1+1):
        dh=t*t-4*b*c*a
        if dh<0:continue
        z=isqrt(dh);lo=max(l,ceildiv(t-z,2*c));hi=min(h,(t+z)//(2*c),t//(b+c))
        if lo>hi:continue
        dl=t*t-4*b*c*U
        # Split monotone branches, with exact exclusion of x>U.
        if dl<=0:
            mid=t//(2*c)
            if lo<=min(hi,mid):yield t,lo,min(hi,mid)
            if max(lo,mid+1)<=hi:yield t,max(lo,mid+1),hi
        else:
            z=sqrtceil(dl)
            h1=min(hi,(t-z)//(2*c));l2=max(lo,ceildiv(t+z,2*c))
            if lo<=h1:yield t,lo,h1
            if l2<=hi:yield t,l2,hi

def bucket(bank,mod,cap):
    r=defaultdict(list)
    for p in bank:
        if p>cap:break
        r[p%mod].append(p)
    return r

def phase_support(live,A,W):
    assert A%W==0
    B=defaultdict(list)
    for t,r in live.pos:
        n=A*t+r
        w=witness(A,n,W);qf,rf=w[2:];T,R=shear(n,A//W,W)
        assert (T,R)==(t,r) and n==W*qf+rf
        B[rf].append((t,r))
    return {r:Mask(A,v) for r,v in B.items()}

def cut_by_support(live,groups):
    # Exact finite support cut certificate J; capacities can overcount actual hits.
    # Coalesce equal necessary supports; greedy J is a witness, not an optimized flow.
    union=Mask(live.A,());outside=0;J=0
    for s,k in sorted(groups.items(),key=lambda sk:(-sk[1],tuple(sorted(sk[0])))):
        m=Mask(live.A,s);m=m.had(live)
        gain=m.diff(union).eval11()
        if gain<=k:union=union.union(m);J+=1
        else:outside+=min(k,m.eval11())
    cap=union.eval11()+outside
    return min(live.eval11(),cap),{'J_groups':J,'J_union':union.eval11(),'outside_cap':outside,'group_types':len(groups)}

def arc_advance(N,bank,W=210):
    A=4*W;a,U,L=geom(N);q0=nextprime_after(min(N,L),bank);live=head(a,U,q0,bank,A)
    # Prime factors in isolated zone have prime cofactors < q0^2; square onset q<=u.
    lo=max(q0,U//(q0*q0)+1);hi=N
    if lo>hi:return {'N':N,'live':live.eval11(),'zone3_empty':True}
    require_prefix(bank,U//lo)
    phase=phase_support(live,A,W);pru=bucket(bank,W,U//lo);cache={};coarse=Counter();fine=Counter();cnt=Counter();cells=[]
    # This branch does not inspect any exact destination hit. q/u source labels are prefix counts only.
    l=lo
    while l<=hi:
        h=min(hi,l+max(16,2*isqrt(l))-1);c,b=slope((l+h)//2,a,U)
        mod=b*W
        if mod not in cache:cache[mod]=bucket(bank,mod,N)
        qb=cache[mod];cnt['source_blocks']+=1
        for t,ql,qh in arcs(a,U,l,h,b,c):
            cnt['quadratic_arcs']+=1
            n0=interval_count(bank,ql,qh)
            if n0==0:continue
            cnt['nonempty_source_arcs']+=1
            # Enumeration of possible integer phases only, never the actual prime q in an interval.
            for rr in range(ql,min(qh+1,ql+mod)):
                r=rr%mod
                if (t-c*r)%b:continue
                ur=((t-c*r)//b)%W;xr=(r*ur)%W
                if xr not in phase or r not in qb or ur not in pru:continue
                kq=interval_count(qb[r],ql,qh)
                if not kq:continue
                ul=max(q0,ceildiv(t-c*qh,b));uh=min(q0*q0-1,(t-c*ql)//b)
                ku=interval_count(pru[ur],ul,uh)
                k=min(kq,ku)
                if not k:continue
                assert zone(ql,q0,U)==3 and zone(qh,q0,U)==3
                cnt['positive_groups']+=1;cnt['singleton_qinterval_capacity']+=k*int(ql==qh)
                cnt['source_cap']+=kq;cnt['species_cap']+=k
                # Necessary support on native WaveSet; q/u constraint remains in the group descriptor.
                S=phase[xr];coarse[S.pos]+=k
                # Stronger clipped support: interval of the entire monotone integer quadratic branch,
                # not evaluation at any selected source prime. This may be singleton geometry.
                x1=ql*(t-c*ql);x2=qh*(t-c*qh)
                al=max(a,ceildiv(min(x1,x2),b));au=min(U,max(x1,x2)//b)
                V=Mask(A,(tr for tr in S.pos if al<=A*tr[0]+tr[1]<=au)).had(live)
                if V.pos:
                    fine[V.pos]+=k
                    cells.append({'q_interval':[ql,qh],'u_interval':[ul,uh],
                        'slope':[c,b],'t':t,'q_residue_mod_bW':r,'q_modulus':mod,
                        'u_residue_mod_W':ur,'x_residue_mod_W':xr,
                        'source_capacity':kq,'cofactor_capacity':ku,'capacity':k,
                        'lpfgpf_order':'q<=u','admissible_species':'P_2',
                        'zone':3,'positions':sorted(V.pos),
                        'chiral_signs':sorted({1 if (A*v[0]+v[1])%4==1 else -1 for v in V.pos})})
        l=h+1
    C0,cert0=cut_by_support(live,coarse);C1,cert1=cut_by_support(live,fine)
    assert C1<=C0
    # Zones 1 and 2 unresolved: retain their full live support, each proper source at most one hit.
    lowcap=interval_count(bank,q0,lo-1)
    allgroups=Counter(fine);allgroups[live.pos]+=lowcap
    allcap,cert=cut_by_support(live,allgroups)
    return {'N':N,'a':a,'U':U,'L':L,'q0':q0,'A':A,'W':W,'zone3_cells':cells,'zone3_source_lo':lo,'zone3_source_hi':hi,'live':live.eval11(),'counts':dict(cnt),'coarse_phase_cap':C0,'clipped_cap':C1,'coarse_cut':cert0,'clipped_cut':cert1,'all_zone_cap':allcap,'all_zone_floor':live.eval11()-allcap,'all_zone_cut':cert,'low_source_cap':lowcap,'target_label_queries':0,'explicit_destination_hit_enumeration':0,'classification':'ADVANCE_SOURCE_INTERVAL_RELAXATION; cofactor source primes and known head live support used; singleton geometry may recover exact source-hit counts, not a source-independent symbolic bound'}

def main():
    # Predeclared finite scope. Prime cofactor horizon follows geometry, not a fixed bank.
    Ns=(10000,100000,1000000)
    # first actual q0 can exceed 4sqrtN+1; choose dynamic next prime first
    small=prime_bank(max(Ns));horizon=max(geom(N)[1]//max(nextprime_after(min(geom(N)[2],N),small),geom(N)[1]//ipow(nextprime_after(min(geom(N)[2],N),small),2)+1) for N in Ns)
    bank=load_clock(horizon)
    out=[]
    for N in Ns:
        rec=arc_advance(N,bank);row,_,rr,hits=exact_shell(N,bank,840)
        # Independently validate every actual high source against the sealed pre-read cells.
        verified=0
        for x,ps in hits.items():
            for q in ps:
                if zone(q,row['q0'],row['U'])!=3:continue
                u=x//q;found=0
                for cell in rec['zone3_cells']:
                    ql,qh=cell['q_interval'];ul,uh=cell['u_interval'];c,b=cell['slope']
                    if ql<=q<=qh and ul<=u<=uh and c*q+b*u==cell['t'] and q%cell['q_modulus']==cell['q_residue_mod_bW']:
                        assert list(key(840,x)) in [list(pos) for pos in cell['positions']]
                        found+=1
                assert found==1
                verified+=1
        rec['post_opening_cell_coverage']=verified
        high=row['zone_debits'][2];low=row['masked_union']-high
        assert high<=rec['clipped_cap']<=rec['coarse_phase_cap'] and row['masked_union']<=rec['all_zone_cap']
        rec.update(exact_high_debit=high,exact_low_debit=low,exact_P=row['P'],partially_opened_floor=max(0,row['live']-low-rec['clipped_cap']),partially_opened_coarse_floor=max(0,row['live']-low-rec['coarse_phase_cap']))
        out.append(rec);save('advance_arcs',out);print(rec,flush=True)
if __name__=='__main__':main()
