"""Head-only intensional LPF/cofactor capacity. No tail prime bank or product census.
A strip is (t, q_first, u_first, b, c, n, bitmap): its j-th pair has
q=q_first+b*j, u=u_first-c*j, and physical product (q,u) by qrMul.
The retained bitmap is on the PAIR-coordinate domain, not on target addresses.
Only its cardinality is used in the advance cap. Actual images are opened later.
"""
from advance import *

def count_only(N,R,q0,head,cutoff):
    a,U=R.lo,R.hi;head=tuple(p for p in head if p<=cutoff);l=q0;total=0;stats=Counter();byzone=Counter();support=[]
    while l<=N:
        h=min(N,l+max(4,4*root(max(1,l*l*l//U)))-1)
        for wall in (root(U,3),root(U//q0),U//(q0*q0)):
            if l<=wall<h:h=wall
        b,c=slope(a,U,l,h);s=0
        # Secondary species horizons, not a replacement for proper square onset.
        low=l*l*l<=U
        for t,ql,qh in arcs(a,U,l,h,b,c):
            for j in range(b):
                if (t-c*j)%b:continue
                qf=ql+(j-ql)%b
                if qf>qh:continue
                n=1+(qh-qf)//b;uf=(t-c*qf)//b
                qcoord=grid(R.A,qf);ucoord=grid(R.A,uf)
                z=affine_clear(n,decode(R.A,qcoord),b,head)&affine_clear(n,decode(R.A,ucoord),-c,head)
                k=z.bit_count();s+=k;stats['relaxed_lattice_cells']+=1;stats['possible_pairs']+=k
                if k:
                    support.append({'source_interval':[l,h],'t':t,'q_grid':qcoord,'u_grid':ucoord,'b':b,'c':c,'n':n,'pair_mask_hex':hex(z),'count':k,'species_gate':'PA_product_P2' if not low else 'P2_or_triprime','q0_lower':q0})
                    stats['positive_cells']+=1;stats['singleton_cells']+=int(n==1)
        total+=s;byzone['potential_triprime' if low else 'pure_P2']+=s;l=h+1
    assert total==sum(r['count'] for r in support)
    return {'cap':min(R.count(),total),'uncapped':total,'floor':max(0,R.count()-total),'cutoff':cutoff,'stats':dict(stats),'owner_zone_caps':dict(byzone),'target_address_queries':0,'actual_tail_source_queries':0,'destination_product_enumeration':0,'head_only_prime_bank_limit':R.hi-R.lo+1,'support':support,'evidence_class':'ADVANCE_ZERO_ENUM_BOUND with respect to actual tail-source labels and destination-product enumeration; relaxed integer pair strips, not a uniform asymptotic bound'}

def run_count_only(bank=None):
    out=[];support_audit=0;truth_pairs=0
    # The advance stage only has head primes; the full source bank is opened afterward.
    for N in (10000,100000,104300,262144,1000000):
        a,U,L=geom(N);q0=L+1;head=prime_bank(L);R=head_mask(840,a,U,head);cutoff=max(7,root(N)//2)
        assert q0**4>U and q0>U-a
        r=count_only(N,R,q0,head,cutoff)
        # Post-opening control: materialize only these relaxed witnesses, verify
        # every actual LPF product is covered; this is NOT part of the advance cap.
        possible=set()
        for row in r['support']:
            qf=decode(R.A,row['q_grid']);uf=decode(R.A,row['u_grid']);z=int(row['pair_mask_hex'],16)
            while z:
                b=z&-z;j=b.bit_length()-1;z-=b;q=qf+row['b']*j;u=uf-row['c']*j
                x=decode(R.A,qrmul(R.A,grid(R.A,q),grid(R.A,u)))
                assert a<=x<=U and q0<=q<=N and q<=u and witness(R.A,x,q)[2:]==(u,0)
                assert rough_pair(q,u,head,cutoff);assert (q,u) not in possible
                possible.add((q,u));support_audit+=1
        assert len(possible)==r['uncapped']
        # For the smallest shell, independently count ALL relaxed pairs.
        if N==10000:
            brute={(q,u) for q in range(q0,N+1) for u in range(max(q,ceildiv(a,q)),U//q+1) if rough_pair(q,u,head,cutoff)}
            assert brute==possible
        opened=prime_bank(N);rows,ss=exact_on_mask(R,opened);truth={(fs[0][0],x//fs[0][0]) for x,_,fs,_,sp,_ in rows.values() if sp!='P_A'}
        assert truth<=possible and len(truth)<=r['cap'];truth_pairs+=len(truth)
        row={'N':N,'R':R.count(),'q0_lower':q0,**r,'post_open_truth_LPF_pairs':len(truth),'post_open_PA':R.count()-len(truth)}
        out.append(row);print('head-only',N,R.count(),r['cap'],r['floor'],len(truth),flush=True)
    save('count_only',{'rows':out,'post_open_support_checks':support_audit,'post_open_actual_LPF_pairs':truth_pairs})

def rough_pair(q,u,head,cutoff):return all(q%p and u%p for p in head if p<=cutoff)
