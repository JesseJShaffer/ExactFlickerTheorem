"""Independent exact replay. Only the target list enters from the pinned survey."""
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from math import isqrt, prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PIN = '9f4f5dcc42181b716ef1f39f1b7d8bd002bf0ef888c20f61100995d65f797c3e'
SURVEY = HERE.parent / 'v3_55A_Goldbach_RowSpaceDual_O2_Survey6_Lab' / 'receipt_v3_55A_goldbach_rowspace_dual_o2.json'
SCALE = 1000000000000
OPS = Counter()


def reject(s):
    raise ValueError(s)


def bracket(x):
    x = F(x)
    if max(x.numerator.bit_length(), x.denominator.bit_length()) > 512:
        x = F(-((-x.numerator*SCALE)//x.denominator), SCALE)
    return [x.numerator, x.denominator]


def check(row, **fields):
    for k,v in fields.items():
        want = bracket(v) if isinstance(v,F) else v
        assert row[k] == want, (k,row[k],want)
        OPS['survey_comparisons'] += 1


def sq(x):
    return x*x


def gate(a,b):
    return a>0 and b<a*a


def up_root(x):
    v = isqrt(x.numerator*sq(SCALE)//x.denominator)
    v += v*v*x.denominator < x.numerator*sq(SCALE)
    assert sq(F(v,SCALE)) >= x and (not v or sq(F(v-1,SCALE)) < x)
    return F(v,SCALE)


def cutoff(n,num,den):
    k=prod([n]*num)
    a,b=0,n+1
    while b-a>1:
        j=(a+b)//2
        if prod([j]*den)<=k:
            a=j
        else:
            b=j
    return a


def pulse(p,x):
    return x//p-(x-1)//p


def lead(top):
    """#171. The earlier square frontier decides every new source by its own pulse."""
    if top < 2:
        return []
    old = lead(isqrt(top))
    def clear(x):
        for p in old:
            if p*p>x:
                break
            if pulse(p,x):
                return False
        return True
    return old+[x for x in range(isqrt(top)+1,top+1) if clear(x)]


def rulers(ps):
    steps={1}
    a=b=1
    for k,p in enumerate(ps,1):
        a*=k
        b*=p
        steps.update((a,b))
        if min(a,b)>ps[-1]:
            break
    return sorted(steps)


def tree_sum(items):
    vs=list(items)
    if not vs:
        return F()
    while len(vs)>1:
        vs=[vs[i]+vs[i+1] for i in range(0,len(vs)-1,2)]+(vs[-1:] if len(vs)%2 else [])
    return vs[0]


def harmonic(Q,steps):
    h=Counter()
    for q in Q:
        k=(isqrt(1+4*q)-1)//2
        a=max(k*(k+1),steps[bisect_right(steps,q)-1])
        assert a<=q<(k+1)*(k+2)
        h[a]+=1
    return tree_sum(F(b,a) for a,b in h.items())


class Carrier:
    def __init__(self,E,ps,steps):
        self.E=E
        c=cutoff(E,1,3)
        a=bisect_right(ps,c)
        b=bisect_right(ps,isqrt(E))
        self.p0=ps[a]
        U=sq(self.p0)
        self.Q=qs=[q for q in ps[a:b] if not pulse(q,E)]
        self.H=harmonic(qs,steps)
        # The lower arm is prime by the p0 square horizon. It has exactly one indexed source.
        P=ps[a:bisect_right(ps,U-1)]
        assert P[0]>=7 and U<E-1
        block={x for x in P if all(not pulse(p,E-x) for p in ps[:5])}
        self.pa=len(block)
        self.active=[p for p in ps[5:a] if not pulse(p,E)]
        # Pull each bank waveform back from E-x by the cofactor coordinate.
        self.bits=bits={}
        for i,p in enumerate(self.active):
            bit=1<<i
            for u in range((E-U)//p+1,(E-7)//p+1):
                x=E-p*u
                if x in block:
                    bits[x]=bits.get(x,0)|bit
        self.s=s=len(block)-len(bits)
        assert s>2
        self.fibers={}
        linear=pairs=0
        sub=count=mass=0
        main=tree_sum(F(self.pa*self.pa,q) for q in qs)
        vterms=[]
        unique=set()
        # Reconstruct addresses from u. Independently verify their pulses and pair gaps.
        for q in qs:
            xs=[x for u in range((E-U)//q+1,(E-7)//q+1) if (x:=E-q*u) in block]
            if xs:
                self.fibers[q]=xs
            n=len(xs)
            t=sum(x not in bits for x in xs)
            assert all(pulse(q,E-x) for x in xs)
            OPS['late_arm_hits']+=n
            for x,y in combinations(xs,2):
                assert x>y and x-y<U<=q*q and pulse(q,x-y) and (x,y) not in unique
                unique.add((x,y))
            linear+=q*t
            pairs+=q*t*(t-1)
            mass+=q*n*(n-1)
            sub+=q*n
            count+=n
            vterms.append(F(sq(q*n-self.pa),q))
        self.N2=mass
        self.sub=sub
        self.linear=linear
        self.pairs=pairs
        self.rows=2*len(unique)
        OPS['ordered_pairs']+=self.rows
        self.V=tree_sum(vterms)
        self.shift=2*(self.pa*count-main)
        assert main+self.V+self.shift-sub==mass
        self.main=main
        self.fcap=main+self.shift-F(sub,4)
        self.top=sum(E-U<q*isqrt(E) for q in qs)
        self.zero=isqrt(E)*(s+self.top*(self.top-1)//2)
        assert linear<=self.zero
        self.header=dict(C3=c,p0=self.p0,PA5_card=self.pa,P_card=len(P),Q_card=len(qs),s=s)

    def report(self,ref):
        check(ref,**self.header)
        rate=self.V/self.sub
        if self.E>223093290:
            check(ref['exp3_bdh_fano_dissection'],fano_PA5=rate,bdh_ratio_PA5=self.N2/self.main,
                  V_le_3_4_DiagSub=4*self.V<=3*self.sub,
                  V_plus_MeanShift_le_DiagSub=self.V+self.shift<=self.sub)
            assert 4*self.V<=3*self.sub and self.N2<=self.fcap and self.N2<=self.main
        return dict(E=self.E,**self.header,ordered=self.rows,N2=self.N2,linearNumerator=self.linear,
                    zeroNumerator=self.zero,pairNumerator=self.pairs,DiagSub=self.sub,
                    Fano=bracket(rate),bdh_three_quarters=4*self.V<=3*self.sub,
                    meanShift=bracket(self.shift),top=self.top)


def submasks(m):
    t=m
    while t:
        yield t
        t=(t-1)&m
    yield 0


def factors(m):
    while m:
        i=m&-m
        yield i.bit_length()-1
        m-=i


class Model:
    def __init__(self,B,cut,paired):
        # Generate the divisor ideal recursively. Keep each strike as its source bit.
        D={}
        def extend(d,m,start):
            D[m]=d
            for i in range(start,len(B)):
                if d*B[i]>cut:
                    break
                extend(d*B[i],m+(1<<i),i+1)
        extend(1,0,0)
        self.D=D
        R=prod((p-2)*(p-2) if paired else p-2 for p in B)
        # Integer products. For every d let Gd = R / kernelG(d).
        Gd={}
        for m in D:
            num=den=1
            for j in factors(m):
                p=B[j]
                num*=2*p-3 if paired else 1
                den*=sq(p-2) if paired else p-2
            Gd[m]=(R//den)*num
        scale=sum(Gd.values())
        self.G=F(scale,R)
        self.scale=scale
        def f(m):
            a=prod(B[j]-1 for j in factors(m))
            return F(a*a,prod(2*B[j]-3 for j in factors(m))) if paired else F(a)
        self.w=w={}
        for m in D:
            val=f(m)*sum(k for t,k in Gd.items() if m&t==m)
            assert val.denominator==1
            w[m]=(-1 if m.bit_count()%2 else 1)*int(val)
        assert w[0]==scale
        self.lam=lam=Counter()
        for m,wm in w.items():
            for t,wt in w.items():
                lam[m|t]+=wm*wt
        self.f={m:f(m) for m in lam}
        self.center=scale*R
        assert sum(lam[m]/self.f[m] for m in lam)==self.center
        for i in range(len(B)):
            k=1<<i
            assert lam[k]==2*scale*w[k]+sq(w[k])
            assert abs(lam[k])+2*sq(w[k])==2*scale*abs(w[k])+sq(w[k])
            OPS['prime_collision_credits']+=1

    def grouped(self,hits,total):
        debit=F()
        err=F()
        for t,a in self.lam.items():
            e=a*(hits[t]-total/self.f[t])
            debit+=abs(e)
            err+=e
        return debit/sq(self.scale),err/sq(self.scale)


def cond_values(B,model,ps):
    # C is a common multiple of f1(d), so C^2 handles lcm(d,e).
    f1={m:prod(B[i]-1 for i in factors(m)) for m in model.lam}
    g1={m:prod(B[i]-2 for i in factors(m)) for m in model.D}
    C=1
    for p in ps:
        if p>max(f1[t] for t in model.D):
            break
        k=p
        while any(pulse(k, f1[t]) for t in model.D):
            C*=p
            k*=p
    assert all(sq(C)%a==0 for a in f1.values())
    # Expand the quotient projection 1/f1(m without u) on the Boolean support.
    kernel=Counter()
    for m,l in model.lam.items():
        coeff=l*(sq(C)//f1[m])
        for sub in submasks(m):
            kernel[sub]+=coeff*prod(B[j]-2 for j in factors(sub))
    @lru_cache(None)
    def cond(u):
        # Independent column diagonal after moving exposed sources out of d.
        col=Counter()
        for d,w in model.w.items():
            r=d&~u
            for k in submasks(r):
                col[k]+=w*(C//f1[r])
        v=sum(g1[r]*sq(c) for r,c in col.items())
        assert v==sum(kernel[t] for t in submasks(u))
        OPS['projected_kernel_diagonals']+=1
        return v
    return C,cond


def run(c,num,den,ps,ref):
    cut=cutoff(c.p0,num,den)
    B=[p for p in c.active if p<=cut]
    mask=(1<<len(B))-1
    one,two=Model(B,cut,False),Model(B,cut,True)
    C,cond=cond_values(B,two,ps)
    sc=sq(two.scale)
    cc=sq(C)
    inv={m:int(sq(cc)/v) for m,v in two.f.items()}
    assert all(v*inv[m]==sq(cc) for m,v in two.f.items())
    diag_base=sum(sq(inv[m]*v) for m,v in two.lam.items())
    @lru_cache(None)
    def score(u):
        v=sum(two.w.get(t,0) for t in submasks(u))
        assert sq(v)==sum(two.lam.get(t,0) for t in submasks(u))
        return sq(v)-two.center
    hits=[Counter(),Counter()]
    by_x=defaultdict(lambda:[0,0,0,0,0])
    qm=defaultdict(lambda:[0]*5)
    un=[0]*5
    samples=[]
    total=0
    qactive=0
    max_weight=0
    for q,xs in c.fibers.items():
        n=len(xs)
        masks={x:c.bits.get(x,0)&mask for x in xs}
        for u in masks.values():
            for t in submasks(u):
                hits[0][t]+=q
        if n<2:
            continue
        qactive+=1
        rows=n*(n-1)
        arm=Counter()
        diag=Counter()
        terms=[]
        counts=Counter()
        for x,y in combinations(xs,2):
            m=masks[x]|masks[y]
            z=score(m)
            arm[x]+=z
            arm[y]+=z
            diag[x]+=z*z
            diag[y]+=z*z
            terms.append((x,y,z))
            counts[m]+=2
        T=sum(arm.values())
        rd=sum(diag.values())
        shared=4*(sum(a*a for a in arm.values())-rd)
        # Each incident sum includes the two orientations of the unordered edge.
        disj=sum(2*z*(T-2*arm[x]-2*arm[y]+2*z) for x,y,z in terms)
        assert T*T==2*rd+shared+disj
        OPS['q_mirror_shared_disjoint']+=1
        if not samples:
            x,y,z=terms[0]
            addr=(c.E-x)*(c.E-y)
            idx=next((t for t in two.lam if t and pulse(prod(B[i] for i in factors(t)),addr)),0)
            m=prod(B[i] for i in factors(idx))
            assert idx&(masks[x]|masks[y])==idx
            t,r=divmod(addr,2310)
            assert t*2310+r==addr and addr//m*m==addr
            samples.append(dict(q=q,x1=x,x2=y,upper1=c.E-x,upper2=c.E-y,
                cof1=(c.E-x)//q,cof2=(c.E-y)//q,W=2310,t=t,r=r,product=addr,
                modulus=m,cofactor=addr//m,rem=addr%m))
        total+=q*T
        for x in xs:
            b=by_x[x]
            b[0]+=q*(n-1)
            b[1]+=q*arm[x]
            b[2]+=sq(q)*(n-1)
            b[3]+=sq(q)*diag[x]
            b[4]+=sq(q)*arm[x]
        # Recover each centered q-slice from the signed lcm columns.
        cells=Counter()
        for m,k in counts.items():
            max_weight=max(max_weight,score(m)+two.center)
            for t in submasks(m):
                if t in two.lam:
                    cells[t]+=k
                    hits[1][t]+=q*k
        assert sum(two.lam[t]*v for t,v in cells.items())-two.center*rows==T
        moddiag=sq(rows)*diag_base+sum(sq(two.lam[t])*v*sq(cc)*(v*sq(cc)-2*rows*inv[t])
                                        for t,v in cells.items())
        for j,h in enumerate((rd,shared,disj,T*T,moddiag)):
            qm[rows][j]+=q*h
            un[j]+=q*q*h
    assert sum(v[0] for v in by_x.values())==hits[1][0]==c.N2 and hits[0][0]==c.sub
    tri1,e1=one.grouped(hits[0],c.sub)
    tri2,e2=two.grouped(hits[1],c.N2)
    assert e2==F(total,sc)
    n=c.N2
    s2=sq(c.s)
    s4=sq(s2)
    main=n/two.G
    assert c.linear<=c.sub/one.G+e1<=c.sub/one.G+tri1
    assert c.pairs<=main+e2<=main+tri2
    L=c.sub/one.G+tri1
    rm=F(sq(c.s-2))/c.H
    def price(fixed,v):
        return c.H*(fixed/s2+up_root(v/s4))*F(s2,sq(c.s-2))
    qd,sh,dj,qs,md=(tree_sum(F(arr[i],b) for b,arr in qm.items())/sq(sc) for i in range(5))
    md/=sq(sq(cc))
    assert 2*qd+sh+dj==qs and sq(e2)<=n*qs
    # A second grouping by first physical address, including multiple late hits.
    weighted=defaultdict(lambda:[0]*5)
    raw=corrected=bias=negative_mass=0
    for x,(nx,t,q2,rd,qt) in by_x.items():
        m=c.bits.get(x,0)&mask
        shift=cond(m)-two.center*cc
        residual=t*cc-nx*shift
        # q is recoverable per x unless a double hit requires the mixed first moment.
        if residual<0:
            negative_mass+=nx
        raw+=t
        corrected+=residual
        bias+=nx*shift
        a=weighted[nx]
        a[0]+=sq(t)
        a[1]+=rd
        a[2]+=sq(residual)
        a[3]+=rd*sq(cc)+q2*sq(shift)-2*cc*qt*shift
        a[4]+=q2
    assert raw==total and raw*cc==corrected+bias
    bias=F(bias,sc*cc)
    corrected=F(corrected,sc*cc)
    assert e2==bias+corrected
    rw,rdiag,cw,cd,qn=(tree_sum(F(arr[j],b) for b,arr in weighted.items()) for j in range(5))
    rw/=sq(sc)
    rdiag/=sq(sc)
    cw/=sq(sc*cc)
    cd/=sq(sc*cc)
    assert sq(e2)<=n*rw and sq(corrected)<=n*cw
    assert cd>=0 and cw>=0
    fixed=L+main+abs(bias)
    diag_ok=gate(rm-fixed,n*cd)
    full_ok=gate(rm-fixed,n*cw)
    direct_ok=sq(corrected)<=n*cd
    assert cw>cd or direct_ok
    pole=max(negative_mass,n-negative_mass)
    assert sq(corrected)<=pole*cw<=n*cw
    assert diag_ok and full_ok
    check(ref,d_cut=cut,D_card=len(two.D),M_card=len(two.lam),N_2=n,totalG_2P=two.G,
          main_2P=main/s2,quad_2P=(main+e2)/s2,grouped_tri_2P=tri2/s2,
          abs_sw_2P_le_1=max_weight<=sc,q_active_card=qactive)
    check(ref['q_outer_mass_weighted'],RowDiag_q_norm=qd/s4,RowOffDiag_q_norm=(qs-qd)/s4,
          RowSharedArm_q_norm=sh/s4,RowDisjoint_q_norm=dj/s4,Diag_q_norm=md/s4,
          OffDiag_q_norm=(qs-md)/s4,joint_a0_full=price(L+main,n*qs),
          joint_a0_diag_only_eft_off=price(L+main,n*md))
    check(ref['q_outer_unweighted'],RowDiag_q_norm=F(un[0],s4*sq(sc)),
          RowOffDiag_q_norm=F(un[3]-un[0],s4*sq(sc)),Diag_q_norm=F(un[4],s4*sq(sc*sq(cc))))
    rows=ref['x_outer_rowspace_dual']
    check(rows,x_active_card=len(by_x),Q_norm_x=qn)
    check(rows['raw_x1'],S_x_raw_norm=rw/s4,RowDiag_x_raw_norm=rdiag/s4,
          RowOffDiag_x_raw_norm=(rw-rdiag)/s4,joint_a0=price(L+main,n*rw))
    check(rows['cond_x1'],S_x_cond_norm=cw/s4,RowDiag_x_cond_norm=cd/s4,
          RowOffDiag_x_cond_norm=(cw-cd)/s4,RowOffDiag_x_cond_le_0=cw<=cd,
          E_cond_norm=corrected/s2,E_bias_norm=bias/s2,scr_cond_full_pass=full_ok,
          scr_cond_rowdiag_only_pass=diag_ok,joint_a0_cond_full=price(fixed,n*cw),
          joint_a0_cond_rowdiag_only=price(fixed,n*cd))
    OPS['signed_conditional_rows']+=len(by_x)
    return dict(E=c.E,d=cut,sample=samples[0],N2=n,ON_signed=full_ok,ON_diag_budget=diag_ok,
                ON_nonpos_off=cw<=cd,ON_split_pays_diag=pole*cw<=n*cd,
                polarity_mass=pole,split_a0=bracket(price(fixed,pole*cw)),
                split_diag_ratio=bracket((pole*cw)/(n*cd)),ON_diag_direct=direct_ok,ON_q=gate(rm-L-main,n*qs),
                OFF_raw=gate(rm-L-main,n*rw),OFF_mod_diag=gate(rm-L-main,n*md),
                OFF_abs_sw=max_weight<=sc,ON_zero_linear=gate(rm-c.zero-main-abs(bias),n*cw),
                ON_fano_room=gate(rm-L-c.fcap/two.G-abs(bias),c.fcap*cw),
                ON_actual_linear=gate(rm-c.linear-main-abs(bias),n*cw),
                raw_a0=bracket(price(L+main,n*rw)),signed_a0=bracket(price(fixed,n*cw)),
                diag_a0=bracket(price(fixed,n*cd)),cross_over_diag=bracket((cw-cd)/cd),
                direct_diag_ratio=bracket(sq(corrected)/(n*cd)),bias=bracket(bias/s2),
                q_shared_over_diag=bracket(sh/qd),q_disjoint_over_diag=bracket(dj/qd),
                raw_cross_over_diag=bracket((rw-rdiag)/rdiag))


def survey():
    data=SURVEY.read_bytes()
    assert sha256(data).hexdigest()==PIN
    return json.loads(data,parse_float=reject,parse_constant=reject)


def summarize(rows):
    fields=[k for k,v in rows[0].items() if isinstance(v,bool)]
    result={k:sum(r[k] for r in rows) for k in fields}
    result['size']=len(rows)
    result['positive_cross']=[v['E'] for v in rows if not v['ON_nonpos_off']]
    for k in ('signed_a0','diag_a0','raw_a0','cross_over_diag','direct_diag_ratio','split_diag_ratio','split_a0'):
        worst=max(rows,key=lambda v:F(*v[k]))
        result['max_'+k]=[worst['E'],worst[k]]
    return result


def main():
    assert __debug__
    src=survey()
    post=set(src['groups']['past_223M_all60'])
    hi=set(src['groups']['highlight_13'])
    assert len(post)==60 and len(hi)==13 and min(post)>223093290
    top=max(post|hi)
    small=lead(isqrt(top))
    hi_source=next(p for p in small if p*p*p>top)
    ps=lead(hi_source*hi_source)
    steps=rulers(ps)
    OPS['extendBankLead']+=len(ps)
    result={'post_3_4':[],'highlight_17_20':[]}
    frames=[]
    for r in src['rows']:
        E=r['E']
        if E not in post|hi:
            continue
        c=Carrier(E,ps,steps)
        frames.append(c.report(r))
        if len(frames)%10==0:
            print('replayed',len(frames),'targets',file=sys.stderr,flush=True)
        if E in post:
            result['post_3_4'].append(run(c,3,4,ps,r['cutoffs']['p0_075']))
        if E in hi:
            result['highlight_17_20'].append(run(c,17,20,ps,r['cutoffs']['p0_085']))
    assert {v['E'] for v in result['post_3_4']}==post
    assert {v['E'] for v in result['highlight_17_20']}==hi
    out=dict(mission='P3-GB-V356B-COND-X1-ROWSPACE-BDH-FANO',all_checks_ok=True,
             input_sha256=PIN,summary={k:summarize(v) for k,v in result.items()},
             post_Fano_3_4=sum(r['bdh_three_quarters'] for r in frames if r['E'] in post),
             rational_encoding='Exact pairs to 512 bits, otherwise upward rounded to 1 / 1000000000000 after all tests',
             native_operator_receipts=dict(OPS),frames=frames,tests=result)
    data=json.dumps(out,sort_keys=True,indent=2,allow_nan=False)
    assert json.loads(data,parse_float=reject,parse_constant=reject)==out
    print(data)


if __name__=='__main__':
    main()
