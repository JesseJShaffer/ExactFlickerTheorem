"""Follow-on pre-sealed diagnostic: native cubic source bands and oriented norm controls."""
from fapa import *
from bisect import bisect_left,bisect_right

def cubic_source_bands(N,bank,A=840):
    a,U,L=geom(N);q0=nextprime_after(min(N,L),bank)
    assert q0*q0*q0*q0>U
    live=head(a,U,q0,bank,A)
    h=U//(q0*q0);require_prefix(bank,h)
    p0=bisect_left(bank,q0);pmax=bisect_right(bank,h)
    counts=Counter();cap=Counter();masks=defaultdict(set)
    for i in range(p0,pmax):
        p=bank[i]
        if p*p*p>U:break
        jq=bisect_right(bank,isqrt(U//p))
        for j in range(i,jq):
            q=bank[j];d=p*q;lo=max(q,ceildiv(a,d));hi=U//d
            if lo>hi:continue
            counts['nonempty_integer_third_bands']+=1
            u=q-p
            assert three_band(p,u,lo-p)==d*lo and three_band(p,u,hi-p)==d*hi
            start=bisect_left(bank,lo);stop=bisect_right(bank,hi)
            cap['all']+=stop-start
            if p==q:
                cap['cube']+=int(lo<=q<=hi)
                cap['repeated']+=stop-start-int(lo<=q<=hi)
            else:
                cap['repeated']+=int(lo<=q<=hi)
                cap['triple']+=stop-start-int(lo<=q<=hi)
            for k in range(start,stop):
                v=bank[k];n=three_band(p,u,v-p)
                cls='cube' if p==v else ('repeated' if p==q or q==v else 'triple')
                w=witness(A,n,d);assert w[2:]==(v,0)
                assert key(A,n) in live.pos and proper(p,n) and proper(q,n) and proper(v,n)
                assert key(A,n) not in masks[cls];masks[cls].add(key(A,n))
                counts['sparse_products']+=1
    allm=Mask(A,())
    for cls,ps in masks.items():
        m=Mask(A,ps);assert m.eval11()==cap[cls];allm=allm.disjoint(m)
    assert allm.eval11()==cap['all']==sum(cap[x] for x in ('cube','repeated','triple'))
    row,_,rr,hits=exact_shell(N,bank,A)
    expected=defaultdict(set)
    for n,rec in rr.items():
        f=rec['factors']
        if rec['rsc'][12]==3:
            cls='cube' if len(f)==1 else ('repeated' if len(f)==2 else 'triple')
            expected[cls].add(key(A,n))
    assert dict(masks)==dict(expected)
    assert allm.eval11()==sum(len(s) for s in expected.values())
    return {'N':N,'a':a,'U':U,'q0':q0,'counts':dict(counts),'typed_interval_counts':dict(cap),'exact_primes':row['P'],'live':row['live'],'semiprime_population':row['masked_union']-cap['all'], 'evidence_class':'EXACT_SOURCE_INTERVAL_COUNT; sparse exact source oracle separately checked; not a destination-free symbolic strict surplus'}

def modpow(a,e,p):
    r=1
    while e:
        if e&1:r=r*a%p
        a=a*a%p;e//=2
    return r

def norms(B,c,targets):
    out={}
    for b in range(1,isqrt(B//c)+1):
        y=c*b*b
        for a in range(1,isqrt(B-y)+1):
            n=a*a+y
            if n in targets:out[n]=(a,b)
    return out

def galois(bank,limit):
    ps=[p for p in bank if p<=limit and p%24==1];target=set(ps)
    norm3=norms(limit,3,target);norm27=norms(limit,27,target);norm64=norms(limit,64,target)
    assert set(norm3)==target
    counts=Counter();classes=defaultdict(list);examples=[]
    for p in ps:
        a,b=norm3[p];cubic=modpow(2,(p-1)//3,p)==1;quartic=modpow(2,(p-1)//4,p)==1
        assert cubic==(p in norm27)==(b%3==0), ('cubic',p,a,b,cubic)
        assert quartic==(p in norm64), ('quartic',p,quartic)
        counts['prime_1_mod24']+=1;counts['cubic_split' if cubic else 'cubic_3cycle']+=1
        counts['quartic_split' if quartic else 'quartic_22']+=1
        counts['joint_'+str(int(cubic))+str(int(quartic))]+=1
        classes[int(cubic)].append(p)
    pair=Counter()
    for p in classes[0][:32]:
        a,b=norm3[p]
        for q in classes[0][:32]:
            if p>=q:continue
            c,d=norm3[q];signs=[]
            for e in (-1,1):
                x=a*c-3*b*d*e;y=a*d*e+b*c
                assert x*x+3*y*y==p*q
                if y%3==0:
                    z=y//3;assert x*x+27*z*z==p*q;signs.append((e,x,z))
                pair['oriented_products']+=1
            assert len(signs)==1;pair['nonprincipal_pair_principal_exists']+=1
            if len(examples)<5:examples.append({'p':p,'q':q,'p_norm3':[a,b],'q_norm3':[c,d],'product_norm27':list(signs[0])})
    for p in classes[1][:32]:
        a,b=norm3[p]
        for q in classes[0][:32]:
            c,d=norm3[q]
            for e in (-1,1):
                x=a*c-3*b*d*e;y=a*d*e+b*c
                assert x*x+3*y*y==p*q and y%3!=0;pair['mixed_orientation_exclusions']+=1
    def discriminant(s1,s2,s3):return s1*s1*s2*s2-4*s2*s2*s2-4*s1*s1*s1*s3-27*s3*s3+18*s1*s2*s3
    gap=Counter();p1=p2=None
    for p in bank:
        if p>1000000:break
        if p1 is not None and p2 is not None:
            a,b,c=p2,p1,p;s1=a+b+c;s2=a*b+a*c+b*c;s3=three_band(a,b-a,c-a)
            delta=discriminant(s1,s2,s3);V=(b-a)*(c-a)*(c-b);assert delta==V*V
            gap['consecutive_prime_triples']+=1
            if 'old_gap' in gap:
                x,y,z=gap['old_gap'],b-a,c-b
                delta=discriminant(x+y+z,x*y+x*z+y*z,x*y*z)
                assert delta==(x-y)*(x-y)*(x-z)*(x-z)*(y-z)*(y-z)
                gap['gap_triples']+=1;gap['repeated_gap_roots']+=int(delta==0)
            gap['old_gap']=b-a
        p2,p1=p1,p
    gap.pop('old_gap',None)
    return {'limit':limit,'prime_splitting_counts':dict(counts),'oriented_norm_controls':dict(pair),'inverse_class_witnesses':examples,'split_integer_cubic_controls':dict(gap),'evidence_class':'EXACT_FINITE_ORACLE; no scalar Frobenius multiplication on rational composite integers; no uniform advance gain asserted'}

if __name__=='__main__':
    bank=prime_bank(10000000)
    r=[]
    for N in (128,1024,10000,100000,1000000):
        row=cubic_source_bands(N,bank);r.append(row);print(row,flush=True)
    save('cubic_bands',r)
    g=galois(bank,10000000);save('galois',g);print(g,flush=True)
