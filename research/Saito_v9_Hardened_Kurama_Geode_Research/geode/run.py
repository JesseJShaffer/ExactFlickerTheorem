"""Integer binomial face identities and physical square-onset source fixtures."""
from math import comb,isqrt
from collections import Counter
from pathlib import Path
import json,sys,subprocess,tempfile
HERE=Path(__file__).resolve().parent
def binom(n,k):return comb(n,k) if 0<=k<=n else 0
def weight(d,h,k):return binom(d-k,h+1)+k*binom(d-k,h)
def moments(Q,d):
    M=[sum(val*binom(r,k) for r,val in enumerate(Q)) for k in range(d+1)]
    K=Q[0]
    single=[]
    for m in range(1,d):
        signed_ordinary=sum((-1)**k*(binom(d,m)-binom(k,m))*M[k] for k in range(d))
        signed_face=(-1)**m*Q[m]
        assert signed_ordinary+signed_face==binom(d,m)*K
        single.append([m,binom(d,m),signed_ordinary,signed_face])
    multi=[]
    for h in range(1,d):
        ordinary=sum((-1)**k*weight(d,h,k)*M[k] for k in range(d-h+1))
        faces=sum((r-1)*binom(d-r,h+1-r)*Q[r] for r in range(2,h+2))
        assert ordinary+faces==binom(d,h+1)*K
        multi.append([h,binom(d,h+1),ordinary,faces])
    out=dict(evidence_class='complete_census',Q=Q,M=M,K=K,single=single,simultaneous=multi)
    if d==9:
        assert Q[9]==0
        left=70*(M[0]-M[1])+55*M[2]-35*M[3]+17*M[4]-5*M[5]
        residual=[15*Q[2],10*Q[3],3*Q[4]]
        assert left+sum(residual)==70*K
        floor8=8*(M[0]-M[1])+2*M[2]
        assert floor8<=8*K
        out['reduced_depth8']={'evidence_class':'complete_census','h3_ordinary':left,'h3_faces':residual,
                               'h3_LHS':70*K,'quadratic_lower_numerator_over_8':floor8}
        A=M[1]-M[0]
        five,three=divmod(M[2]-A,6)
        two=A-4*five-2*three
        one=M[0]-two-three-five
        alt=[0,one,two,three,0,five,0,0,0]
        assert min(alt)>=0 and [sum(v*binom(r,k) for r,v in enumerate(alt)) for k in range(3)]==M[:3]
        cubic=M[0]-M[1]+M[2]-M[3]
        assert cubic<=K and all(int(r==0)>=sum((-1)**k*binom(r,k) for k in range(4)) for r in range(9))
        sharp_num=6*(M[0]-M[1])+5*M[2]-3*M[3]
        w2=(M[2]-3*M[3])%6;w4=(w2+3*M[3]-M[2])//6;w3=M[3]-4*w4
        w1=M[1]-2*w2-3*w3-4*w4;w0=M[0]-w1-w2-w3-w4
        sharp=[w0,w1,w2,w3,w4]
        assert w0==-(-sharp_num//6)<=K and min(sharp)>=0
        assert [sum(v*binom(r,k) for r,v in enumerate(sharp)) for k in range(4)]==M[:4]
        assert all(6*int(r==0)>=6*(1-r)+5*binom(r,2)-3*binom(r,3) for r in range(9))
        out['reduced_depth8'].update(K_zero_integer_witness_for_first_three_moments=alt,
                   measured_cubic_lower=cubic,sharp_cubic_lower_numerator_over_6=sharp_num,
                   attained_integer_cubic_floor=w0,integer_witness_first_four_moments=sharp)
    return out

def million():
    with tempfile.TemporaryDirectory() as temp:
        exe=Path(temp)/'shell'
        subprocess.run(['c++','-O3','-std=c++17','-Wall','-Wextra','-Werror',str(HERE/'shell.cpp'),'-o',str(exe)],check=True)
        data=subprocess.check_output([str(exe)],text=True)
    groups={}
    for line in data.splitlines():
        n,d,old,u,cell,*a=map(int,line.split())
        q=a[:d+1];owners=a[d+1:]
        assert len(owners)==3 and sum(owners)==sum(r*v for r,v in enumerate(q))
        groups.setdefault((n,d,old,u),[]).append((cell,q,owners))
    out=[]
    for (n,d,old,u),rows in groups.items():
        assert [z[0] for z in rows]==list(range(4))
        lo=n*n;hi=lo+2*n
        assert old**(d+1)<=hi<u**(d+1)
        max_target=hi;prime_bank_max=n;assert isqrt(max_target)<=prime_bank_max
        total=[sum(q) for q in zip(*(r[1] for r in rows))]
        whole=moments(total,d);carrier_count=whole['M'][0];assert carrier_count>0
        halves=[moments([a+b for a,b in zip(rows[j][1],rows[j+1][1])],d) for j in (0,2)]
        cells=[dict(cell=j,first_owner_split=owners,**moments(q,d)) for j,q,owners in rows]
        out.append(dict(evidence_class='complete_census',n=n,d=d,old=old,u=u,carrier_count=carrier_count,
                        max_target=max_target,prime_bank_max=prime_bank_max,excluded_head_count=2*n-carrier_count,
                        rank_data=whole,halves=halves,cells=cells))
    assert len(out)==8 and all(z['rank_data']['K']==72413 for z in out if z['n']==1000000)
    for n in (1000000,1000001):assert len({z['rank_data']['K'] for z in out if z['n']==n})==1
    firstnine=(17,19,23,29,31,37,41,43,47);witness=1
    for p in firstnine:witness*=p
    assert witness==20475850236047 and all(z['max_target']<witness for z in out)
    return out,witness
def verify():
    single=multi=0
    for d in range(2,33):
        for m in range(1,d):
            for r in range(d+1):
                z=sum((-1)**k*(comb(d,m)-binom(k,m))*binom(r,k) for k in range(d))
                assert z+(-1)**m*(r==m)==(r==0)*comb(d,m);single+=1
        for h in range(1,d):
            assert all(weight(d,h,k)==0 for k in range(d-h+1,d+1))
            for r in range(d+1):
                val=sum((-1)**k*weight(d,h,k)*binom(r,k) for k in range(d-h+1))
                face=(r-1)*binom(d-r,h+1-r) if r>=2 else 0
                assert val+face==(r==0)*comb(d,h+1);multi+=1
    fixtures=[]
    for n,d,u in ((67,4,7),(193,5,7),(300,6,7)):
        L=n*n;U=L+2*n;max_target=U;prime_bank_max=isqrt(U);assert isqrt(max_target)<=prime_bank_max
        assert U<u**(d+1)
        ps=[q for q in range(2,prime_bank_max+1) if all(q%p for p in range(2,isqrt(q)+1))]
        atoms=[set() for _ in range(2*n)];clear=[True]*(2*n)
        for p in ps:
            for x in range(max(p*p,(L//p+1)*p),U+1,p):
                t,r=divmod(x,6);cof,rem=divmod(x,p)
                assert t*6+r==x and p*cof+rem==x and rem==0
                if p<u:clear[x-L-1]=False
                else:atoms[x-L-1].add(p)
        Q=Counter(len(s) for a,s in zip(clear,atoms) if a);carrier_count=sum(Q.values());assert carrier_count>0 and max(Q)<=d
        M=[sum(num*binom(r,k) for r,num in Q.items()) for k in range(d+1)]
        for h in range(1,d):
            assert comb(d,h+1)*Q[0]==sum((-1)**k*weight(d,h,k)*M[k] for k in range(d-h+1))+sum((r-1)*binom(d-r,h+1-r)*Q[r] for r in range(2,h+2))
        strata=[[Counter() for _ in range(4)] for _ in range(3)]
        for i,(passed,src) in enumerate(zip(clear,atoms)):
            if passed:
                x=L+i+1;seam=L+n
                strata[0 if x<seam else 1 if x==seam else 2][x%4][len(src)]+=1
        by_lane=[[[c[r] for r in range(d+1)] for c in row] for row in strata]
        assert all(sum(row[c][r] for row in by_lane for c in range(4))==Q[r] for r in range(d+1))
        fixtures.append(dict(evidence_class='complete_census',N=n,d=d,u=u,rank_by_pronic_chiral=by_lane,Q=[Q[r] for r in range(d+1)],M=M))
    blocks=[]
    n=1000000;L=n*n;U=L+2*n
    for d,u,old in ((3,1009,997),(4,257,251),(5,101,97),(9,17,13)):
        assert old**(d+1)<=U<u**(d+1) and all(any(x%k==0 for k in range(2,isqrt(x)+1)) for x in range(old+1,u))
        blocks.append([d,old,u])
    w=30030;first=(L+w)//w;last=(U+1)//w
    assert (first*w>=L+1 and last*w<=U+1 and (first-1)*w<L+1 and (last+1)*w>U+1)
    active,witness=million()
    return dict(evidence_class='complete_census',full_million_carriers=active,first_nine_rough_sources_product=witness,rank_rows_single=single,rank_rows_multi=multi,physical=fixtures,
                million_shell_heads=blocks,wheel=w,first_full_tile=first,count_full_tiles=last-first,
                start_sliver=first*w-(L+1),end_sliver=U+1-last*w)
if __name__=='__main__':
    out=verify();f=HERE/'receipt.json'
    if '--write' in sys.argv:f.write_text(json.dumps(out,indent=2)+'\n')
    else:assert json.loads(f.read_text())==out
    print('Single-face and simultaneous positive-face rank identities plus exact physical checks.')
