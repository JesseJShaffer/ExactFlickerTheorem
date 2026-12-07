#!/usr/bin/env python3
"""Deterministic finite controls. Run with python3 -B run_tests.py --full."""
import sys,json,ast
from pathlib import Path
from hashlib import sha256
from itertools import combinations_with_replacement
from collections import Counter
import engine as g
ROOT=Path(__file__).resolve().parent
if not sys.dont_write_bytecode:raise RuntimeError('use python3 -B')
def save(name,x):
    (ROOT.joinpath('results',name)).write_text(json.dumps(x,sort_keys=True,indent=2)+'\n')
def first_tests():
    formal=[];signed=[]
    for K in range(2,6):
        W=g.formal_inverse(K,12)
        formal.append({'K':K,'coefficients':len(W),'weight':12,'largest':max(W.values())})
        for D in range(13):
            for cs in ((1,)*(K-1),tuple(2 if i%2==0 else -3 for i in range(K-1)),tuple(-1 if i%2==0 else 2 for i in range(K-1))):
                H,R=g.signed_residual_order(cs,D)
                first=next((i for i,c in enumerate(R) if c),None)
                assert first is None or first>=D+2
                signed.append({'K':K,'D':D,'c':cs,'first_residual_degree':first})
    ratios=[(1,2),(9,10),(99,100),(9999,10000),(1,1)];rows=[]
    for k in range(2,13):
        for n,d in ratios:
            zn=g.ipow(k-1,k-1)*n;zd=g.ipow(k,k)*d
            lo,hi,den,steps=g.normalized_root_bracket(k,zn,zd,80);s=[]
            for depth in (32,128):
                br=g.series_bracket(k,zn,zd,depth,80)
                if br is None:s.append(None);continue
                l,u,scale=br
                assert l*den<=hi*scale and lo*scale<=u*den
                s.append({'depth':depth,'lo':l,'hi':u,'scale':scale,'width':u-l})
            rows.append({'k':k,'critical_ratio':[n,d],'lo':lo,'hi':hi,'den':den,'steps':steps,'series':s})
    num=rep=eq=0
    for r in combinations_with_replacement(range(-8,21),3):
        assert g.decode_integer_cubic(*g.cubic_signature(*r))==r
        rep+=len(set(r))==2;eq+=len(set(r))==1;num+=1
    prime_rows=0
    for r in combinations_with_replacement(g.prime_bank(97),3):
        assert g.decode_integer_cubic(*g.cubic_signature(*r))==r;prime_rows+=1
    extra=[]
    for a in (2,3,17):
        for d in (0,1,2,100):
            for b in (8,32,96,256,1024):
                r=tuple(sorted((a,a+d,(1<<b)+37)))
                assert g.decode_integer_cubic(*g.cubic_signature(*r))==r
                extra.append({'root_bits':b,'roots':r,'recovered':True})
    negative=[(0,-2,0),(0,1,1),(2,1,2),(1,1,1)]
    for s in negative:assert g.decode_integer_cubic(*s) is None
    rscrows=[]
    for n in (1,32,96,1215,3125,4725,17*19*23,29*29*31,37*37*37,2*2*3*3*3*5*5*5*5*5):
        f=g.verify_factor(n,g.prime_bank(g.iroot(n,2)))
        R,S,C,*_=g.rsc(f);roots=tuple(sorted((R,S*S,C*C*C)))
        assert g.decode_integer_cubic(*g.cubic_signature(*roots))==roots
        rscrows.append({'n':n,'RSC':(R,S,C),'root_multiset':roots})
    s=2;c=3;n=7;F=g.marked_coeff((0,n))
    marked=[F*g.choose(n,i)*g.ipow(s,i)*g.ipow(c,n-i) for i in range(n+1)]
    assert sum(marked)==F*g.ipow(s+c,n)
    save('inverse.json',{'formal':formal,'signed_residual_tests':len(signed),'signed':signed,'root_series_comparison':rows,'integer_cubic_grid':num,'two_equal':rep,'all_equal':eq,'prime_multiset_triples':prime_rows,'large_controls':extra,'rejection_controls':negative,'RSC_blocks':rscrows,'collapsed_cubic_marked_layer':marked})
    print('inverse complete:',sum(r['coefficients'] for r in formal),'formal coefficients;',len(signed),'signed residual tests;',num,prime_rows,len(extra),'cubic controls',flush=True)
def bilateral_test():
    ct=monotone=0
    for m in range(1,13):
        d=2*m+1;den=(m+1)*(m+1)
        assert g.pdiag(m,0,0)==den and g.pdiag(m,m+1,m+1)==0
        for a in range(49):
            for b in range(49):
                assert g.pdiag(m,a,b)<=den*int(a==0 and b==0);ct+=1
        for r in range(2*m+2,97):
            a=r//2;b=r-a;mx=g.choose(a,m)*g.choose(b,m)
            for i in range(r+1):assert g.choose(i,m)*g.choose(r-i,m)<=mx;monotone+=1
            p=(r+1)//2;q=r+1-p
            assert g.choose(p,m)*g.choose(q,m)*g.choose(r-1,2*m)<=mx*g.choose(r,2*m)
    for a in range(4):
        for b in range(4):
            q=int(a==2);r=int(b==2)
            assert (g.A2(a)+q)*(g.A2(b)+r)==9*int(a==b==0)
            assert g.pdiag(2,a,b)+q*r==9*int(a==b==0)
            assert g.pdiag(3,a,b)+int(a==b==3)==16*int(a==b==0)
            assert g.A2(a)*g.A2(b)-q*r<=9*int(a==b==0)
    assert g.A2(4)==3
    save('geode_pointwise.json',{'global_P_family_checks':ct,'balanced_max_checks':monotone,'negative_rank_cap_control':{'r':4,'A2':g.A2(4)},'rank_le_3_pairs':16,'triangular_not_bonf_control':[g.triangular(5,6),g.bonf(5,6)]})
    print('pointwise complete',ct,monotone,flush=True)
def difference_test():
    maxE=512;bank=g.prime_bank(maxE);f={n:g.verify_factor(n,bank) for n in range(2,maxE+1)}
    def prime(a):return f[a]==((a,1),)
    counts=Counter();cube_examples=[]
    for E in range(4,maxE+1,2):
        wins=matches=cubes=0
        for a in range(2,E//2+1):
            b=E-a;n=a*b;ff=Counter(dict(f[a]));ff.update(dict(f[b]));ps=sorted(ff);ds={1}
            for p in ps:ds={x*g.ipow(p,i) for x in ds for i in range(ff[p]+1)}
            ly=min(ps);sy=max(d for d in ds if d*d<=n)
            mt=ly==sy==a;win=prime(a) and prime(b);cube=prime(a) and b==a*a
            assert mt==(win or cube) and not(win and cube)
            assert n-((a-1)*(b-1)-1)==E and (E*E-4*n)==(b-a)*(b-a)
            if cube:assert E%3!=1;cube_examples.append({'E':E,'a':a,'b':b})
            matches+=mt;wins+=win;cubes+=cube;counts['rectangles']+=1
        assert matches==wins+cubes and cubes<=1
        counts['E_targets']+=1;counts['cube_exceptions']+=cubes;counts['prime_pairs']=counts['prime_pairs']+wins
    maxn=50000;pr=g.prime_bank(g.iroot(maxn,2));fiber=Counter();byOmega=Counter();boundary=[]
    for n in range(2,maxn+1):
        f=g.verify_factor(n,pr);Om=sum(e for _,e in f);phi=n
        for p,e in f:phi=phi//p*(p-1)
        delta=n-phi;E=delta+1;d=f[0][0];assert n//d<=delta
        for m in range(2,8):
            if Om>=m:assert g.ipow(n,m-1)<=g.ipow(delta,m)
            if g.ipow(n,m-1)>g.ipow(delta,m):assert Om<m
            fiber['rank_implications']+=1
        if Om<=3:
            roots=tuple(p for p,e in f for _ in range(e))
            if Om==1:expected=2
            elif Om==2:
                a,b=roots;expected=a+1 if a==b else a+b
            else:
                a,b,c=roots;e1,e2,_=g.cubic_signature(a,b,c)
                if a==c:expected=a*a+1
                elif a==b:expected=a*b+a*c-a+1
                elif b==c:expected=b*b+a*b-b+1
                else:expected=e2-e1+2
                assert g.decode_integer_cubic(e1,e2,n)==roots
            assert expected==E;byOmega[Om]+=1
        if n*n>g.ipow(delta,3) and 4*n<=E*E and E>=4:
            assert Om==2 and len(f)==2 and sum(p for p,e in f)==E;fiber['high_cototient_matches']+=1
        if Om==3 and len(f)==1:
            assert n*n==g.ipow(delta,3) and E==d*d+1
            if len(boundary)<6:boundary.append((n,E))
    save('difference.json',{'rectangle_counts':dict(counts),'cube_exceptions':cube_examples,'cototient':dict(fiber),'species_difference_counts':dict(byOmega),'cubic_boundary_samples':boundary})
    print('difference complete',dict(counts),dict(fiber),flush=True)
def cells_test(full):
    rows=[];small=[]
    for N in range(2,513):
        a=N*N+1;b=(N+1)*(N+1);z=g.iroot(b-1,4);r=g.stream_cells(a,b,z)
        small.append({k:r[k] for k in ('live','rank_hist','Q','G1_cubic_lower','exact_prime_left')})
    save('small_shells.json',{'N_range':[2,512],'rows':small})
    print('small shells complete',flush=True)
    for N in (128,256,1024,4096,16384,65536,262144,1000000):
        a=N*N+1;b=(N+1)*(N+1)
        if N>65536:
            w=2*g.iroot(N,2);a=max(a,N*(N+1)-w);b=min(b,N*(N+1)+w+1)
        z=g.iroot(b-1,4);r=g.stream_cells(a,b,z);r.update(N=N,geometry='pronic' if N>65536 else 'full_open_shell');rows.append(r)
        print('shell',N,'R',r['live'],'K',r['exact_prime_left'],'Q',r['Q'],'G3',r['G1_cubic_lower'],flush=True)
    Es=[720,30030,518400,9699690] if full else [720,30030,518400];prs=[]
    for E in Es:
        for degree in (4,3):
            z=g.iroot(E-1,degree);lo=max(3,z+1);hi=E//2+1
            r=g.stream_cells(lo,hi,z,E=E);r['head_degree']=degree;prs.append(r)
            print('paired',E,degree,'R',r['live'],'W',r['W'],'P5',r['P5_floor'],'P7',r['P7_floor'],'Q',r['Q'],'QQ',r['typed_QQ'],flush=True)
    save('cells.json',{'shells':rows,'paired':prs,'full':full})
def hygiene():
    bad=[]
    for p in [ROOT.joinpath('engine.py'),ROOT.joinpath('run_tests.py')]:
        t=ast.parse(p.read_text())
        for x in ast.walk(t):
            if isinstance(x,(ast.Pow,ast.Div)) or isinstance(x,ast.Constant) and isinstance(x.value,(float,complex)) or isinstance(x,ast.Call) and isinstance(x.func,ast.Name) and x.func.id in {'pow','float','gcd','lcm','complex'}:
                bad.append((p.name,getattr(x,'lineno',0),type(x).__name__))
    assert not bad,bad
    print('exact arithmetic AST gate passed',flush=True)
if __name__=='__main__':
    assert sha256((ROOT.joinpath('FORECAST_PLAN.json')).read_bytes()).hexdigest()==(ROOT.joinpath('FORECAST_COMMITMENTS.txt')).read_text().split()[0]
    hygiene();first_tests();bilateral_test();difference_test();cells_test('--full' in sys.argv)
