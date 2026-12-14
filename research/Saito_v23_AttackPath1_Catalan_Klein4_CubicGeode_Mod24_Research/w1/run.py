"""Seal source bounds, open species, and independently reprice the fixed-GPF F34 rows."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from math import comb,gcd,isqrt
from pathlib import Path
import gzip,json,subprocess,tempfile
from targets import A,TARGETS
HERE=Path(__file__).resolve().parent;ROOT=HERE.parent;SCALE=2**80;ETAS=(Q(1,2),Q(1),Q(2));ETA=Q(2)
RAILS=(1,5,7,11);PAIRS=[f'R{r}_R{s}' for j,r in enumerate(RAILS) for s in RAILS[j:]]
REG={0:'E00_E06_3fact_anchor',6:'E00_E06_3fact_anchor',4:'E04_E10_extremis',10:'E04_E10_extremis',2:'E02_E08_square_group',8:'E02_E08_square_group'}
SEAL='178d6b831d743d2d109f6f201629b5a21d2244f821aaa7a24cac30f2aedabe5e'

def checked_seal():
    raw=(ROOT/'FORECAST_COMMITMENTS.txt').read_bytes();assert sha256(raw).hexdigest()==SEAL
    for line in raw.decode().splitlines():
        h,path=line.split('  ');assert sha256((ROOT/path).read_bytes()).hexdigest()==h

def iff(a,b):return a[0]<=b[1] and b[0]<=a[1]
def ticks(q,digits,upper=False):
    n=-(-q*10**digits//1) if upper else q*10**digits//1
    return ('-' if n<0 else '')+str(abs(n)//10**digits)+'.'+str(abs(n)%10**digits).zfill(digits)
def fmt(s,d=10):return [ticks(s[0],d),ticks(s[1],d,True)]
def sformat(s,d=10):return '['+', '.join(fmt(s,d))+']'
def ratio(u,d):assert d[0]>0;return u[0]/d[1],u[1]/d[0]
def maximum(bounds):return tuple(max(b[i] for b in bounds) for i in range(2))
def carrier(n,a,d):
    t,r=divmod(n,a);u,v=divmod(n,d)
    assert a>0 and d>0 and 0<=r<a and 0<=v<d and t*a+r==u*d+v==n
    return dict(physical_n=n,A=a,t_wave=t,r_slot=r,test_prime=d,u_cof=u,rem=v,within_square_cutoff=d*d<=n,proper_source_hit=d*d<=n and v==0)

def decode(blobs):
    stages={};atoms={};joint={};head={};triples={}
    for stage,raw in blobs.items():
        for line in raw.decode().splitlines():
            k,*strs=line.split();x=list(map(int,strs));E=x[0]
            if k=="triple":triples[E]=x[1];continue
            A0=x[1];assert A0==A(E) and A0%4==0
            if k=='atom':
                _,_,pid,p,q,t=x;assert E-p==q*t and q<t and PAIRS[pid]=='_'.join('R'+str(z) for z in sorted((q%12,t%12)))
                lower=carrier(p,A0,3);upper=carrier(E-p,A0,q);same=carrier(p,A0,q)
                assert lower['within_square_cutoff'] and not lower['proper_source_hit'] and upper['proper_source_hit'] and upper['u_cof']==t
                atoms.setdefault(E,[]).append(dict(lower_arm=lower,reflected_arm=upper,lower_arm_at_same_owner=same,pair=PAIRS[pid],p=p,reflected=E-p,LPF=q,GPF=t,lower_t_r=list(divmod(p,A0)),reflected_t_r=list(divmod(E-p,A0)),owner_u_rem=list(divmod(E-p,q)),R=q*t,S=1,C=1));continue
            if k=='pairatom':
                _,_,p,q,t,u,v=x;assert E-p==q*t and E+2-p==u*v and len({q,t,u,v})==4
                joint[E]=dict(p=p,lower_arm=carrier(p,A0,3),reflected_arm_E=carrier(E-p,A0,q),reflected_arm_E_plus_2=carrier(E+2-p,A0,u),owner_pairs=[[q,t],[u,v]],shared_sources=0);continue
            _,_,y,z,ch,*numbers=x;assert len(numbers)==3*28
            if k!='adjcap':head[E]=y
            stages[k,E,z,ch]=[numbers[j:j+3] for j in range(0,len(numbers),3)]
    return stages,head,atoms,joint,triples

def small_reference(E,A0,y):
    def prime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
    ps=[p for p in range(3,E//2+1,2) if prime(p)];answer=[]
    for z in (0,1):
        d=m=Q(0);cnt=0
        for p in ps:
            if int(p>=A0)!=z:continue
            n=E-p
            if any(n%j==0 and prime(j) for j in range(2,y+1)):continue
            w=(ETA if p%4==1 else 1/ETA)/(p*p);d+=w
            if any(n%j==0 and prime(j) and prime(n//j) and j<n//j for j in range(2,isqrt(n)+1)):m+=w;cnt+=1
        answer.append((m/d,cnt))
    return answer

def analyze(blobs):
    v,ys,atoms,joint,triples=decode(blobs);rows={};hist=Counter();summ={r:[] for r in REG.values()};capSumm={r:[] for r in REG.values()};paired=[];wsum=[Q(0),Q(0)];p5sum=[Q(0),Q(0)];rawA=[[],[]];catalog=0;strongPassing=0
    for E in TARGETS:
        anchor=A(E);y=ys[E];assert y**4>E and (2*y)**2<E//2
        for z in (0,1):
            for ch in (0,1):
                src,obs,ind,geo=[v[k,E,z,ch] for k in ('cap','truth','fixed','moment')];assert src[0]==obs[0] and obs[8][0]==sum(x[0] for x in obs[10:20]) and obs[0][0]==sum(obs[i][0] for i in (7,8,9,20))
                assert src[2][0]>=src[3][0]>=src[7][0]>=obs[8][0] and src[4][0]<=obs[9][0]+obs[20][0]
                assert src[7][0]==obs[8][0]+obs[2][0] and src[3][0]==obs[8][0]+obs[3][0]
                assert src[7][1]==obs[8][1]+obs[2][1] and src[3][1]==obs[8][1]+obs[3][1]
                assert all(ind[10+j]==obs[10+j] for j in range(10)) and sum(src[10+j][0] for j in range(10))==src[3][0]
                assert geo[5][0]+geo[21][0]==9*obs[7][0]
                assert geo[5][1]+geo[21][1]<=9*obs[7][2] and 9*obs[7][1]<=geo[5][2]+geo[21][2]
        def count(k,j,Z):return sum(v[k,E,z,ch][j][0] for z in Z for ch in (0,1))
        def mass(k,j,Z,eta):return tuple(sum((eta if ch==0 else 1/eta)*v[k,E,z,ch][j][ix] for z in Z for ch in (0,1))/SCALE for ix in (1,2))
        def metric(Z,eta):
            D=mass('cap',0,Z,eta);exact=mass('truth',8,Z,eta);W=mass('truth',7,Z,eta);base=mass('cap',2,Z,eta);improved=mass('cap',3,Z,eta);binary=mass('cap',7,Z,eta);H=mass('cap',4,Z,eta);biv=tuple(t/9 for t in mass('moment',5,Z,eta));res=mass('moment',21,Z,eta)
            eu=ratio(exact,D);raw=ratio(improved,D);fold=ratio(binary,D)
            # Both inputs are same-measure upper bounds; subtract G2 and independent certified non-P2 mass.
            cut=(D[0]-biv[1]-H[1],D[1]-biv[0]-H[0]);best=tuple(min(binary[i],cut[i]) for i in (0,1));bc=ratio(best,D);assert eu[0]<=bc[1]
            return eu,bc,raw,biv,W,dict(D_weight=fmt(D,18),P2_exact=fmt(eu),single_head_incidence_cap=fmt(ratio(base,D)),double_head_incidence_cap=fmt(raw),one_charge_per_source_cap=fmt(fold),G2_and_higher_only_cap=fmt(ratio(cut,D)),combined_finite_cap=fmt(bc),G2_weighted_survival_pct=fmt(tuple(z*100 for z in ratio(biv,W))),weighted_G2_remainder=fmt(res,18),higher_obstruction_certificate=fmt(ratio(H,D)),goldbach_share=fmt(ratio(W,D)),retained_nonP2_union_excess=fmt((fold[0]-eu[1],fold[1]-eu[0])))
        m={};ncounts={}
        for name,Z in [('prefix',[0]),('positive_tail',[1]),('full',[0,1])]:
            m[name]={str(e):metric(Z,e)[5] for e in ETAS}
            ncounts[name]={key:count(k,i,Z) for key,k,i in [('N_y','cap',0),('prime_pair','truth',7),('pure_P2','truth',8),('SQ-A','truth',20),('Omega_ge3','truth',9),('lower_p_le5','cap',1),('F34_all_unfiltered_lower_partner','fixed',9),('2D_rough_support','moment',6),('G2_joint_rank_2_2','moment',21),('retained_Omega3_unique','truth',2),('retained_Omega3_owner_incidences','truth',3)]}
        eu,bc,raw,biv,W,_=metric([1],ETA);summ[REG[E%12]].append(eu);capSumm[REG[E%12]].append(bc);rawA[0].append(raw);rawA[1].append(bc);strongPassing+=bc[1]<1
        for i in (0,1):wsum[i]+=W[i];p5sum[i]+=biv[i]
        perrail={};
        for j,r in enumerate(PAIRS):
            num=count('truth',10+j,[1]);hist[r]+=num;perrail[r]={'tail_count':num,'owner_candidate_incidences':count('cap',10+j,[1]),'tail_chiral_weight':fmt(mass('truth',10+j,[1],ETA),18)}
        step=None
        if E+2 in TARGETS:
            assert all(v['adjcap',E,z,ch][22]==v['truth',E,z,ch][22] for z in (0,1) for ch in (0,1))
            D=mass('adjcap',22,[1],ETA);J=mass('truth',25,[1],ETA);C=mass('adjcap',25,[1],ETA);cj=ratio(C,D) if D[0] else None
            if cj is not None:paired.append(cj)
            else:assert not J[1] and not C[1]
            assert count('adjcap',25,[1])>=count('truth',25,[1]);a=count('truth',23,[1]);b=count('truth',24,[1]);both=count('truth',25,[1]);assert a+b-both==count('truth',27,[1])
            step=dict(next_E=E+2,joint_supply_count=count('truth',22,[1]),first_P2=a,second_P2=b,simultaneous_P2=both,either_P2=count('truth',27,[1]),both_goldbach=count('truth',26,[1]),distinct_owner_example=joint.get(E),zero_common_odd_owners=True,weighted_simultaneous_ratio=fmt(ratio(J,D)) if cj is not None else None,weighted_source_only_coupled_cap=fmt(cj) if cj is not None else None,empty_joint_reason='zero common lower-prime tail supply' if cj is None else None,coupled_candidate_count=count('adjcap',25,[1]))
        if E<=730:
            ref=small_reference(E,anchor,y)
            for z in (0,1):
                q,c=ref[z];bds=metric([z],ETA)[0];assert bds[0]<=q<=bds[1] and c==count('truth',8,[z]);
            sanity=[str(q) for q,c in ref]
        else:sanity=None
        actualA=next(group for group in reversed((720,30030,510510,518400,9699690,10000000,8*9699690)) if group<=E and E-group<=10)
        targetA=(actualA if actualA not in (10000000,8*9699690) else 9699690);aligned=targetA*4//gcd(targetA,4)
        Dfull=mass('cap',0,[0,1],ETA);Dtail=mass('cap',0,[1],ETA)
        allowed=[r for r in RAILS if (E-r)%12 in RAILS]
        even_window=E//2;absolute=Q(0);coef=Q(0)
        for residue in allowed:
            first=anchor+residue;last=even_window-(even_window-residue)%12
            if first>last:continue
            t=ETA if residue%4==1 else 1/ETA;coef+=t/12
            absolute+=t*(Q(1,first-6)-Q(1,last+6))/12
        assert Dtail[0]<=absolute
        envelope=dict(allowed_lower_source_rails=allowed,support_only_absolute_envelope_exact=str(absolute),
            normalized_by_observed_source_supply=fmt(ratio((absolute,absolute),Dtail)),leading_absolute_mass_coefficient=str(coef))
        rows[str(E)]=dict(analytic_12_step_envelope=envelope,y=y,cofactor_head=2*y,nested_A=anchor,nominal_anchor=targetA,nominal_aligned_A=aligned,nominal_tail_possible_by_geometry=2*aligned<=E,per_rail=perrail,regions=m,counts=ncounts,A_tail_fraction_of_full=fmt(ratio(Dtail,Dfull)),exact_small_Fraction_P2_ratio_at_eta2_prefix_tail=sanity,zero_persistence=step,physical_source_witnesses=atoms.get(E,[]))
    # A ratio of positive chiral masses is a barycentric combination of its two
    # one-chirality ratios. Thus the following finite bound is valid for EVERY positive eta.
    endpoints=[]
    for E in TARGETS:
        for ch in (0,1):
            d=v['cap',E,1,ch][0];c=v['cap',E,1,ch][3];b=v['cap',E,1,ch][7];h=v['cap',E,1,ch][4];g=v['moment',E,1,ch][5];truth=v['truth',E,1,ch][8]
            if not d[0]:assert c[0]==b[0]==truth[0]==0;continue
            def rr(x):return ratio((Q(x[1]),Q(x[2])),(Q(d[1]),Q(d[2])))
            upper=(min(Q(b[1]),Q(d[1])-Q(g[2],9)-h[2]),min(Q(b[2]),Q(d[2])-Q(g[1],9)-h[1]))
            endpoints.append((E,ch,rr(c),rr(truth),ratio(upper,(Q(d[1]),Q(d[2])))))
    all_eta={label:{'bound':fmt(maximum([r[i] for r in endpoints])),'extremizing_E_and_chi4':[max(endpoints,key=lambda r:r[i][1])[0],1 if max(endpoints,key=lambda r:r[i][1])[1]==0 else -1]} for i,label in ((2,'double_head_incidence'),(3,'measured_P2'),(4,'combined_cap'))}
    parity_counts={720:(57,39,16),722:(23,14,8),724:(24,15,9),30030:(1635,905,686),510510:(19529,9493,None),518400:(12786,6301,None)}
    for E,(n,w,pure) in parity_counts.items():
        row=rows[str(E)]['counts']['full'];assert(row['N_y'],row['prime_pair'])==(n,w)
        if pure is not None:assert row['pure_P2']==pure,(E,pure,row['pure_P2'])
    pct=tuple(100*z for z in ratio(p5sum,wsum));rown={r:{'max_exact_p2_catalan_ratio':sformat(maximum(summ[r])),'max_symbolic_catalan_cap':sformat(maximum(capSumm[r]))} for r in sorted(summ)}
    shared=dict(targets_evaluated=list(map(str,TARGETS)),anchored_bisection_before_catalan=True,wave0_catalan_trap_avoided=True,exact_catalan_p2_weight_ratios_by_regime=rown,klein4_rail_pair_p2_breakdown={p:str(hist[p]) for p in PAIRS},e_to_e_plus_2_zero_persistence_coupled_cap=sformat(maximum(paired)),p5_2d_diag_m2_uses_g5_bonf_not_g5=True,p5_2d_diag_m2_goldbach_survival_pct=sformat(pct),beats_flat_f34_ln3_constant=False,breaks_unity_below_1_0='finite_positive_tails_all_targets; uniform_asymptotic_open',w1_guards=['R40A-GUARD-W1: A finite bound below one does not establish a uniform Catalan-weighted improvement to the flat F34 coefficient.','Primary eta=2 and physical tail A<=p<=floor(E/2); no peer normalization supplied.','Cumulative Klein-4 breakdown counts distinct physical pure-P2 rows once per target, restricted to the positive tail.'])
    results=dict(evidence_class='EXACT_SOURCE_SUPPORT_CAP_AND_POST_OPENING_WEIGHTED_CENSUS',prospective_input_labels=0,trials=len(rows),unit_crossing_finite_targets=strongPassing,primary_eta='2',eta_sensitivity=['1/2','1','2'],scale=2**80,finite_max_double_head_incidence_ratio=fmt(maximum(rawA[0])),finite_max_combined_cap_ratio=fmt(maximum(rawA[1])),finite_G2_weighted_pct=fmt(pct),uniform_over_positive_eta_on_tested_tails=all_eta,common_E_E2_E4_rough_supply=dict(triples_checked=len(triples),total_common_supply=0,lower_odd_prime_checks_by_start=triples),source_hashes={s:sha256(b).hexdigest() for s,b in blobs.items()},rows=rows)
    return shared,results

def write_json(path,data):path.write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
def anchor_metrics(sweep):
    data={};E=8*9699690
    for stage,raw in sweep.items():
        for line in raw.splitlines():
            parts=line.split()
            if parts[0].decode()!=stage:continue
            e,a,y,z,ch,*x=map(int,parts[1:]);assert e==E
            data[stage,a,z,ch]=[x[j:j+3] for j in range(0,len(x),3)]
    out={}
    for a in (720,60060,1021020,518400,19399380):
        def mass(k,f,z):return tuple(sum((ETA if ch==0 else 1/ETA)*data[k,a,z,ch][f][i] for ch in (0,1))/SCALE for i in (1,2))
        d=mass('cap',0,1);p=mass('cap',0,0);ex=mass('truth',8,1);ca=mass('cap',7,1);g=tuple(x/9 for x in mass('moment',5,1));h=mass('cap',4,1)
        bound=(min(ca[0],d[0]-g[1]-h[1]),min(ca[1],d[1]-g[0]-h[0]));assert ex[0]<=bound[1]
        out[str(a)]=dict(E=E,prefix_Catalan_mass=fmt(p,18),positive_tail_Catalan_mass=fmt(d,18),tail_prime_supply=sum(data['cap',a,1,ch][0][0] for ch in (0,1)),physical_tail_P2_ratio=fmt(ratio(ex,d)),tail_symbolic_cap=fmt(ratio(bound,d)),complete_positive_waves_and_final_clip=list(divmod(E//2+1-a,a)))
    return out

def main():
    checked_seal();blobs={};sweep={}
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'gold';subprocess.run(['g++','-std=c++17','-O3',str(HERE/'kernel.cpp'),'-o',str(exe)],check=True)
        args=[str(s) for E in TARGETS for s in (E,A(E))];anc=[str(x) for a in (720,60060,1021020,518400,19399380) for x in (8*9699690,a)]
        for stage in ('cap','moment','truth','fixed'):
            blobs[stage]=subprocess.check_output([exe,stage,*args]);
            if stage!='fixed':sweep[stage]=subprocess.check_output([exe,stage,*anc]);
            if stage=='moment':(HERE/'PREOPEN_CAP_SHA256.txt').write_text(''.join(sha256(b).hexdigest()+'  '+label+s+'_stdout\n' for label,sections in (('targets_',blobs),('anchor_',sweep)) for s,b in sections.items()))
    s,r=analyze(blobs);r['common_target_aligned_anchor_sensitivity']=anchor_metrics(sweep);write_json(HERE/'shared.json',s);write_json(HERE/'RESULTS.json',r)
    with (HERE/'weighted_integer_tables.txt.gz').open('wb') as f,gzip.GzipFile(filename='',mode='wb',fileobj=f,mtime=0) as z:
        z.write(b'PRIMARY TARGETS\n'+b''.join(blobs.values())+b'COMMON TARGET ANCHOR SENSITIVITY\n'+b''.join(sweep.values()))
    print(f'W1 {len(TARGETS)} even targets. Source-only commitments, all fixed-GPF repricings and (2,2) correction checks passed.')
if __name__=='__main__':main()
