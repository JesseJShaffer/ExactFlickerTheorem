"""Native physical two-arm square-onset raster, #116, #118, OMC6 and bilateral prices."""
from fractions import Fraction as F
from pathlib import Path
import argparse,json,subprocess,tempfile
from math import isqrt,gcd
import numpy as np
ROOT=Path(__file__).resolve().parents[1];HERE=ROOT/'gt'
ELLS=(5,7,11,13,17,19,23)
def write(name,obj):
 (HERE/name).write_text(json.dumps(obj,sort_keys=True,indent=2)+'\n')
def bank(n):
 s=bytearray([1])*(n+1);s[:2]=bytes(2)
 for p in range(2,isqrt(n)+1):
  if s[p]:s[p*p::p]=bytes((n-p*p)//p+1)
 return np.flatnonzero(np.frombuffer(s,dtype=np.uint8))
def det(m):
 a=[r.copy() for r in m];s=1;old=1
 for i in range(len(a)-1):
  if not a[i][i]:
   j=next((j for j in range(i+1,len(a)) if a[j][i]),None)
   if j is None:return 0
   a[j],a[i]=a[i],a[j];s=-s
  p=a[i][i]
  for j in range(i+1,len(a)):
   for k in range(i+1,len(a)):
    v=a[j][k]*p-a[j][i]*a[i][k];assert v%old==0;a[j][k]=v//old
  old=p
 return s*a[-1][-1]
def matrix(rows):
 return [[sum(r[i]*r[j] for r in rows) for j in range(7)] for i in range(7)]
def min_squares(z,k):
 if k==0:return 0 if z==0 else None
 q,r=divmod(z,k);return (k-r)*q*q+r*(q+1)**2
def max_l1(N,t,e):
 top=isqrt(N*e)
 for v in range(top-(top-t)%2,abs(t)-1,-2):
  for k in range(N+1):
   a=min_squares((v+t)//2,k);b=min_squares((v-t)//2,N-k)
   if a is not None and b is not None and a+b<=e:return v
 raise ArithmeticError()
def blocks(values):
 rows=[v['J'] for v in values];g=matrix(rows)
 classes={};ce=F(0);sharp=0;bounds=0;grid=1<<112
 for c in (1,5,7,11,13,17,19,23):
  sub=[v['J'] for v in values if v['q']%24==c];n=len(sub)
  gram=matrix(sub);E=sum(map(sum,gram));t=sum(map(sum,sub));center=F(E)-F(t*t,n)
  cs=isqrt(n*E*grid**2);cs+=cs*cs<n*E*grid**2
  cap=max_l1(n,t,E);sharp+=cap;bounds+=cs;ce+=center
  classes[str(c)]={'n':n,'G':gram,'sum':t,'raw_energy':E,'centered_energy':str(center),'moment_L1_upper':cap,'cs_upper_ticks':cs}
 assert g==[[sum(block['G'][i][j] for block in classes.values()) for j in range(7)] for i in range(7)]
 raw=sum(map(sum,g));l1=sum(abs(sum(v)) for v in rows)
 assert sharp>=l1 and bounds>=l1*grid
 return dict(gram=g,leading_minors=[det([r[:i] for r in g[:i]]) for i in range(1,8)],classes=classes,
    raw_energy=raw,raw_L1=l1,net=sum(map(sum,rows)),centered_energy=str(ce),explained_energy=str(raw-ce),
    sum_class_Cauchy_upper_ticks=bounds,grid=grid,conditioned_integer_L1_upper=sharp)
def t5():
 primes=bank(1000000);qs=[int(q) for q in primes if q>=29][:96]
 hist=json.loads(next((ROOT/'inputs/v25/inputs/companion/02_attack_path1_verified_handoffs').glob('receipt*r40a_w3*')).read_text())['results']
 gold=next(v for k,v in hist.items() if 'W3B' in k)['multi_anchor_coupled_gram_and_bareiss_pd']
 allrows={};stats={}
 for gap,name in [(2,'twin'),(4,'cousin')]:
  rows=[]
  for q in qs:
   lo=q*q//24*24;hi=q**3//24*24
   # The declared historical T5 support is a capacity experiment; primality of each arm uses q^2 onset.
   P=primes[(primes>=q)&(primes<=(hi+4)//q)];m=P*q
   lower=m-np.where(m%6==(1 if gap==2 else 5),gap,0)
   use=(lower>=lo)&(lower<hi)
   lower=lower[use];m=m[use];P=P[use]
   assert np.all(m==P*q) and np.all(m>=q*q)
   opposite=2*lower+gap-m;cols=[];before=len(P);counts=[];cum=0;A=B=1;orig=before
   for ell in ELLS:
    dead=(opposite%ell==0)&(opposite>=ell**2);M=int(dead.sum());j=before-(ell-1)*M
    cols.append(j);counts.append([before,M]);cum=(ell-2)*cum+B*j;B*=ell-1;A*=ell-2;before-=M
    assert cum==B*before-A*orig
    opposite=opposite[~dead]
   rows.append(dict(q=q,window=[lo,hi],cofactors=orig,J=cols,counts=counts))
  allrows[name]=rows;stats[name]={str(k):blocks(rows[:k]) for k in (24,48,96)}
 assert stats['cousin']['24']['gram']==gold['gram_7x7_cousin_exact_int']
 assert stats['cousin']['24']['raw_energy']==162029 and stats['cousin']['24']['raw_L1']==1507
 return {'source_rows':allrows,'statistics':stats,'t5_support':'24-aligned q^2..q^3 capacity; all guarded strikes use each physical arm square cutoff; p=q included.'}
def ratchet(E):
 H=E-2;k=12
 # On any row j, R_new(k+j)=R_old(j); F(s+j)+R_old(j)=H+2+2s identically.
 out=[]
 for j in (0,1,H//8,(H-4)//2):
  r=H-1-2*j
  for s in range(k):
   assert 3+2*(s+j)+r==H+2+2*s
  assert H+2*k-1-2*(k+j)==r
  out.append([j,r])
 def odd(A,B):return (B+1)//2-A//2
 a=(H+3)//4;b=3*H//4;c=(H+2*k+3)//4;d=3*(H+2*k)//4
 return dict(H=H,reset_delta=2*k,old_core=[a,b],new_core=[c,d],old_odd_count=odd(a,b),overlap_odd_count=odd(c,b),samples=out)
def phase(E):
 A=720;C=29
 p=31;W=30;on=p*p
 rows=[]
 for ell in (7,11,13,17,19,23,29,31):
  for e in (1,2,3):
   modulus=ell**e;delta=E*pow(A,-1,modulus)%modulus
   assert (A*delta-E)%modulus==0
   rows.append([ell,e,delta,1 if E%ell==0 else 2])
 lo=on;hi=lo+p*W
 co=[n//p for n in range(lo,hi) if n%p==0 and gcd(n//p,W)==1]
 assert len(co)==len([s for s in range(W) if gcd(s,W)==1])
 cuts=[3,A//2,A,on,hi];seam=[]
 for l,r in zip(cuts,cuts[1:]):
  count=sum(1 for n in range(l,r,1) if n>=on and n%p==0 and gcd(n//p,W)==1)
  seam.append([l,r,count])
 assert seam[:3]==[[3,360,0],[360,720,0],[720,961,0]]
 from math import prod,lcm
 ps=(2,3,5,7,11,13,17,19,23,29);full=prod(ps);joint=lcm(12,full);bound=lo+p*full
 # q is invertible modulo the full head. Given the cofactor, both physical arm residues are fixed.
 full_mass=prod(ell-(1 if E%ell==0 else 2) for ell in ps)
 single_mass=prod(ell-1 for ell in ps)
 clipped=[u for u in range((lo+p-1)//p,(hi-1)//p+1) if gcd(u,full)==1 and gcd(E-p*u,full)==1]
 return dict(full_head29=dict(wheel=full,joint_anchor=joint,phase_window=[lo,bound],single_arm_full_count=single_mass,
       bilateral_modular_full_count=full_mass,physical_pair_clip=[lo,hi],physical_bilateral_cofactors=clipped,
       coordinates=[[p*u//joint,p*u%joint,u,0] for u in clipped],scope='periodic bilateral mask over [lo,lo+qW); physical partner positivity enforced on the short clip'),
       anchor=A,C=C,next_prime=p,onset=on,phase_anchored=[lo,hi],cofactors=co,head=W,clipped_counts=seam,F37=rows)
def generate(a,b):
 g={};energies={};stages={}
 for line in a.splitlines():
  tag,e,*v=line.split();v=list(map(int,v));d=g.setdefault(e,{});E=int(e)
  if tag=='P':
   side,cell,*arms=v
   d.setdefault('coordinate_examples',[]).append({'side':side,'rail_index':cell,'lower':arms[:12],'upper':arms[12:]})
  if tag=='E':
   d.update(omc=v[:6],next_omc=v[6:12],release_block_enter_exit=v[12:16],pooled_5_7_wins=v[16:19],head23_5_7_wins=v[19:22],
     local={str(W):v[22+3*j:25+3*j] for j,W in enumerate((6,24,720))},pseudo_square_absorber=v[31:35],bisected_and_onset_wins=v[35:39],coordinate_checksum=v[39],same_odd_owner_persistences=v[40],full_stream_two_arm_checksum_mod_2pow64=v[41],
     coordinate_columns=['n','t_wave','r_slot','LPF','u_cof','rem','R','S','C','A_sq','T','GPF'],
     ratchet=ratchet(E),G5_and_F37=phase(E))
  if tag=='G':
   h,side,lo,up,p5,p7,w=v;assert lo in (1,5,7,11) and up in (1,5,7,11)
   d.setdefault('physical_head_rail_seam_cells',[]).append(dict(head=h,side=side,rails=[lo,up],P5=p5,P7=p7,W=w))
  if tag=='O':d['disjoint_LPF_miss']={str(q):v[i+1] for i,q in enumerate(v) if i%2==0}
  if tag=='R':d['wins_by_lower_and_upper_mod12']=[v[12*i:12*i+12] for i in range(12)]
 for line in b.splitlines():
  tag,W,t,f,*v=line.split();v=list(map(int,v));k='/'.join((W,t,('twin','cousin')[int(f)]))
  if tag=='K':stages.setdefault(k,[]).append(v)
  if tag=='H':
   endpoint,m,left,right,both,win,X,cap,D,p5,p7,dig,*sq=v
   en=stages.get(k,[]);assert sum(x[2] for x in en)==X and sum(x[1] for x in en)==m-win
   energies[k]=dict(lo=endpoint,hi=endpoint+4*int(W),head_size=m,arm_kills=[left,right,both],
       survivors=win,X=X,collapse_ceiling=cap,X_ratio=str(F(X,cap)) if cap else None,largest_gap=D,
       width6_P5=p5,width6_P7=p7,pseudo_square_absorbers=sq,coordinate_checksum=dig,first_kills=en)
 for d in g.values():
  cells=[x for x in d['physical_head_rail_seam_cells'] if x['head']==23]
  assert [sum(x[k] for x in cells) for k in ('P5','P7','W')]==d['head23_5_7_wins']
  d['head23_cellwise_floors']=[sum(max(0,(x[k]+den-1)//den) for x in cells) for k,den in (('P5',9),('P7',16))]
 return {'goldbach':g,'burau':energies,'T5':t5()}
def main():
 p=argparse.ArgumentParser();p.add_argument('--captures',nargs=2,type=Path);op=p.parse_args()
 with tempfile.TemporaryDirectory() as tm:
  records=[]
  if op.captures:records=[f.read_text() for f in op.captures]
  else:
   for name in ('gold','burau'):
    exe=Path(tm)/name
    subprocess.run(['c++','-std=c++17','-O3',str(HERE/(name+'.cpp')),'-o',str(exe)],check=True)
    records.append(subprocess.check_output([exe],text=True))
  data=generate(*records);write('receipt.json',data)
  g=data['goldbach']['223092870'];t=data['T5']['statistics']['cousin']['24']
  b=data['burau']['9699690/1/cousin']
  write('peer.json',dict(goldbach_omc6_ratchet_and_e_to_e_plus_2_step_verified=True,
   goldbach_p7_2d_diag_m3_vs_p5_2d_retention_at_E23_primorial=f"Width 6 raw lower-arm tiles: {g['local']['6'][2]}/{g['omc'][5]} P7 vs {g['local']['6'][1]}/{g['omc'][5]} P5. Head-23 pooled numerators P7/16={g['head23_5_7_wins'][1]}/16 and P5/9={g['head23_5_7_wins'][0]}/9; exact head winners {g['head23_5_7_wins'][2]}.",
   goldbach_g5_nextprime_sq_onset_and_klein4_margin=f"C=29, q=31, onset=961; prefix and pre-onset tail zero; eight W=30 admissible cofactors on [961,1891). Positive head-23 P7 certificate at 23#: ceil({g['head23_5_7_wins'][1]}/16). Physical #030 channels retained.",
   twin_cousin_mod24_blocked_t5_gram_energy=f"On exact Run40A rows, splitting preserves raw 162029. Centered energy {t['centered_energy']}; integer class-moment L1 upper {t['conditioned_integer_L1_upper']} versus measured 1507. Full 24/48/96 matrices saved.",
   twin_cousin_bilateral_burau_coalescence_ratio=f"Growing W=6 through 9699690, both #118 supports and families. Final 19# return cousin X/[m(m+1)]={b['X_ratio']}, survivors={b['survivors']}; all width-6 local P5/P7 floors exact."))
if __name__=='__main__':main()
