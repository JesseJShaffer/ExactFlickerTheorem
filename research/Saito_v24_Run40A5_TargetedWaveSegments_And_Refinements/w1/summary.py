"""Collect integer ledgers; no arithmetic in displays is used as a decision."""
from fractions import Fraction
import gzip,hashlib,json,struct,sys
from pathlib import Path
import numpy as np

NAMES=['shell','pronic_2isqrt','pronic_4isqrt','left_4isqrt','left_equal_length','prim_first','prim_best','sub_first','sub_best','aligned_2isqrt','aligned_log','aligned_halfW']
TIERS=np.array([1,2,6,30,210,2310,30030,510510])
HEAD=np.array([1,2,3,5,7,11,13,17])
NMAX=1000000
def ratio(a,b):return str(Fraction(int(a),int(b))) if b else 'undefined'
def primeflags(N):
 b=np.ones(N+1,'u1');b[:2]=0
 from math import isqrt
 for q in range(2,isqrt(N)+1):
  if b[q]:b[q*q::q]=0
 return b
def pieces(n,f,k,w,j,h):
 b=n*n+1;e=(n+1)*(n+1);mid=n*(n+1)
 sr=j
 if f==0:return b,e
 if f in (1,2):
  t=(2 if f==1 else 4)*sr
  return np.maximum(b,mid-t),np.minimum(e,mid+t+1)
 if f in (3,4):
  le=4*sr if f==3 else np.minimum(e,mid+2*sr+1)-np.maximum(b,mid-2*sr)
  return b,np.minimum(e,b+le)
 if 5<=f<=8:
  a=((b+w-1)//w+k)*w
  return a,a+w
 c=mid//w*w; c=c+w*(mid-c>c+w-mid)
 t=2*sr if f==9 else h if f==10 else w//2
 return np.maximum(b,c-t),np.minimum(e,c+t+1)
def pfx(t,ps):
 keep=np.ones(t,'i4')
 for p in ps:
  if t%p==0:keep[::p]=0
 return np.concatenate(([0],keep.cumsum()))
def capacity(a,b,w,tab):
 ret=np.zeros(len(w),dtype='i8')
 for t in TIERS:
  ix=w==t;t=int(t);m=tab[t];c=int(m[-1]);x=a[ix];y=b[ix]
  ret[ix]=(y//t-x//t)*c+m[y%t]-m[x%t]
 return ret
def histbin(n,counts):
 bounds=[2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1000001]
 return [dict(lo=a,hi=b-1,min=int(counts[a-2:b-2].min()),sum=int(counts[a-2:b-2].sum()),misses=int((counts[a-2:b-2]==0).sum())) for a,b in zip(bounds,bounds[1:])]
def cmp_summary(a,b,cond):
 return {'positive':int((a[cond]>b[cond]).sum()),'total':int(cond.sum())}
def deep_summary(d):
 descriptions=['N','family','offset_start_from_N2_plus_1','offset_stop_exclusive','head','P','Phi','medium_survivors','single_disjoint','single_bank','single_all_incident_on_remaining','Phi_also_coprime_to_pronic_center']+[f'B_{i}' for i in range(9)]+[f'G5_lower_{i}' for i in ['pooled','24','64','210','2310','W']]+[f'G7_lower_{i}' for i in ['pooled','24','64','210','2310','W']]+['masked64_debit','maskedW_debit','nonzero_remainder_fibers64','nonzero_remainder_fibersW']
 rows=np.fromfile(d,dtype='<u4').reshape(-1,len(descriptions)).astype('i8')
 names={v:k for k,v in enumerate(descriptions)};a=lambda k:rows[:,names[k]]
 assert np.all(a('Phi')==sum(a(f'B_{i}') for i in range(9)))
 assert np.all(a('P')==a('medium_survivors')-a('single_disjoint'))
 assert np.all(a('B_0')==a('medium_survivors'))
 fixed={}
 for i,nam in enumerate(NAMES):
  cond=a('family')==i
  fixed[nam]={'rows':int(cond.sum()),'rank_max':max(j for j in range(9) if a(f'B_{j}')[cond].any()),'total_B0_to_B8':[int(a(f'B_{j}')[cond].sum()) for j in range(9)],
     'G5_24_improvement_sum':int((a('G5_lower_24')-a('G5_lower_pooled'))[cond].sum()),'G7_24_improvement_sum':int((a('G7_lower_24')-a('G7_lower_pooled'))[cond].sum()),
     'masked64_excess':int((a('masked64_debit')-a('Phi')+a('B_0'))[cond].sum()),'maskedW_excess':int((a('maskedW_debit')-a('Phi')+a('B_0'))[cond].sum())}
 return {'binary_columns':descriptions,'sample_shell_count':len(rows)//12,'exact_physical_scopes':fixed,'N1000000_rows':rows[rows[:,0]==1000000].tolist()}
def pack(path,target,reorder=False):
 raw=Path(path).read_bytes()
 with target.open('wb') as f,gzip.GzipFile(filename='',mode='wb',fileobj=f,mtime=0,compresslevel=4) as g:g.write(raw)
def emit(p,obj):p.write_text(json.dumps(obj,sort_keys=True,indent=2)+'\n')
def collect(base,work,cp):
 from math import isqrt
 n=np.arange(2,NMAX+1,dtype='i8');h=np.fromfile(work/'widths',dtype='<u2').astype('i8')[2:]
 pix=primeflags(2*NMAX+1);pis=pix.cumsum(dtype='i8');idx=np.searchsorted(TIERS,n,side='right')-1
 pri=TIERS[idx];sub=TIERS[idx-1];sqrt=np.repeat(np.arange(1001),2*np.arange(1001)+1)[2:NMAX+1]
 tab={int(w):pfx(int(w),list(HEAD[1:])) for w in TIERS}
 # Omega-prefix(x) = sum_{p<=x} floor(x/p); multiplicities never appear here.
 om=np.zeros(2*NMAX+2,'u1')
 for p in np.flatnonzero(pix):om[p::p]+=1
 oc=om.cumsum(dtype='i8')
 physical=np.memmap(work/'physical',mode='r',dtype='<u4',shape=(len(n),3,12))
 fore=np.memmap(work/'forecast',mode='r',dtype='<u4',shape=(len(n),12,4))
 assert int(physical[:-1,0,0].sum())+2==cp[0] and int(physical[:,0,0].sum())+2==cp[1]
 summary={}
 min_info=lambda v,lo:{'count':int(v[lo-2:].min()),'first_N':int(v[lo-2:].argmin()+lo)}
 for f,name in enumerate(NAMES):
  p,r,k=[physical[:,i,f].astype('i8') for i in range(3)]
  w=sub if f in (7,8) else pri
  head=HEAD[idx-(1 if f in (7,8) else 0)]
  a,b=pieces(n,f,k,w,sqrt,h);L=b-a
  phi=capacity(a,b,w,tab);sing=pis[n]-pis[np.minimum(n,np.maximum(head,L))]
  assert np.all((p<=r)&(r<=phi)&(r-p<=sing))
  # exact sum ceil(L/p) for head < p <= min(L,N), using distinct-prime prefix.
  mx=np.minimum(L,n);lc=L-1
  naive=pis[mx]-pis[head]+oc[lc]-(pis[lc]-pis[np.minimum(lc,mx)])
  for small in HEAD[1:]:naive-=(head>=small)*(lc//small)
  assert np.all(naive>=phi-r)
  rb,cut,ub,ordpre=[fore[:,f,i].astype('i8') for i in range(4)]
  af,bf=pieces(n,f,ordpre,w,sqrt,h);phif=capacity(af,bf,w,tab)
  assert np.all(rb<=phif) and np.all((pis[n]>pis[cut]) | (n==2))
  forecast=rb-ub
  assert np.all(forecast<=p)
  # Detached source cap on the same physical segment when retrospective optimum differs.
  sf=r-sing;live=sing>0
  stored={'physical_prime_min_suffix':{str(lo):min_info(p,lo) for lo in [2,500,10000,100000]},
    'physical_misses':[int(x) for x in n[p==0]],'bands':histbin(n,p),'oracle_survivor_thresholds':{str(m):int((p>=m).sum()) for m in [1,2,3,5]},
    'postopening_L2_L3_owner_counts':{'total_phi':int(phi.sum()),'total_medium_first_owner':int((phi-r).sum()),'total_single_first_owner':int((r-p).sum()),'actual_prime_sum':int(p.sum())},
    'unseen_strict_source_bound':{'scopes':{str(lo):{'at_least_'+str(m):int(np.count_nonzero((forecast[lo-2:]>=m) & (pis[n[lo-2:]]>pis[cut[lo-2:]]))) for m in [1,2,3,5]} for lo in [2,500,10000,100000]},
     'min_signed_floor':int(forecast.min()),'max_signed_floor':int(forecast.max()),'first_strict_N':int(n[np.nonzero((forecast>0)&(pis[n]>pis[cut]))[0][0]]) if (forecast>0).any() else None,
     'strict_with_at_least_100_unseen_primes':int(np.count_nonzero((forecast>0)&(pis[n]-pis[cut]>=100))),
     'smallest_fraction_unseen_test':'requires at least one unpriced prime; N=2 at head 2 has vacuous unseen bank and is excluded from strict counts'},
    'pure_capacity_plus_unlocated_ceiling':{'strict_positive':int(np.count_nonzero(phi>naive+sing)),'N_ge_500':int(np.count_nonzero((n>=500)&(phi>naive+sing)))},
    'exact_medium_single_bank_on_oracle_segment':{'strict_with_nonempty_tail':int(np.count_nonzero(live&(sf>0))),'no_unseen_prime':int(np.count_nonzero(~live))},
    'N1000000':{'P':int(p[-1]),'Phi':int(phi[-1]),'D_med':int(phi[-1]-r[-1]),'D_single':int(r[-1]-p[-1]),'single_bank':int(sing[-1]),'naive_medium':int(naive[-1]),'L':int(L[-1]),
      'oracle_ratio':ratio(phi[-1]-p[-1],phi[-1]),'naive_budget_ratio':ratio(naive[-1]+sing[-1],phi[-1]),'source_ratio':ratio(phif[-1]-rb[-1]+ub[-1],phif[-1]),'prospective_budget_signed_lower':int(forecast[-1]),
      'prospective_wave_ordinal':int(ordpre[-1]),'best_or_first_wave_ordinal':int(k[-1])},
    'source_lower_bound_best_example':None}
  if (forecast>0).any():
   i=int(forecast.argmax());stored['source_lower_bound_best_example']={'N':i+2,'width':int(bf[i]-af[i]),'start':int(af[i]),'stop_exclusive':int(bf[i]),
    'source_rough_capacity':int(rb[i]),'remaining_source_budget':int(ub[i]),'unpriced_primes':int(pis[n[i]]-pis[cut[i]]),'cutoff':int(cut[i]),'certified_multiple':int(forecast[i])}
  summary[name]=stored
 more=deep_summary(work/'deep')
 widths={f'source_{i}':x['N1000000']['source_ratio'] for i,x in summary.items()}
 out={'ordinary_segments':summary,'family_order':NAMES,'combinatorial_primecount':cp,'physical_raw_format':'from N=2, each row is [12 counts, 12 medium survivors, 12 ordinals]; uint32 little endian',
 'source_only_format':'from N=2, each row is 12 x [rough count, prefix cutoff, remaining ceiling, ordinal] uint32 little endian','deep':more,
 'source_only_numeric_sha256':hashlib.sha256((work/'forecast').read_bytes()).hexdigest(),'joint_status':'finite scope; exact partial-bank source masks and unpriced tail budget are computed without target labels',
 'standalone_geometry_checksums':{'halfwidth':hashlib.sha256((work/'widths').read_bytes()).hexdigest()}}
 emit(base/'ORDINARY.json',out);return out
