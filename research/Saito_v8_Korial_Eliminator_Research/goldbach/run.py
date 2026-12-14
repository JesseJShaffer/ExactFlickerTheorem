"""Peeled G1 frames, integer receiver and independent full-cycle checks."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
import gzip
import hashlib
import json
from math import isqrt
from pathlib import Path
import subprocess
import tempfile
HERE=Path(__file__).resolve().parent
E0=42*9699690
Z=isqrt(E0)
GLO,GHI=64*Z,128*Z
NAMES={
 'F':'ny witness unbalanced all_peak',
 'J':'CC CP PC PP exited entered',
 'O':'raw_lower_q raw_upper_q raw_both owner_lower_q owner_upper_q owner_both lower_prime_raw_upper_q lower_prime_owned_upper_q peak_raw peak_discarded peak_owned peak_semiprime peak_earlier_factor peak_owned_composite_cofactor',
 'H':'old_peak_to_PA old_peak_to_composite_admitted old_peak_to_unadmitted new_peak_on_shared_previous old_peak_to_new_peak new_peak_from_old_peak',
 'G':'q low_inclusive high_exclusive Vgeo Wgeo Sgeo allpeakgeo',
 'D':'owned_lower_p owned_lower_q owned_upper_p owned_upper_q both_pp both_pq both_qp both_qq raw_peak_lowerprime_p raw_peak_lowerprime_q discarded_p discarded_q peak_p peak_q',
 'R':'L0U0 L1U0 L0U1 L1U1distinct unused unused unused L1U1same U_hit_chi_plus U_hit_chi_minus'}
def prime(n):
    return n>=2 and all(n%p for p in range(2,isqrt(n)+1))
def sumrows(rows,n):
    s=[0]*n
    for v in rows:
        for j,x in enumerate(v):s[j]+=x
    return s
def variance(values):
    if not values:return None
    n=len(values);return str(F(n*sum(x*x for x in values)-sum(values)**2,n*n))
def count(lo,hi,lane):
    residue=1+2*lane
    return max(0,(hi-residue)//4-(lo-1-residue)//4)
def pulse(q,v):
    return q*(v%q==0)-1
@lru_cache(None)
def raw_pair(p,q,E,l):
    r=1+2*l
    out=[0]
    for j in range(p*q):
        a=r+4*j
        out.append(out[-1]+pulse(p,a)*pulse(p,E-a)*pulse(q,a)*pulse(q,E-a))
    return out
def window_pair(p,q,E,L,U,l):
    v=raw_pair(p,q,E,l);period=len(v)-1;residue=1+2*l
    def pref(b):
        n=(b-residue)//4+1
        c,r=divmod(n,period)
        return c*v[-1]+v[r]
    return pref(U)-pref(L-1)
def check_cycle(q,E):
    sums=[sum(pulse(q,30030*s+r)*pulse(q,E-30030*s-r) for s in range(q))
            for r in (0,1,37,30029)]
    predicted=q*(q-1) if E%q==0 else -q
    assert all(x==predicted for x in sums)
    return predicted
def build(lines):
    tables={c:[] for c in ('P','F','J','O','H','D','G','R','A')}
    by={c:{} for c in tables}
    for line in lines.splitlines():
        tag,*ss=line.split();v=list(map(int,ss))
        ix=1 if tag=='P' else 2 if tag=='A' else 3 if tag=='R' else 5 if tag=='G' else 4
        key=tuple(v[:ix]);assert key not in by[tag]
        by[tag][key]=v[ix:];tables[tag].append(v)
    band=[p for p in range(150,299) if prime(p)]
    qs=[v[2] for v in tables['P'][:len(band)]]
    assert qs==band and len(qs)==27
    frames=[];singles=[];pairs=[];top=None;worst=None;smallest=None;zero=0
    peak=rawmask=discard=early=owner_comp=0
    between=[];first=Z+1
    for key,A,p,q,period in tables['P']:
        K=period//A
        pe=[p] if q==1 else [p,q]
        assert K==p*q
        out={'index':key,'factors':pe,'period':period,'frames':[],'transitions':[]}
        history=[]
        for i in range(6):
            E=E0+2*i;last=E//2
            tiles=range(first//period,last//period+1)
            width=lambda t:max(0,min(last+1,(t+1)*period)-max(first,t*period))
            full=[t for t in tiles if width(t)==period]
            assert len(full)>=3
            fr={'E':E,'pair_mod12':('00/06','02/08','04/10')[(E%6)//2],
                'full_tiles':len(full),'partial_tiles':len(tiles)-len(full),
                'upper_chi4_for_lower_plus_minus':[1 if (E-r)%4==1 else -1 for r in (1,3)]}
            totals=sumrows((by['F'][key,t,i,l] for t in tiles for l in (0,1)),4)
            if key==0:frames.append(totals)
            else:assert totals==frames[i]
            fr['all_odd_lower_input']=sum(count(first,last,l) for l in (0,1))
            units=[sumrows((by['F'][key,t,i,l] for l in (0,1)),4) for t in full]
            var={j:variance([u[ix] for u in units]) for ix,j in enumerate(('N_y','PA','S_unbal','all_peak'))}
            var['PA_rate']=variance([F(u[1],u[0]) for u in units])
            var['S_unbal_rate']=variance([F(u[2],u[0]) for u in units])
            fr['population_variance_full_equal_tiles']=var
            for t in tiles:
                r=sumrows((by['F'][key,t,i,l] for l in (0,1)),4)
                for label,u in [('joined',r),('W+',by['F'][key,t,i,0]),('W-',by['F'][key,t,i,1])]:
                    if not u[0]:zero+=1;continue
                    value=F(u[2],u[0])
                    if worst is None or value>worst[0]:worst=(value,key,t,i,label,u[2],u[0])
                    slack=2*u[0]-3*u[2]
                    if smallest is None or slack<smallest[0]:smallest=(slack,key,t,i,label,u[2],u[0])
            whole_raw=0;whole_gate=0;selgate=0;geom={};fullmask=[]
            for b in pe:
                us=[];gs=[];win=[];ss=[];nv=[]
                for t in full:
                    v=sumrows((by['G'][key,t,i,l,b][2:] for l in (0,1)),4)
                    peak_t=(sum(by['O'][key,t,i,l][11] for l in (0,1)) if len(pe)==1
                            else sum(by['D'][key,t,i,l][12+pe.index(b)] for l in (0,1)))
                    if v[0]:
                        us.append(peak_t);gs.append(v[1]);win.append(F(v[1],v[0]))
                        ss.append(F(peak_t,v[0]));nv.append(v[0]);assert 3*peak_t<2*v[0]
                    else:assert peak_t==0
                geom[str(b)]={'nonempty_full_geometry':len(gs),'var_peak':variance(us),'var_PA_colocated':variance(gs),
                    'var_N_y_colocated':variance(nv),'var_peak_over_N_y':variance(ss),'var_PA_over_N_y':variance(win)}
            fr['cofactor_clipped_variance']=geom
            if len(pe)==1:
                raw_ref=check_cycle(p,E)
                rr=by['R'][key,i,1];rc=rr[:8];assert sum(rc)==A//2
                g_hist=defaultdict(int)
                for state,n in enumerate(rc):
                    host=bool(state&1);guest=bool(state&2);same=bool(state&4)
                    if n:g_hist[p-p*(host+guest)+p*p*same]+=n
                fr['unrestricted_per_odd_slot_cycle']=raw_ref
                fr['first_full_T_filtered_per_slot_hist']={str(x):y for x,y in sorted(g_hist.items())}
                for t in tiles:
                    L=max(first,t*period);U=min(last,(t+1)*period-1)
                    for l in (0,1):
                        v=by['O'][key,t,i,l];n=count(L,U,l)
                        raw=n-p*(v[0]+v[1])+p*p*v[2]
                        gated=n-p*(v[3]+v[4])+p*p*v[5]
                        whole_raw+=raw;whole_gate+=gated;selgate+=v[4]*(p-1)*(p-1 if E%p==0 else -1)
                        if t in full:fullmask.append((t,l,raw,gated))
                for t in full:
                    assert sum(b for s,l,b,g in fullmask if t==s)==(A//2)*raw_ref
                for t in full:
                    states=by['R'][key,i,t]
                    assert sum(states[:8])==A//2
                    checksum=sum(n*(p-p*((state&1!=0)+(state&2!=0))+p*p*(state&4!=0)) for state,n in enumerate(states[:8]))
                    assert sum(g for s,l,b,g in fullmask if s==t)==checksum
                    assert states[8:]==[by['O'][key,t,i,l][4] for l in (0,1)]
                oo=sumrows((by['O'][key,t,i,l] for t in tiles for l in (0,1)),14)
                assert oo[9]==oo[12]+oo[13] and oo[8]-oo[9]==oo[11] and oo[10]-oo[13]==oo[11]
                peak+=oo[11];rawmask+=oo[8];discard+=oo[9];early+=oo[12];owner_comp+=oo[13]
                fr['owner_counts']=oo
                fr['example_addresses']=by['A'][key,i]
                if oo[11]:
                    a,T,s,r,UT,us,ur,g=fr['example_addresses'];assert a==T*period+s*A+r and E-a==UT*period+us*A+ur==p*g
                    assert prime(a) and prime(g) and GLO<g<=GHI and 2*a<=E
                    fr['example_013']={'lower':[T,s,r,*divmod(a,p)],'upper':[UT,us,ur,g,0]}
                fr['sum_on_upper_first_owner_gate']=selgate
                fr['sum_on_lower_first_owner_gate']=oo[3]*(p-1)*(p-1 if E%p==0 else -1)
                fr['sum_on_both_first_owner_gates']=oo[5]*(p-1)**2
            else:
                raw_ref=check_cycle(p,E)*check_cycle(q,E)
                fr['unrestricted_original_slot_cycle']=raw_ref
                for t in tiles:
                    L=max(first,t*period);U=min(last,(t+1)*period-1)
                    raw=0
                    for l in (0,1):
                        if U<L:continue
                        a=by['D'][key,t,i,l];assert a[8]-a[10]==a[12] and a[9]-a[11]==a[13]
                        n=count(L,U,l)
                        raw+=window_pair(p,q,E,L,U,l)
                        whole_gate+=(n-p*(a[0]+a[2])-q*(a[1]+a[3])+p*p*a[4]+p*q*(a[5]+a[6])+q*q*a[7])
                    whole_raw+=raw
                    if t in full:assert raw==A//2*raw_ref
                fr['owner_counts']=sumrows((by['D'][key,t,i,l] for t in tiles for l in (0,1)),14)
            fr['physical_raw_sum']=whole_raw;fr['physical_gated_sum']=whole_gate
            out['frames'].append(fr)
        for i in range(5):
            frame_tiles=range(first//period,(E0//2+5)//period+1)
            v=sumrows((by['J'][key,t,i,l] for t in frame_tiles for l in (0,1)),6)
            if key==0:between.append(v)
            assert v==between[i]
            elem={'V_join_counts':v}
            if len(pe)==1:
                hits=sumrows((by['H'][key,t,i,l] for t in frame_tiles for l in (0,1)),6)
                assert sum(hits[:3])==out['frames'][i]['owner_counts'][11]
                elem['peak_to_new']=hits
            out['transitions'].append(elem)
        (singles if len(pe)==1 else pairs).append(out)
    assert peak==914743==sum(f[3] for f in frames)
    assert [sum(v[:4]) for v in between]==[1043679,0,395134,416143,0]
    assert [z[2] for z in frames]==[3385138,770443,770197,1539713,811528,1027899]
    pooled=[sumrows((s['transitions'][i]['peak_to_new'] for s in singles),6) for i in range(5)]
    assert all(x[4]==x[5] for x in pooled)
    den=[str(worst[0]),*worst[1:]]
    result={'full_carrier':True,'prefix_cap_used':False,'prime_bank_max':isqrt(E0+10),'max_target':E0+10,
        'sieving_cutoff':1609,'sqrt_Ghi':isqrt(GHI),'peak_g_interval_open_closed':[GLO,GHI],
        'physical_prime_labels':qs,'prime_count':len(qs),'frames_totals':frames,'adjacent_V_joins':between,
        'pooled_peak_raw_discarded_surviving':[rawmask,discard,peak],'pooled_adjacent_peak_joins':pooled,
        'pooled_discard_earlier_owner_and_later_cofactor':[early,owner_comp],
        'max_S_over_N_y_over_all_peeled_tiles_and_chiral_rails':den,
        'min_integer_slack_2N_minus_3S':list(smallest),'empty_Ny_tiles_lanes':zero,
        'single_shears':singles,'paired_shears':pairs,'table_columns':NAMES}
    packed=json.dumps(tables,separators=(',',':')).encode()
    result['tile_json_sha256']=hashlib.sha256(packed).hexdigest()
    return result,packed
def main():
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');p.add_argument('--raw',type=Path);args=p.parse_args()
    if args.raw:raw=args.raw.read_text()
    else:
        with tempfile.TemporaryDirectory() as work:
            exe=Path(work)/'peeled'
            subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra','-Werror',str(HERE/'peeled.cpp'),'-o',str(exe)],check=True)
            raw=subprocess.check_output([str(exe)],text=True)
    result,data=build(raw);js=HERE/'receipt.json';arc=HERE/'tiles.json.gz'
    if args.write:
        js.write_text(json.dumps(result,separators=(',',':'))+'\n')
        arc.write_bytes(gzip.compress(data,compresslevel=9,mtime=0))
    else:
        assert result==json.loads(js.read_text()) and data==gzip.decompress(arc.read_bytes())
    print('PASS six Goldbach frames, 27 peeled primes, seven pair periods, chiral tiles, mask debits, all five adjacent joins.')
if __name__=='__main__':main()
