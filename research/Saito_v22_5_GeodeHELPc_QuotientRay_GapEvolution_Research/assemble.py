"""Validate intake, release evidence, and serialize the exact peer-schema fields."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from decimal import Decimal
from zipfile import ZipFile
import gzip,json,re,sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'w4'))
from exact import inverse, lnbox, sqrt, S, ticks, ln
from law import sg, data, fit

def read(k):return json.loads((ROOT/'receipts'/f'{k}.json').read_bytes())
def save(k,x):k.write_text(json.dumps(x,sort_keys=True,indent=2)+'\n')
def sha(x):return sha256(x).hexdigest()
def intake():
    out={}
    archives=[('v21_5_Gap', 'SHA256SUMS.txt','439a61c592e08794474b0af7ea17d8d7b9f2d218e78904220dbac54155cda337'),('v22_Stage','SHA256SUMS.txt','d327bbb31d482124f89ad0b3d9e9ffb65b01c5b73469775391883866f01e0c4f'),('v22_5_Companion','MANIFEST_SHA256.txt','3cfb35006ac4d801bde0b7319e61783fdea25f2e384805a4e479811ce6818445')]
    for key,manifest,digest in archives:
        f=next((ROOT/'inputs').glob('*'+key+'*.zip'));assert sha(f.read_bytes())==digest
        with ZipFile(f) as z:
            names=z.namelist();assert len(set(names))==len(names)
            m=next(n for n in names if n.split('/')[-1]==manifest)
            base=m[:-len(manifest)];seen={m}
            for row in z.read(m).decode().splitlines():
                h,p=row.split('  ',1);p=base+p
                assert p not in seen and sha(z.read(p))==h,p
                seen.add(p)
            assert set(names)==seen
            out[f.name]={'sha256':digest,'listed_members_matched':len(seen)-1}
            if 'Companion' in key:
                pre=next(n for n in names if 'Preflight' in n);out['bundled_preflight_sha256']=sha(z.read(pre))
    pre=next((ROOT/'inputs').glob('Preflight*.md'))
    out['revised_standalone_preflight_sha256']=sha(pre.read_bytes());assert out['revised_standalone_preflight_sha256']=='aef0d30a5a3be2ab1d495e210b3d78414a9cf2f3d6a7ca4c5b99270aec639fbd'
    out['preflight_revision']='Standalone source adds Script 12 after companion was packed. The sealed forecast bytes precede receipt of this addendum.'
    save(ROOT/'receipts/intake.json',out)
def pincer():
    table,_=data();rows=[]
    for g in range(12,1585,2):
        u=ln(table[g][0]);rows.append(dict(x=sqrt(g),w2=u-2*ln(u)+ln(sg(g))/2))
    a,b=fit(rows,2);g=1586;x=sqrt(g);q=ln(sg(g))/2
    result={}
    for j,rhs in [(1,x+2-q),(2,a*x+b-q)]:
        l,h=inverse(rhs,j);al,ah=lnbox(l);bl,bh=lnbox(h)
        t=ticks(rhs);dmax=ticks(l)-j*al-t;dmin=ticks(h)-j*bh-t
        assert dmax<=0<=dmin and j<l<h
        result[str(j)]=dict(scale=S,fixed_rhs_ticks=t,left_ticks=ticks(l),right_ticks=ticks(h),
            residual_at_left_upper_ticks=dmax,residual_at_right_lower_ticks=dmin)
    l,h=inverse(F(35),2)
    assert h-l < F(1,1<<63)
    a,_=lnbox(l);_,b=lnbox(h)
    lo=ticks(l)-2*a-35*S;hi=ticks(h)-2*b-35*S
    assert lo<=0<=hi
    result['companion_u_minus_2lnu_eq_35']=dict(left_ticks=ticks(l),right_ticks=ticks(h),scale=S,
        residual_at_left_upper_ticks=lo,residual_at_right_lower_ticks=hi,strictly_narrower_than_two_to_minus_63=True)
    save(ROOT/'receipts/w4_g7_pincers.json',result)
def decimal_number(q,places):
    q=F(q);i=round(q*10**places);return '@NUM@'+('-' if i<0 else '')+str(abs(i)//10**places)+'.'+str(abs(i)%10**places).zfill(places)
def main():
    intake();pincer()
    ck=read('ck_parity_10');dt=read('dt_parity_64');hp=read('geode_H1m');law=read('w4_law12')['public']
    late=[dict(primorial_p=23,waves_M=row['M'],k_max=row['K'],g=g,floor=row['floor'+str(g)])
          for row in read('w1')['milestones'] if row['W']==223092870 for g in (540,1586)]
    assert len(late)==14
    ck['p19_extended_milestones']=ck['p19_extended_milestones']+late
    merit=read('merit20_feasible_gate')
    for row in merit['corridors']:
        row['max_admissible_k_merit20']=str(row['max_admissible_k_merit20'])
        row['trials_per_sec']=decimal_number(F(row['trials_per_sec']),3)
        assert row['trials_swept']==10**8 and int(row['max_admissible_k_merit20'])>=10**8
    rr=law['rsc_11_repaired_rough_excess']
    rr['mean']=decimal_number(rr['mean'],4);rr['t_stat']=decimal_number(rr['t_stat'],2)
    law['law12_slope_W1S_802_1584']=decimal_number(law['law12_slope_W1S_802_1584'],6)
    for k,v in law['law12_post500_ratio_dyadic'].items():law['law12_post500_ratio_dyadic'][k]=decimal_number(v,5)
    for k,v in law['law12_repaired_dK_shielding_audit'].items():law['law12_repaired_dK_shielding_audit'][k]=decimal_number(v,10)
    ww=law['g1586_prospective_comparison']
    for k in ('W_2S_mae_28','W_1S_mae','B1_dyadic_mae'):ww[k]=decimal_number(ww[k],10)
    with gzip.open(ROOT/'receipts/w4_upper_species.json.gz','rt') as stream:
        species=json.load(stream)
    cols=species['columns']
    full_carriers=all(name in cols for name in ('t_wave','r_slot','u_cof','rem'))
    classes=species['species']
    assert len(set(classes))==14 and full_carriers
    assert len(species['full_rows'])==species['right']-species['left']+1
    assert all(0<=row[cols.index('species_index')]<14 for row in species['full_rows'])
    law['uncollapsed_species_14_and_010_013_carriers_present']=full_carriers and len(classes)==14
    gw=dict(helpc_13p_H1M=hp['helpc_13p_H1M'],p5_2d_diag_m2_uses_g5_bonf_not_g5=hp['correct_value_at_3_3']==0 and hp['wrong_base_at_3_3']==9,
            g7_quartic_rational_pincer_certified=bool(read('w4_g7_pincers')),total_geode_violations=hp['helpc_13p_H1M']['violations'])
    assert len(ck['landmarks'])==10 and ck['violations_vs_allgaps_820']==0 and len(dt['geode_u6_sublinear_dt_rows'])==16
    obj=dict(schema_id='CROSSCHECK_R39C_V22_5',ck_parity_10=ck,dt_parity_64=dt,geode_zero_viol=gw,merit20_feasible_gate=merit,rsc_11_and_law12_parity=law)
    # Emit decimal number tokens from exact fixed point, without a binary-float conversion.
    raw=re.sub(r'"@NUM@(-?[0-9]+\.[0-9]+)"',r'\1',json.dumps(obj,sort_keys=True,indent=2))+'\n'
    assert '@NUM@' not in raw;doc=json.loads(raw,parse_float=Decimal)
    assert doc['rsc_11_and_law12_parity']['law12_slope_W1S_802_1584']==Decimal('0.999363')
    (ROOT/'CROSSCHECK_R39C_V22_5.json').write_text(raw)
if __name__=='__main__':main()
