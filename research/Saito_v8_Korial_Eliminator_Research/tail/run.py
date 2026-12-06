"""Finite, owner-independent signed feature bounds and independent savings-bank reconstruction."""
import argparse,json,subprocess,shutil,tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
from prices import bit_table,BITS
import admissible
import cofactor_poly
from check_cases import cases
from norm import dot,q3,sqhi,ellipse,poly
HERE=Path(__file__).resolve().parent
NS=(1000000,1000001,1000455,1002160)
CUTS=(2310,4620,9240,18480,36960)
def mag(v):return sqhi(F(q3(*v),3))
def up(x):return -(-x.numerator//x.denominator)
def down(x):return x.numerator//x.denominator
def add(x,y):return [i+j for i,j in zip(x,y)]
def sub(x,y):return [i-j for i,j in zip(x,y)]
def radius(v):return up(mag(v))
def decode(path):
    c={};owners={};phase={};g={};cofs={}
    for line in path.read_text().splitlines():
        key,*row=line.split();a=list(map(int,row))
        if key=='BEGIN':n=a[0]
        elif key=='HEAD':head=a
        elif key=='O':owners[a[0]]=[a[1:3],a[3:9],a[9:15],[a[i:i+6] for i in range(15,63,6)]]
        elif key=='V':cofs[a[0]]=a[1:]
        elif key=='P':phase[tuple(a[:2])]=a[2:]
        elif key=='C':c[tuple(a[:6])]=a[6:]
        elif key=='MASK':miss=a[0]
        elif key=='G':
            r=a[0];ca,truth,pre=a[1:4],a[4:7],a[7:10];dn=[a[10+3*i:13+3*i] for i in range(4)]
            # Two independent pure-addition evaluations checked on every signed phase.
            assert all(dn[i]==phase[i,r] for i in range(4))
            assert [pre[k]-sum(v[k] for v in dn) for k in range(3)]==truth
            it=iter(a[22:]);features=[]
            for count in range(2):
                moments=[next(it) for _ in range(15)];mat=[[0]*15 for _ in range(15)]
                for i in range(15):
                    for j in range(i,15):mat[i][j]=mat[j][i]=next(it)
                features.append((moments,mat))
            assert next(it,None) is None
            g[r]=(ca,truth,pre,dn,features)
    assert len(phase)==24 and len(g)==6 and len(c)==4*3*3*2*2*2
    return dict(n=n,head=head,miss=miss,owners=owners,cofs=cofs,c=c,phase=phase,g=g)
def residual(b,g,c,level):
    m=[[F(c)]+list(map(F,b[:level]))]+[[F(b[i])]+list(map(F,g[i][:level])) for i in range(level)]
    for i in reversed(range(1,level+1)):
        d=m[i][i];assert d>=0
        if not d:assert all(v==0 for v in m[i][:i]);continue
        for k in range(i):
            for j in range(k+1):m[k][j]=m[j][k]=m[k][j]-m[k][i]*m[j][i]/d
    assert m[0][0]>=0
    return m[0][0]
def vec(pts,what,k):return [pts['g'][r][what][k] for r in range(6)]
def gram(a,b):
    results={}
    for k,name in enumerate(('unit','dyadic')):
        sv=vec(a,1,k); tv=vec(b,1,k);src=dot(sv);val=dot(sub(tv,sv)); z=mag(val);s=1 if not k else BITS
        escore=0 if not k else 2*(sum(vec(a,1,2))+sum(vec(b,1,2)))
        # Source true price enclosure; target uncertainty paid for every candidate.
        eunknown=0 if not k else 2*(sum(vec(a,1,2))+sum(vec(b,0,2)))
        loglo=F(6931471805599,10**13);loghi=F(6931471805600,10**13)
        lo=max(F(),(z-F(1,1<<36)-escore)/s);hi=(z+escore)/s
        rec=dict(true_phase_delta_lower_tick_vector=val,actual_radius_lower_floor=down(lo),
                 actual_radius_upper_ceil=up(hi),lower_tick_norm_upper=str(z/s),levels={})
        if k:rec.update(natural_price_radius_outward=[down(lo*loglo),up(hi*loghi)],
                        source_true_price_total_width=sum(vec(a,1,2)),target_truth_width=sum(vec(b,1,2)),
                        target_all_candidate_width=sum(vec(b,0,2)))
        for lev in (0,10,11,12,13,14,15):
            u=[]
            for r in range(6):
                mt,mat=b['g'][r][4][k]
                u.append(residual(mt,mat,b['g'][r][0][k],lev))
            assert all(u0>=x for u0,x in zip(u,tv))
            tags={}
            for fref,total in (('owner_free',None),('granted_total',sum(tv))):
                ell=ellipse(u,src,total);ph=poly(u,src,total);tight=min(ell,ph)
                assert tight>=z-F(1,1<<36)
                tags[fref]=dict(signed_ellipse_ceiling=up((ell+eunknown)/s),
                                phase_cap_ceiling=up((ph+eunknown)/s),
                                dyadic_lower_price_surrogate_ceiling=up(tight/s),
                                certified_ceiling=up((tight+eunknown)/s))
            rec['levels'][str(lev)]=tags
        # v7 finite unit crosswalk. Additional source is new, others must match exactly.
        if not k:
            fixed={1000001:(3697,543509),1000455:(3235,544204)}
            if b['n'] in fixed:assert (down(z),rec['levels']['10']['granted_total']['certified_ceiling'])==fixed[b['n']]
        rec['savings_bank_reconstructed_exact_surrogate_phase']=tv
        # Revealed first-owner bands through W and above follow v7 geometry. Each is
        # now derived by the small bank, not supplied as target truth.
        caps=vec(b,2,k);late=[]
        ub=[]
        for r in range(6):
            mt,mat=b['g'][r][4][k];ub.append(residual(mt,mat,b['g'][r][0][k],10))
        for i in range(5):
            if i:caps=sub(caps,[b['phase'][i-1,r][k] for r in range(6)])
            cap=[min(x,y) for x,y in zip(caps,ub)]
            ph=poly(cap,src,sum(tv))
            late.append(up((min(ph,ellipse(ub,src,sum(tv)))+eunknown)/s))
        rec['v71_ten_feature_ledger_ceiling_through_2310_4620_9240_18480_36960']=late
        assert caps==tv
        if not k and b['n']==1000001:assert late==[220085,104780,31073,4140,3698]
        results[name]=rec
    return results
def reduce_cells(s):
    def arr(i,k,a,f):
        return [sum(z[j] for key,z in s['c'].items() if (key[0],key[3],key[4],key[5])==(i,k,a,f)) for j in range(6)]
    def ph(i):return [sum(s['phase'][i,r][p] for r in range(6)) for p in range(3)]
    sums={}
    for i in range(4):
        for a in (0,1):
            raw=[arr(i,0,a,f) for f in (0,1)]
            mask=[arr(i,1,a,f) for f in (0,1)]
            true=sub(add(*raw),add(*mask));assert true[0]==ph(i)[0] and true[5]==ph(i)[2]
            assert tuple(true[1:3])==dot([s['phase'][i,r][0] for r in range(6)])
            assert tuple(true[3:5])==dot([s['phase'][i,r][1] for r in range(6)])
            sums[f'{i}/{(6,30)[a]}']=dict(raw_boundary=raw[0],raw_complete=raw[1],discard_boundary=mask[0],
                 discard_complete=mask[1],proper_total=true)
    return sums
def shell(s):
    own=s['owners'];L=s['n']**2;U=L+2*s['n']
    masks=[]
    for W in (2310,30030):
        bmax=U//(W+1)**2;pmax=isqrt(U//(W+1))
        masks.append(dict(W=W,cofactor_ceiling=bmax,largest_needed_mask_factor=isqrt(bmax),
                          largest_possible_owner=pmax,peeled_owner_interval_empty=pmax<=W))
    return dict(n=s['n'],header=s['head'],discard_433_missed_on_physical_addresses=s['miss'],
          scaling=masks,physical_complete_wave_range={str(k):[min(x[0][j] for x in own.values()),
              max(x[0][j] for x in own.values())] for j,k in enumerate((6,30))},
          peeled_30q_owners_failing_three_complete_wave_gate=sum(v[0][1]<3 for v in own.values()),
          bands=reduce_cells(s),chiral_pronic_shear_cells=[[*key,*val] for key,val in s['c'].items()])
def comparisons(a,b):
    g=gram(a,b);aa=reduce_cells(a);bb=reduce_cells(b)
    # Displacement widths add. Signed lower-tick proxies subtract.
    def priced_diff(x,y):
        v=sub(x,y);v[-1]=x[-1]+y[-1];return v
    def natural(v):
        scale=10**13
        def price(p):
            a,c=p-2*v[-1],p+2*v[-1]
            l=F(a*(6931471805599 if a>=0 else 6931471805600),scale*BITS)
            h=F(c*(6931471805600 if c>=0 else 6931471805599),scale*BITS)
            return [down(l),up(h)]
        return [price(v[3]),price(v[4])]
    band={};natural_band={};unseen=[]
    for i in range(4):
        x=aa[f'{i}/6'];y=bb[f'{i}/6']
        band[str(i)]={k:priced_diff(x[k],y[k]) for k in x}
        natural_band[str(i)]={k:natural(v) for k,v in band[str(i)].items()}
        xr=add(x['raw_complete'],x['raw_boundary']);yr=add(y['raw_complete'],y['raw_boundary'])
        # Mask-free worst case: each raw atom has vector norm two and price <=
        # log2(floor(U/(W+1))) bits. Quantize this monotone price without any owner.
        maxbit=max((a['n']**2+2*a['n'])//2311,(b['n']**2+2*b['n'])//2311).bit_length()
        unseen.append([2*(xr[0]+yr[0]),2*(xr[0]+yr[0])*maxbit])
    by=[]
    for q in sorted(set(a['owners'])|set(b['owners'])):
        empty=[[0,0],[0]*6,[0]*6,[[0]*6 for _ in range(8)]]
        x=a['owners'].get(q,empty);y=b['owners'].get(q,empty)
        diff=priced_diff(sub(x[1],x[2]),sub(y[1],y[2]))
        by.append((q,diff,x[:1]+y[:1],priced_diff(x[1],y[1]),priced_diff(x[2],y[2]),[priced_diff(v,w) for v,w in zip(x[3],y[3])]))
    # Largest signed displacement in unit norm and in dyadic lower-tick norm.
    def rank(k):return sorted(by,key=lambda r:(-q3(r[1][k],r[1][k+1]),r[0]))[:12]
    return dict(gram=g,admissible_tail_slack_direction=admissible.pair(a,b),shared_cofactor_owner_free_polytope=cofactor_poly.pair(a,b),signed_source_minus_target_owner_cells_by_band=band,
                natural_price_owner_cells_outward=natural_band,top_two_price_deltas_per_band=[sorted([v for v in by if CUTS[i]<v[0]<=CUTS[i+1]],key=lambda r:(-q3(r[1][3],r[1][4]),r[0]))[:2] for i in range(4)],largest_unit_owner_deltas=rank(1),largest_price_owner_deltas=rank(3),
                mask_free_unseen_pair_radius_ceiling_by_band_unit_and_bits=unseen)
def run(out):
    cofactor_poly.test()
    bank=' '.join(map(str,bit_table()))
    # Rational enclosure of ln(2) used solely for the analytic display.
    u=F(1,3);t=sum(2*u**k/k for k in range(1,41,2));rem=2*u**41/(41*(1-u*u))
    assert F(6931471805599,10**13)<t<=t+rem<F(6931471805600,10**13)
    with tempfile.TemporaryDirectory() as td:
        tdir=Path(td);exe=tdir/'peel'
        subprocess.run([shutil.which('g++') or 'c++','-O3','-std=c++17',str(HERE/'peel.cpp'),'-o',str(exe)],check=True)
        def calc(n):
            end=tdir/str(n)
            with end.open('w') as f:
                subprocess.run([str(exe)],input=f'{n} {isqrt(isqrt(isqrt(n**9)))}\n{bank}\n',text=True,stdout=f,check=True)
            return decode(end)
        with ThreadPoolExecutor(2) as pool:results=list(pool.map(calc,NS))
    return assemble(results)
def assemble(rows):
    out=dict(full_carrier=True,prefix_cap_used=False,dyadic_price_scale=BITS,independent_cases=cases(),
             component_order=['incidences','signed x','signed y','dyadic lower-tick signed x','dyadic lower-tick signed y','total price enclosure width'],
             chiral_pronic_cell_key='band 0..3, half 0=lower,1=upper,2=pronic seam, chi=(0 even,1 plus,2 minus), discard? 0 raw/1 masked, anchor index (6,30), complete? (else boundary)',
             shells=[shell(s) for s in rows],comparisons={str(s['n']):comparisons(rows[0],s) for s in rows[1:]})
    return out
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--output',type=Path,default=HERE/'receipt.json');args=p.parse_args()
    res=run(args.output);args.output.write_text(json.dumps(res,separators=(',',':'))+'\n')
    print('Four priced shell rasters, finite-savings identities, new 15-column phase Grams and three target comparisons passed.')
