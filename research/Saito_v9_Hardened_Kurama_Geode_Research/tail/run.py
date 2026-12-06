"""Four layers on the signed, physically prefiltered Kurama tail."""
import argparse,json,subprocess,tempfile
from collections import defaultdict
from pathlib import Path
from math import isqrt
from model import Chebyshev,ceilq,laminar,sieve,small_mask,tree_test
from prices import bit_table,BITS
from species import product_banks
HERE=Path(__file__).resolve().parent
NS=(1000000,1000001,1000455,1002160)
CS=(11,31,97,149,211,307,397)
W=(-2,-1,1,2,1,-1);PAR=(1,-1,1,-1,1,-1)
PART='partial_bank_constrained_lp';FULL='full_sieve_target_eval'
def sources(tab):
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'raster';out=Path(tmp)/'counts'
        subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra','-Werror',str(HERE/'raster.cpp'),'-o',str(exe)],check=True)
        with out.open('w') as f:
            inp=' '.join(map(str,tab))+'\n'+'\n'.join(f'{n} {isqrt(isqrt(isqrt(n**9)))}' for n in NS)
            subprocess.run([str(exe)],input=inp,text=True,stdout=f,check=True)
        rows=[]
        with out.open() as f:
            for line in f:
                kind,*fs=line.split();v=list(map(int,fs))
                if kind=='S':
                    n,bmax,total,*items=v;r=dict(n=n,h=bmax,car=total,owners=items[:3],max_target=items[3],prime_bank_max=items[4],cells=[],bins={},co={})
                    max_target=r['max_target'];prime_bank_max=r['prime_bank_max'];carrier_count=total
                    assert isqrt(max_target)<=prime_bank_max and carrier_count>0 and n*n>2310**3
                    rows.append(r)
                elif kind=='V':r['co'][v[0]]=v[1:]
                elif kind=='H':r['cells'].append(v)
                elif kind=='Y':r.setdefault('projected_cells',[]).append(v)
                else:assert kind=='R';r['bins'][v[0]]=v[1:]
    return rows
def price_err(src,tar,coeff,k,tr=False):
    a=2+3*int(tr);lo=hi=0
    if k:
        for i,w in enumerate(coeff):
            so=src['bins'][i][a];ta=tar['bins'][i][a]
            lo+=min(w,0)*ta-max(w,0)*so;hi+=max(w,0)*ta-min(w,0)*so
    return [lo,hi]
def report(v,err,den,cls=PART):
    out=[v[i]+err[i] for i in range(2)]
    return dict(evidence_class=cls,exact_surrogate_numerators=v,outward_integers=[out[0]//den,ceilq(out[1],den)])
def cells(src,tar,C,cheb,exact_flags):
    h=max(src['h'],tar['h']);start=(C+1)**2
    mask=small_mask(C,h);raw,paid,poly=product_banks(C,h,mask);meta={};buckets=defaultdict(list)
    src_co,tar_co=src['co'],tar['co'];empty=(0,0,0,0,6)
    forced=[]
    for b in range(2,h+1):
        if mask[b]:continue
        a=src_co.get(b,empty);z=tar_co.get(b,empty)
        v=tuple(x-y for x,y in zip(a[:4],z[:4]));tag=7*a[4]+z[4]
        if b<start:
            if any(v):forced.append(v)
            continue
        key=(b.bit_length()-1,b%4,b%12,tag)
        mult=tuple(col[b] for col in poly)
        buckets[key].append((v,raw[b],paid[b],mult))
        truth=int(not exact_flags[b]) # restricted to evidence supplied separately
        assert 12-6*mult[0]+4*mult[1]-3*mult[2]-mult[3]==12*truth
        for depth in range(5):
            k=key[:depth]
            if k not in meta:meta[k]=[0,0,0,0]
            m=meta[k];m[0]+=1;m[1]+=truth;m[2]+=raw[b];m[3]+=paid[b]
    bracket={};exact={};rail=[];bands=[]
    for k,(n,m,raw_count,paid_count) in meta.items():
        # Independent one-sided rough product count and disjoint known prime-pair cap.
        if len(k)<2:
            bounds=(start,h) if not k else (max(start,2**k[0]),min(h,2**(k[0]+1)-1))
            ml,mu=cheb.bracket(*bounds)
            bracket[k]=[max(0,ml),min(n,mu)]
            bands.append([list(k),*bounds,n,m,*bracket[k]])
        else:bracket[k]=[max(0,n-raw_count),n-paid_count]
        assert bracket[k][0]<=m<=bracket[k][1]
        exact[k]=[m,m]
    return buckets,meta,bracket,exact,forced,bands
def project(a,b,C,data):
    bk,meta,br,ex,forced,bands=data;res={}
    for f,nn,dd in (('native',1,0),('lambda37_66',37,66)):
        coeff=[nn*x+dd*y for x,y in zip(W,PAR)]
        for k,unit in enumerate(('unit','bits')):
            name=f+'/'+unit;den=(nn+dd)*(BITS if k else 1)
            def val(v):return nn*v[k]+dd*v[k+2]
            err=price_err(a,b,coeff,k)
            fixed=sum(w*(b['bins'][i][k]-a['bins'][i][k]) for i,w in enumerate(coeff))+sum(map(val,forced))
            truth=sum(w*(b['bins'][i][k+3]-a['bins'][i][k+3]) for i,w in enumerate(coeff))
            trutherr=price_err(a,b,coeff,k,True)
            groups=[defaultdict(list) for _ in range(5)]
            rails=defaultdict(lambda:[0,0,0]);bilow=bihigh=fixed;known=0
            poly_terms=[12*fixed,0,0,0,0]
            for key,atoms in bk.items():
                entry=[val(x[0]) for x in atoms]
                for depth in (0,1,2,3,4):groups[depth][key[:depth]].extend(entry)
                target=rails[key[:3]]
                target[0]+=sum(int(v<0) for v in entry);target[1]+=sum(int(v==0) for v in entry);target[2]+=sum(int(v>0) for v in entry)
                for v,(_,raw,paid,mult) in zip(entry,atoms):
                    poly_terms[0]+=12*v
                    for i,w in enumerate((-6,4,-3,-1)):poly_terms[i+1]+=v*w*mult[i]
                    # Prime = raw opportunity minus composite; the latter has signed upper/minorant.
                    bilow+=v-max(v*raw,v*paid);bihigh+=v-min(v*raw,v*paid)
                    known+=int(raw!=paid and v!=0)
            free=groups[0][()];lohi=[fixed+sum(min(0,v) for v in free),fixed+sum(max(0,v) for v in free)]
            out={'evidence_class':PART,'denominator':den,'price_error_numerators':err,
                 'actual':report([truth,truth],trutherr,den,FULL),'L0':report(lohi,err,den),'L1':{},'L2':{},'L3':{}}
            def lp(how,depth):
                vals=[fixed+laminar(groups[depth],how,sign) for sign in (False,True)]
                assert vals[0]<=truth<=vals[1]
                return vals
            for typ,how in (('bracket',br),('exact_totals',ex)):
                prev=lohi
                for depth,lay,key in [(1,'L1',typ),(2,'L2',typ+'_mod4'),(3,'L2',typ+'_mod12'),(4,'L3',typ+'_quotient_phase')]:
                    v=lp(how,depth)
                    assert prev[0]<=v[0]<=v[1]<=prev[1]
                    desc=report(v,err,den);desc['lower_gain_and_upper_trim_vs_parent']=[v[0]-prev[0],prev[1]-v[1]]
                    out[lay][key]=desc;prev=v
            assert bilow<=truth<=bihigh
            best=out['L3']['bracket_quotient_phase']['exact_surrogate_numerators']
            comb=[max(bilow,best[0]),min(bihigh,best[1])]
            out['L3']['signed_sorted_product_coupling']=report(comb,err,den,FULL if known==0 else PART)
            out['L3']['signed_sorted_product_coupling']['undetermined_multiplicity_nonzero_vectors']=known
            assert sum(poly_terms)==12*truth
            full_eval=report([sum(poly_terms)//12]*2,err,den,FULL)
            full_eval['weighted_scaled_terms_raw_and_A2_A3_A4_and_prime_powers']=poly_terms
            full_eval['integer_scale']=12
            out['L3']['signed_Catalan_species_reconstruction']=full_eval
            # Two-sided sign histograms retain physically inactive zero slots.
            ratios=[]
            for key,hist in sorted(rails.items()):
                n,m,_,_=meta[key];neg,zero,pos=hist
                ratios.append([key[0],key[2],m,neg,zero,pos,*br[key]])
                assert neg+zero+pos==n
            out['L2']['ratio_rows_M_over_Nminus']=ratios
            res[name]=out
    return res
def main():
    tree_test();tab=bit_table();rows=sources(tab);h=max(x['h'] for x in rows)
    cheb=Chebyshev(h,tab);flags=sieve(h);out=[]
    for row in rows[1:]:
        by=[]
        for C in CS:
            datum=cells(rows[0],row,C,cheb,flags)
            meta,bracket=datum[1:3]
            phase_rows=[list(key)+[m[0],m[1],*bracket[key]] for key,m in sorted(meta.items()) if len(key)==4]
            by.append(dict(C=C,bank_bands_and_global=dict(evidence_class='complete_census',rows=datum[-1]),
                phase_supplies=dict(evidence_class='complete_census',rows=phase_rows),series=project(rows[0],row,C,datum),evidence_class=PART))
        out.append(dict(target=row['n'],stages=by,evidence_class=PART))
    # Fixed cross-release anchors. These are output regressions, never inputs to a bound.
    for tr,ex in zip(out,([-30070,103414],[-46598,83269],[-54762,77496])):
        z=tr['stages'][5]['series']['lambda37_66/bits']
        assert z['L0']['outward_integers']==ex
    for tr,ex in zip(out,([30302,40863],[12880,23686],[7301,18329])):
        assert tr['stages'][6]['series']['lambda37_66/bits']['L0']['outward_integers']==ex
    heights=[dict(evidence_class='complete_census',n=r['n'],carrier_count=r['car'],owner_split=r['owners'],
        pronic_chiral_species=r['cells'],signed_cells=r['projected_cells'],max_target=r['max_target'],prime_bank_max=r['prime_bank_max']) for r in rows]
    return dict(evidence_class=PART,source=NS[0],cutoffs=CS,head=2310,discriminants='candidate cofactor b, slot v=q*b, physical x=j*v',carriers=heights,
                band_format=['dyadic_key','lo','hi','rough','exact_count','cheby_lo','cheby_hi'],
                phase_format=['dyadic_exponent','rail4','rail12','7*source_phase+target_phase','eligible_slots','exact_prime_total','rough_pair_lower','old_bank_upper'],
                ratio_format=['dyadic_exponent','rail12','M','N_minus','N_zero','N_plus','prime_count_lower','prime_count_upper'],transports=out)
if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true')
    write=parser.parse_args().write;res=main();p=HERE/'receipt.json'
    raw=json.dumps(res,separators=(',',':'))+'\n'
    if write:p.write_text(raw)
    else:assert raw==p.read_text()
    print('PASS four carriers, three transports, seven cutoffs and four projected responses at all four layers.')
