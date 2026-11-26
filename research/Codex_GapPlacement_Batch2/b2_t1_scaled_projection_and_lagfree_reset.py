"""H1 coefficient-box and Gram certificate, with lower-only H4 projections."""
from fractions import Fraction
from math import factorial, gcd, isqrt, prod, sqrt

import numpy as np

from b2_common import (FAMILIES, RECORDS, SOURCE, audit_sieve, band_geometry, bip,
                       convolution, cube_root, donors, omc, prefix, rail, run)


def frame(n):
    anchor = factorial(n)
    c = cube_root(anchor-1)
    lo, hi = band_geometry(c)
    width = min(factorial(n-1)//4, anchor-lo)//12*12
    return anchor, c, lo, hi, width


def gram(x):
    n = len(x)
    total = sum(x)
    return n*sum(t*t for t in x)-total*total


def signed_moments(values, p, den):
    n = len(values)
    mp = [m*den for m in values]
    b = [m-v for m,v in zip(mp,p)]
    s = sum(mp)
    dp, db, dm = gram(p), gram(b), gram(mp)
    cov = n*sum(x*y for x,y in zip(p,b))-sum(p)*sum(b)
    assert dm == dp+db+2*cov
    sum_p = sum(p)
    x = [n*u-sum_p for u in p]
    sum_b = sum(b)
    y = [n*v-sum_b for v in b]
    p4, b4 = sum(u**4 for u in x), sum(v**4 for v in y)
    cross = [4*sum(u**3*v for u,v in zip(x,y)), 6*sum((u*v)**2 for u,v in zip(x,y)),
             4*sum(u*v**3 for u,v in zip(x,y))]
    full = sum((n*m-s)**4 for m in mp)
    assert full == p4+b4+sum(cross)
    return {'scale_denominator': den, 'D_P_numerator': dp, 'D_B_numerator': db,
            'D_PB_numerator': cov, 'D_M_numerator': dm, 'rho_display': float(cov/sqrt(dp)/sqrt(db))
            if dp*db and max(dp,db).bit_length() < 1000 else
            ((-1 if cov<0 else 1)*sqrt(float(Fraction(cov*cov,dp*db))) if dp*db else None),
            'D_B_over_D_M': str(Fraction(db,dm)) if dm else None,
            'M4_P_numerator': p4, 'M4_B_numerator': b4, 'M4_mixed_numerators': cross,
            'M4_M_numerator': full, 'scaled_total': s, 'H4_pass': s>0 and 8*(p4+b4)<s**4,
            'signed_M4_pass': s>0 and full<s**4,
            'second_transfer_pass': s>0 and 2*(n-1)*(dp+db)<s*s}


def packed_view(left, right, first):
    result = convolution(left, right)
    assert first >= 0
    return result[first:]


def raw_projections(bank, anchor, n, z, c):
    """One shared lower histogram per conductor, preserving all six phases."""
    ceiling = 3*(n-1)
    small = SOURCE(isqrt(max(1,ceiling)))
    roots = isqrt(anchor-1)
    assert int(bank[-1]) + roots**2 <= 2*anchor  # the stricter guard is tested below
    firsts = [anchor+(f or 12) for f in FAMILIES]
    groups = {}
    for d in range(1,ceiling+1,2):
        t = d
        factors = []
        repeated = False
        for p in small:
            if p*p>t:
                break
            if t%p == 0:
                t //= p
                if t%p == 0:
                    repeated = True
                    break
                factors.append(p)
        if repeated:
            continue
        if t>1:
            factors.append(t)
        if any(q>roots for q in factors) or sum(z<q<=c for q in factors)>1 or sum(q>c for q in factors)>1:
            continue
        period = d//gcd(d,12)
        if period>=n:
            continue
        cut = max((p*p for p in factors if p>z), default=0)
        r = np.arange(min(period,n-period))
        points = np.asarray(firsts)[:,None]+12*r
        sign = (-1)**len(factors)
        if int(points.min())-cut >= int(bank[-1]):
            hist = np.bincount(bank%d, minlength=d)
            counts = hist[points%d]
        elif int(points.max())-cut < int(bank[0]):
            continue
        else:
            counts = np.zeros(points.shape, dtype=np.int64)
            residues = bank%d
            for t in np.unique(points%d):
                picked = points%d == t
                counts[picked] = np.searchsorted(bank[residues==t],points[picked]-cut,side='right')
        if period not in groups:
            groups[period] = np.zeros((6,period),dtype=np.int64)
        groups[period][:,:len(r)] += sign*counts
    phase = np.arange(n)
    result = np.zeros((6,n),dtype=np.int64)
    for d,row in groups.items():
        result += row[:,phase%d]
    return result, groups


def ramanujan(bank, first, n, density, conductor_cuts, mean):
    # For a prime p, c_p(t)=p*[p|t]-1. Conditional survivor
    # Euler factor is 1-sum_a c_p(E-a)/(|D|(p-1)).
    target = first+12*np.arange(n)
    basis = np.ones(n,dtype=object)
    den = 1
    primes = iter([p for p in SOURCE(max(conductor_cuts)) if p>=5])
    p = next(primes,None)
    for cut in conductor_cuts:
        while p is not None and p<=cut:
            h = np.bincount(bank%p,minlength=p)[target%p]
            basis *= (p*(len(bank)-h)).astype(object)
            den *= len(bank)*(p-1)
            p = next(primes,None)
        # A lower-only family mean, derived from the mod-3 rail and the rough wheel.
        yield cut, [mean*density.numerator*int(v) for v in basis], den*density.denominator


def period_diagonals(groups,k,n):
    phase = np.arange(n)
    periods = (1,5,35,385)
    totals = {q:np.zeros(min(q,n),dtype=object) for q in periods}
    sizes = {q:np.bincount(phase%q,minlength=q) for q in periods if q<n}
    for d,table in groups.items():
        values=table[k,phase%d]
        assert (n*int(np.max(np.abs(values))))**2 < 2**63
        for q,ns in sizes.items():
            padded=np.pad(values,(0,(-n)%q)).reshape(-1,q)
            totals[q] += (ns*np.sum(padded*padded,axis=0)-np.sum(padded,axis=0)**2).astype(object)
    return totals


def box_certificate(box, periodic, diagonal, modulus):
    cells = []
    for r in range(min(modulus,len(box))):
        coeff = box[r::modulus]
        n = len(coeff)
        # Central coefficients of the clipped first and second moment products.
        S = int(convolution(coeff,np.ones(n,dtype=np.uint64),np.uint64)[n-1])
        Q = int(convolution(coeff,coeff[::-1],np.uint64)[n-1])
        V = n*Q-S*S
        p=periodic[r::modulus]
        p_int=list(map(int,p))
        remainder=[int(x)-y for x,y in zip(coeff,p_int)]
        dp=gram(p_int)
        db=gram(remainder)
        shared=dp-diagonal[r]
        cov2=2*(n*sum(x*y for x,y in zip(p_int,remainder))-sum(p_int)*sum(remainder))
        assert V==diagonal[r]+shared+db+cov2
        cross_radius=isqrt(dp*db)
        triangle=dp+db+2*(cross_radius+int(cross_radius**2<dp*db))
        floor = -((isqrt((n-1)*V)-S)//n)
        exact_minimum = int(coeff.min())
        assert floor<=exact_minimum
        cells.append([r,n,S,V,floor,exact_minimum,diagonal[r],shared,db,cov2,triangle])
    return {'modulus': modulus, 'stride': 12*modulus, 'cells': cells,
            'floor': min(x[4] for x in cells), 'minimum': min(x[5] for x in cells),
            'singleton_cells': sum(x[1]==1 for x in cells),
            'cell_columns':['phase','N','S_lo','V_hi','floor','exact_min','period_diagonal',
                            'period_shared_phase','clipped_remainder_Gram','signed_2cov','triangle_V_hi'],
            'S_lo_over_S_exact': '1', 'V_hi_over_D_exact_nonzero_cells': '1'}


def case(n, delta):
    H,c,low,top,width = frame(n)
    z = isqrt(isqrt(top))
    a0=2*delta+1
    carrier = np.arange(a0,width-delta,2)
    bank = donors(a0,width-delta-1)
    lo,upper,_,_,_ = bip(H-width+delta,H-1,z,c)
    left = np.zeros(len(carrier),dtype=np.uint32)
    left[(bank-a0)//2] = 1
    assert upper.min()>=0 and upper.max()<=1
    shift=(H+2-a0-lo)//2
    witness=packed_view(left,upper,shift)[:delta//2]
    pos=packed_view(left*(carrier%4==1),upper,shift)[:delta//2]
    up=prefix(upper)
    cell_lo=shift-len(carrier)+1+np.arange(delta//2)
    upper_counts=up[cell_lo+len(carrier)]-up[cell_lo]
    density=prod(Fraction(p-1,p) for p in SOURCE(z) if p>=5)
    scaled_density=density*Fraction(2,3)
    phase, groups=raw_projections(bank,H,delta//12,z,c)
    table=[]
    for k,f in enumerate(FAMILIES):
        first=H+(f or 12)
        offset=(first-H-2)//2
        box=witness[offset::6]
        values=list(map(int,box))
        S=sum(values)
        M=gram(values)
        P=list(map(int,phase[k]))
        B=[m-p for m,p in zip(values,P)]
        dp,db=gram(P),gram(B)
        cell_diagonals=period_diagonals(groups,k,len(box))
        diagonal=cell_diagonals[1][0]
        shared=dp-diagonal
        signed_boundary=M-dp
        cov=(signed_boundary-db)//2
        assert M==diagonal+shared+db+2*cov
        mean=int(np.count_nonzero((first-bank)%3!=0))
        project=[{'projection':'MK2','cut':None,**signed_moments(values,P,1)},
                 {'projection':'P_scaled','cut':None,
                  **signed_moments(values,[p*scaled_density.numerator for p in P],scaled_density.denominator)}]
        for cut, nums, den in ramanujan(bank,first,len(box),density,[5,7,11,13,35,210,385],mean):
            project.append({'projection':'P_Ram','cut':cut,**signed_moments(values,nums,den)})
        ledgers=[]
        for i,m in enumerate(values):
            j=offset+6*i
            u=int(upper_counts[j])
            ledgers.append([first+12*i,len(carrier),len(bank),u,len(bank)-m,
                            len(carrier)-len(bank)-u+m,m,2*int(pos[j])-m])
        boxes=[box_certificate(box,phase[k],cell_diagonals[q],q) for q in (1,5,35,385)]
        table.append({'factorial':n,'anchor':H,'delta':delta,**rail(f),'bank':len(bank),
                      'physical_lower':[a0,int(carrier[-1])],'physical_upper':[lo,H-1],
                      'wide_band':[low,top],'W_ext':width,'z':z,'split':c,
                      'S_exact':S,'D_exact':M,'mean_lower_bank_density':str(density*mean),
                      'MK2_rough_scale':str(scaled_density),'complete_period_components':len(groups),
                      'period_D_diagonal':diagonal,'period_D_shared_phase':shared,
                      'clipped_remainder_D':db,'clipped_remainder_2cross':2*cov,
                      'clipped_remainder_triangle_upper':db+2*(isqrt(dp*db)+int(isqrt(dp*db)**2<dp*db)),
                      'projections':project,'lagfree_boxes':boxes,'omc_ledger':ledgers})
    return table,(lo,H-1,carrier,witness.tolist(),[t['omc_ledger'] for t in table])


def build(config):
    rows=[]; checks=[]; summary=[]; frames=[]
    for n in config['factorials']:
        H,c,lo,hi,width=frame(n)
        attained={str(q):0 for q in (1,5,35,385)}
        boxes=[]
        for delta in config['widths']:
            if width<=3*delta or (n==13 and delta>5040):
                continue
            block, inputs=case(n,delta)
            rows.extend(block)
            checks.append(inputs)
            boxes.append(delta)
            for k,q in enumerate(attained):
                if all(r['lagfree_boxes'][k]['floor']>0 for r in block):
                    attained[q]=delta
            for r in block:
                for box in r['lagfree_boxes']:
                    summary.append({'experiment':'B2-T1','factorial':n,'delta':delta,**{k:r[k] for k in ('family','coupling')},
                                    'modulus':box['modulus'],'floor':box['floor'],'minimum':box['minimum'],
                                    'degree_one_cells':box['singleton_cells'],'S':r['S_exact'],'D':r['D_exact']})
        frames.append({'factorial':n,'anchor':H,'wide_band':[lo,hi],'W_c':hi-lo+1,'W_ext':width,
                       'tested_widths':boxes,'delta_max_tested_by_phase':attained,
                       'ordinary_g_through_anchor':max(g for p,g in RECORDS+[(4302407359,354)] if p+g<=H),
                       'ordinary_gap_comparator_source':'Oliveira e Silva, Herzog and Pardi, Math. Comp. 83 (2014), maximal-gap table'})
    return {'frames':frames,'rails':rows},summary,checks


def audit(inputs,result):
    errors=0; targets=0; bounds=0; direct=0
    for lo,hi,a,native,ledgers in inputs:
        actual=audit_sieve(lo,hi)[::2]
        lower=audit_sieve(int(a[0]),int(a[-1]))[::2]
        wa=(convolution(lower,actual)[(ledgers[1][0][0]-int(a[0])-lo)//2:])[:len(native)]
        chi=convolution(lower&(a%4==1),actual)
        bins=prefix(actual)
        l=int(lower.sum())
        for family in ledgers:
            binding=min(range(len(family)),key=lambda j:family[j][6])
            for j in {0,len(family)//2,len(family)-1,binding}:
                E=family[j][0]
                errors+=int(omc(E,lower,actual[(E-a-lo)//2],int(a[0]))!=family[j])
                direct+=1
            for E,C,L,U,miss,cc,W,chiral in family:
                ix=(E-int(a[0])-lo)//2
                offset=(E-ledgers[1][0][0])//2
                w=int(wa[offset]); u=int(bins[ix+1]-bins[ix-C+1])
                errors+=int([C,L,U,miss,cc,W,chiral]!=[len(a),l,u,l-w,C-l-u+w,w,2*int(chi[ix])-w])
                targets+=1
    for r in result['rails']:
        for b in r['lagfree_boxes']:
            for start,n,s,v,fl,*_ in b['cells']:
                values=[x[6] for x in r['omc_ledger'][start::b['modulus']]]
                errors+=int(n!=len(values) or s!=sum(values) or v!=gram(values) or fl>min(values))
                bounds+=1
    return {'audited_targets':targets,'audited_gram_cells':bounds,'direct_omc_replays':direct,'soundness_violations':errors}


if __name__=='__main__':
    run('b2_t1',build,audit,{'factorials':[10,11,12,13],'widths':[120,720,5040,40320]},
        {'factorials':[10],'widths':[120]})
