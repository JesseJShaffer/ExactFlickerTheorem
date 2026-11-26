"""Directed counting and exact cyclic arc arithmetic for the H1 carrier."""
from fractions import Fraction
from math import isqrt

import numpy as np


Q=1<<60
OUT=1<<28


def bracket(lo, hi):
    a=lo*OUT
    b=hi*OUT
    return [a.numerator//a.denominator,-((-b.numerator)//b.denominator)]


def bins(p, pp, pre, tail, stop, W, cap):
    out=[]
    lower=W
    for upper in (2*W,4*W,8*W,cap):
        left=np.maximum(tail,np.minimum(stop,np.searchsorted(p,np.uint64(lower)//pp,'right')))
        right=np.maximum(left,np.minimum(stop,np.searchsorted(p,np.uint64(min(upper,cap))//pp,'right')))
        sumq=pre[right]-pre[left]
        n=right.astype(np.uint64)-left
        out.append((int(n.sum()),int((sumq//pp).sum()),int(((sumq+n+pp-1)//pp).sum())))
        lower=upper
    return out


def phase_analysis(shells,b,p,pre,csv,lib):
    z,c=b['z'],b['c']
    start,tail=[int(np.searchsorted(p,t,'right')) for t in (z,c)]
    mid=p[start:tail].astype(np.uint64)
    dyadic_n=int(mid[-1]//np.uint64(z)).bit_length()
    assert dyadic_n<=12
    cap=b['ambient'][1]-b['ambient'][0]+1
    v=Fraction(b['early_wheel_density'])
    keys=('total','pair_conditioning','pair_specific','global_rough','quotient_phase')
    block={k:[0,0] for k in keys}
    block_shell_count=len(shells)
    for r in shells:
        lo,hi=r['bounds']
        W=hi-lo+1
        stop=int(np.searchsorted(p,isqrt(hi),'right'))
        # Ambient-dense pairs are active throughout this clip and have zero full periods.
        assert int(p[tail])*int(mid[0])>W
        assert min(int(p[stop-1]),cap//int(mid[0]))**2<=lo
        assert (z+1)**3*(c+1)>hi
        odd=(hi+1)//2-lo//2
        density=Fraction(r['T'],odd)
        r['rough_density_over_wheel']=str(density/(2*v))
        r['pair_discrepancy']=[]
        local={k:[0,0] for k in keys}
        for d in range(dyadic_n):
            ps=mid[(mid>=z*(2**d))&(mid<z*(2**(d+1)))]
            if not len(ps):
                continue
            for i,(pairs,a,h) in enumerate(bins(p,ps,pre,tail,stop,W,cap)):
                N,P,*ph=r['pair_histograms'][d][i]
                assert sum(ph[:8])==sum(ph[8:])==N and P<=N<=pairs
                # W/(2pq) is the physical-length expectation on the odd lattice.
                lo_ref,hi_ref=Fraction(W*a,2*Q),Fraction(W*h,2*Q)
                reflo,refhi=2*v*lo_ref,2*v*hi_ref
                measures={
                    'total':(P-refhi,P-reflo),
                    'pair_conditioning':(P-2*v*N,)*2,
                    'pair_specific':(P-density*N,)*2,
                    'global_rough':((density-2*v)*N,)*2,
                    'quotient_phase':(2*v*N-refhi,2*v*N-reflo),
                }
                assert measures['total']==tuple(measures['pair_conditioning'][j]+measures['quotient_phase'][j] for j in (0,1))
                assert measures['pair_conditioning']==tuple(measures['pair_specific'][j]+measures['global_rough'][j] for j in (0,1))
                row={'p_dyadic':d,'pq_over_W_bin':i,'pairs':pairs,
                     'raw_odd_hits':N,'rough_hits':P,'raw_reference':bracket(lo_ref,hi_ref),
                     'raw_partial_excess':bracket(N-hi_ref,N-lo_ref),
                     'hit_mod_pq_zero':N,'odd_hit_offset_eighths':ph[:8],'first_phase_eighths':ph[8:],
                     **{k:bracket(*vals) for k,vals in measures.items()}}
                r['pair_discrepancy'].append(row)
                csv.append({'experiment':'B6-T3-pair-bin','S':b['S'],'shell':r['shell'],
                            **{k:x for k,x in row.items() if not isinstance(x,list)},
                            **{k+'_'+j:str(Fraction(row[k][m],OUT)) for k in keys
                               for m,j in enumerate(('lo','hi'))}})
                for k in keys:
                    for j in (0,1):
                        local[k][j]+=row[k][j]
        assert sum(x['rough_hits'] for x in r['pair_discrepancy'])==r['P_dense']
        r['decomposition']=local
        for k in keys:
            for j in (0,1):
                block[k][j]+=local[k][j]
        del r['pair_histograms']
    total=sum(r['prime_count'] for r in shells)
    b['conditioning_phase_fixed_scale']=OUT
    b['conditioning_phase_signed']=block
    for k,(a,h) in block.items():
        csv.append({'experiment':'B6-T3-decomposition','S':b['S'],'term':k,
                    'lo':str(Fraction(a,OUT)), 'hi':str(Fraction(h,OUT)),
                    'relative_lo':str(Fraction(a,OUT*total)), 'relative_hi':str(Fraction(h,OUT*total))})
    b['quadratic_arcs']=[]
    b['quadratic_arc_columns']=['p','min_weight_num','max_weight_num','arc_num','cap_num','cap_den','residue_length']
    b['quadratic_group_counts']={'p_less_than_24':0,'p_equal_24':0,'p_greater_than_24':0}
    max_ratio=Fraction(0)
    for p0 in mid:
        q=int(p0)
        r=np.zeros(3,dtype=np.int64)
        lib.saw_arc(q,b['first_s'],block_shell_count,r)
        a,h,e=map(int,r)
        s=block_shell_count%q
        cap_num=s*(q-s)*(h-a)
        assert abs(e)*q<=cap_num
        b['quadratic_arcs'].append([q,a,h,e,cap_num,q*q,s])
        vtag='less_than' if q<24 else 'equal' if q==24 else 'greater_than'
        b['quadratic_group_counts']['p_'+vtag+'_24']+=1
        if cap_num:
            max_ratio=max(max_ratio,Fraction(abs(e)*q,cap_num))
    b['maximum_quadratic_arc_tightness']=str(max_ratio)
    csv.append({'experiment':'B6-T3-sawtooth','S':b['S'],'max_tightness':str(max_ratio),
                **b['quadratic_group_counts']})
