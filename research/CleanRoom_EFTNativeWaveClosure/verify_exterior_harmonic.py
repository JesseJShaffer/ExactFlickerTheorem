#!/usr/bin/env python3
"""Exact harmonic bounds and actual prime-terminal residuals on identical cofactor windows."""
from collections import Counter
from fractions import Fraction as Q
import json
from verify_exterior_diagonal import (S, HERE, source_bank, coefficients, pulse,
                                      proper_flicker_rows, profile_from_flicker, tick, CHARTS)


def boxed(n,b,M,H,counts):
    base=H[b*M]-H[M]
    assert b*M<=n
    value=H[n]-H[n//b]
    assert 0<=value-base<=Q(1,M)
    counts['clipped_harmonic_strips']+=1
    return value


def checks(counts,bank):
    heads=range(1,34)
    depths=(1,2,3)
    cuts=range(1,37)
    limit=max(max(heads)*max(heads)*(max(depths)+1),110*max(cuts))
    H=[Q(0)]
    for n in range(1,limit+1):
        H.append(H[-1]+Q(1,n))
    for a in heads:
        for b in heads:
            for M in depths:
                for n in (a*b*M,a*b*M+1,a*b*(M+1)-1):
                    u=boxed(n//a,b,M,H,counts)
                    v=boxed(n,b,M,H,counts)
                    assert abs(u-v)<=Q(1,M)
    samples=[]
    for z in cuts:
        den,c=coefficients(z,bank,counts)
        for v in (16*z,19*z,32*z+1,47*z+2,110*z):
            M=v//(16*z)
            harmonic=1-sum(Q(w,den*d)*H[v//d] for d,w in c.items())
            raw=sum(Q(-sum(w*pulse(d,j) for d,w in c.items()),den*j) for j in range(z+1,v+1))
            bound=Q((2*z.bit_length()+1)*z,M)
            assert raw==harmonic and abs(raw-1)<=bound
            counts['exact_projected_harmonics']+=1
            if v==110*z and z in (1,2,3,4,16,32):
                samples.append([z,v,raw.numerator,raw.denominator])
    return samples


def check_physical(frame,bank,counts):
    n=frame['N']
    L=n*n
    U=L+2*n
    raw=proper_flicker_rows(n,bank)
    # Independent scan of exterior rows, then compare their cofactor
    # transposition with the stored long read and its detached absolute loss.
    terms=[]
    for x,labels in raw.items():
        p,e=profile_from_flicker(x,labels)[-1]
        if p>n:
            assert pulse(p,x) and e==1
            terms.append((x//p,p,tick(p,96)))
    counts['exterior_composite_reads']+=len(terms)
    summaries=[]
    for test in frame['tests']:
        z,V,R=test['Z'],test['V'],test['R']
        den,c=coefficients(z,bank,counts)
        M=V//(16*z)
        assert V==U//(R+1) and M>=1
        lower=upper=0
        pos=neg=0
        wts=[0]*(V+1)
        for m,s in c.items():
            for j in range(1,V//m+1):
                v=j*m
                assert pulse(m,v)
                wts[v]-=s
        for v in range(z+1,V+1):
            w=wts[v]
            lower+=S*w//(v*den)
            upper-=(-S*w)//(v*den)
        for v,p,t in terms:
            if p>R and v>z:
                assert v<=V
                shift=wts[v]*t
                pos+=max(0,shift)
                neg+=max(0,-shift)
        assert (pos-neg)*S//(den*96*2*n)==test['long']
        assert abs((pos-neg))<=pos+neg
        K=z.bit_length()
        err=Q((2*K+1)*z,M)
        assert lower<=upper and lower>=S*(1-err) and upper<=S*(1+err)
        counts['paired_physical_windows']+=1
        summaries.append(dict(Z=z,R=R,V=V,K=K,M=M,harmonic=[lower,upper],
             analytic_error=[err.numerator,err.denominator],EFT_ON=test['long'],
             EFT_OFF=(pos+neg)*S//(den*96*2*n)))
    return dict(N=n,tests=summaries,ruler=frame['ruler'],addressed=frame['addressed'])


def main():
    src=json.loads((HERE/'exterior_diagonal_receipt.json').read_text())
    counts=Counter()
    assert len(src['charts'])==len(CHARTS)
    bank=source_bank(max(f['N'] for f in src['frames']))
    rationals=checks(counts,bank)
    frames=[check_physical(f,bank,counts) for f in src['frames'] if f['N'] in (512,2310,20887,510510)]
    assert len(frames)==4
    data=dict(all_checks_ok=True,frames=frames,exact_sample=rationals,ticks=S,
       native_operator_receipts=counts,operator_map=dict(
          lean=['harmonic_digit_strip','dyadic_harmonic_credit','dyadic_terminal_window'],
          on='Signed composite reads after the two exact cofactor cuts',
          off='Sum of absolute physical charges on the same rows',
          units='Harmonic mass in rational units. Physical values in binary ticks per precision per address.'))
    (HERE/'exterior_harmonic_receipt.json').write_text(json.dumps(data,sort_keys=True,indent=1)+'\n')
    print(counts)


if __name__=='__main__':
    main()

