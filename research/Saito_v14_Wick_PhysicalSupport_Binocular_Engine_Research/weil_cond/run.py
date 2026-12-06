"""Directed conductor-matched one- and two-packet Weil stress tests."""
import argparse
import json
import subprocess
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
from analysis_tools import iv, S, Z, rat, ticks, as_iv, row, local_rows, gamma_moments, arch_price
from arithmetic import prices, source_rows, table_text
from baseline import check as check_v13, chart, eigen, inertia_range, pit, blockcheck, price
from interval_pencil import multiple, add
from analysis_tools import continuous_common
from audit import independent_gamma, pi_count, factors_small

HERE=Path(__file__).resolve().parent
CONDUCTORS=(163,427,643,1007,1451)
LEGACY_SHA='c8554d9daf1b2547c9c10b7fe9837dd1384bdba9c72bf30e60618bfd9424473b'
CS=(F(1,8),F(1,4),F(1,2),F(1))
Q=1<<24

def encode(x):
    return (json.dumps(x,sort_keys=True,separators=(',',':'))+'\n').encode()

def minima(rows):
    return [min(v[0] for v in rows),min(v[1] for v in rows)]

def cone(w,m):
    e=eigen(w,m)
    return {'minima_by_sector':e,'minimum':minima(e),'negative_inertia_by_sector':inertia_range(w)}

def metric_spread(z,c):
    lo=eigen(c,z); neg=eigen(multiple(c,-1),z)
    return {'minima_by_sector':lo,'maxima_by_sector':[[-b,-a] for a,b in neg],
            'ratio_on_central_vector':ticks(as_iv(c[0])/as_iv(z[0]))}

def real_pair(d,theta,weights,w,m):
    # Real Laplace factor of a shifted pole-killed packet in executable units.
    s=iv.mpf(1)/2-rat(theta)/iv.log(d)
    h=iv.log(d)/36; z=s*h/2
    base=h*(s*s-iv.mpf(1)/4)*((iv.exp(z)-iv.exp(-z))/(2*z))**4
    scale=sum((rat(a)*iv.exp(j*h*s) for j,a in weights.items()),Z)
    strength=(base*scale)**2
    p=[strength*(iv.exp(s*h*j)+iv.exp(-s*h*j)) for j in range(15)]
    pair=pit(p)
    test=cone(add(w,pair,-1),m)
    # Physical integer witnesses can be checked without a spectral solver.
    half=None
    if d==1451 and theta==F(1,2) and len(weights)==2:half=[8,15,23,31,39,42,45,46]
    if d==643 and theta==F(1,8) and weights.get(35)==1:half=[2,7,15,25,35,44,50,52]
    if half:
        vec=half+half[-2::-1]
        pos=sum((v*iv.exp((i-7)*h*s) for i,v in enumerate(vec)),Z)
        neg=sum((v*iv.exp((7-i)*h*s) for i,v in enumerate(vec)),Z)
        direct=2*strength*pos*neg
        toeplitz=price([as_iv(v) for v in pair],vec)
        assert direct.a<=toeplitz.b and toeplitz.a<=direct.b
        W=price([as_iv(v) for v in w],vec);M=price([as_iv(v) for v in m],vec)
        residual=W-direct
        assert residual.b<0 and M.a>0
        test['physical_negative_witness']={'vector':vec,'W':ticks(W),'D':ticks(M),
            'P_direct':ticks(direct),'W_minus_P':ticks(residual),'charge_over_metric':ticks(residual/M)}
    return {'c':str(theta),'beta':ticks(s+iv.mpf(1)/2),'P_real_lags':pair,**test}

def autocorrelation(weights):
    lags={}
    for i,a in weights.items():
        for j,b in weights.items():lags[i-j]=lags.get(i-j,F(0))+a*b
    assert all(v==lags[-s] for s,v in lags.items())
    return lags

def expanded_bank(primary,extra):
    both=dict(primary)
    for key,v in extra.items():
        if key not in both:both[key]=v;continue
        a,b,c,ms=both[key];d,e,f,ns=v
        both[key]=(a+d,b+e,c+f,[u+w for u,w in zip(ms,ns)])
    return both

def optional_charts(d,exe,table,primary,control):
    h=iv.log(d)/36;rows=local_rows(h)
    extra,extra_check=source_rows(exe,d,table,extra=True)
    high=sum(x[0]-x[2] for x in extra.values())
    assert high==pi_count(d*d)-pi_count(isqrt(d))
    highpow=sum(x[2] for x in extra.values())
    expected=sum(isqrt(d)<p**e<=d*d for p in factors_small(d) for e in range(2,(d*d).bit_length()+1))
    assert highpow==expected
    allbank=expanded_bank(primary,extra)
    ar=prices(allbank,rows,d,True); moments=gamma_moments(h,True)
    arch={j:arch_price(j,1,h,rows,moments) for j in range(105)}
    c=iv.log(iv.mpf(d)/iv.pi)-iv.euler+iv.pi/2-3*iv.log(2)
    lift=iv.log(iv.pi)+iv.euler+2*iv.log(2)
    result=[]
    for alpha in (F(0),F(1,2),F(1)):
        weights={-45:F(1),45:F(1),-35:alpha,35:alpha}
        lags=autocorrelation(weights)
        def project(seq):
            return [sum((rat(a)*seq(abs(i+t)) for t,a in lags.items()),Z) for i in range(15)]
        G=project(lambda j:row(rows,j)[0])
        A=project(lambda j:arch[j]);R=project(lambda j:ar[j][1])
        m=pit([a+(c+lift)*g for g,a in zip(G,A)])
        W=pit([a+c*g+r for g,a,r in zip(G,A,R)])
        if not alpha:
            for a,b in zip(m+W,control['D0']+control['W']):assert a[0]<=b[1] and b[0]<=a[1]
            continue
        result.append({'alpha':str(alpha),'D0':m,'W':W,'standalone_lower':cone(W,m),
            'secondary_upper':cone(add(multiple(m,2),W,-1),m),'test':real_pair(d,F(1,8),weights,W,m)})
    return {'extra_sentinel_checks':extra_check,'zero_extra_weight_control_lags':30,'extra_bank_primes':high,'extra_bank_higher_powers':highpow,'rows':result}

def chart_v14(r,zeta_ref,two_lobe):
    d=r['D']; f=r['old_and_new'][1]['forms']
    z=f['zeta'];c=f['quadratic']
    diag=[z['D0'],c['D0']]
    # Both matched characters have their own archived metric and physical packet.
    zmatch=zeta_ref
    lower=minima(zmatch['lower_minima_dyadic24']+c['lower_minima_dyadic24'])
    upper=minima(zmatch['upper_minima_dyadic24']+c['upper_minima_dyadic24'])
    cW=c['W'];m=c['D0']
    alternative=cone(add(f['dedekind']['D0'],cW,-1),[ [a//2,-(-b//2)] for a,b in f['dedekind']['D0'] ])
    ref={'lower':c['lower_minima_dyadic24'],'upper':c['upper_minima_dyadic24']}
    h=iv.log(d)/36
    lift=iv.log(iv.pi)+iv.euler+2*iv.log(2)
    az=-iv.log(iv.pi)-iv.euler-iv.pi/2-3*iv.log(2)+lift
    ac=iv.log(iv.mpf(d)/iv.pi)-iv.euler+iv.pi/2-3*iv.log(2)+lift
    assert all(min(v[0] for v in rr)>0 for rr in ref.values())
    basis={-45:F(1),45:F(1)}
    comparisons=[real_pair(d,b,basis,cW,m) for b in CS]
    for t in two_lobe['rows']:
        m0=comparisons[0]['minimum'];m1=t['test']['minimum']
        sign='increases' if m1[0]>m0[1] else 'decreases' if m1[1]<m0[0] else 'unresolved'
        t['versus_single_lobe_c_eighth']=sign
    return {'evidence_class':'CERTIFIED_FINITE','D':d,'h':ticks(h),'shell':r['shell'],
            'all_residues_euler_checked':1451 if d==1451 else 0,'bank_count':r['shell_record_counts'],'bank_digest':r['integer_bank_sha256'],'source_audit':r['independent_source_check'],
            'single_packet_channel_forms':{k:f[k] for k in ('zeta','quadratic','dedekind')},
            'gram_coeff_intrinsic':{'zeta':ticks(az),'quadratic':ticks(ac)},
            'Dchi_over_Dzeta_common_h':metric_spread(*diag),'Dchi_over_Dzeta_matched_h':metric_spread(zmatch['D0'],m),
            'D0_over_G_central':{i:ticks(as_iv(f[i]['D0'][0])/as_iv(f[i]['gram'][0])) for i in ('zeta','quadratic')},
            'matched':{'zeta_fixed_D_for_h':163,'h_zeta':ticks(iv.log(163)/36),'lower':lower,'upper':upper,
                       'deck_W_rational':blockcheck(zmatch['W'],cW),'deck_D0_rational':blockcheck(zmatch['D0'],m),
                       'deck_complement_rational':blockcheck(zmatch['complement'],c['complement'])},
            'standalone':ref,'equal_halves_quadratic_upper':alternative,
            'common_h':{'zeta_lower':minima(z['lower_minima_dyadic24']),'dedekind_lower':minima(f['dedekind']['lower_minima_dyadic24']),
                        'coupled_lower':r['old_and_new'][1]['block_lower_min_dyadic24']},
            'real_pair_tests':comparisons,'two_lobe':two_lobe}

def validate(a):
    assert a['legacy_receipt_sha256']==LEGACY_SHA and len(a['rows'])==5
    standalone_wins=[];swings=[];nonpositive=[];bonus_negative=[];bonus_better=[]
    for d,r in zip(CONDUCTORS,a['rows']):
        assert r['D']==d and r['shell']==[d*d,d*d*d]
        assert r['matched']['lower'][0]>0 and r['matched']['upper'][0]>0,(d,'matched',r['matched'])
        assert len(r['real_pair_tests'])==4
        for v in r['real_pair_tests']:
            assert v['minimum'][0]>0 or v['minimum'][1]<0,(d,'unresolved real pair',v['minimum'])
            if v['minimum'][1]<0:
                assert v['physical_negative_witness']['charge_over_metric'][1]<0
                nonpositive.append((d,v['c']))
        s=minima(r['standalone']['lower']);dd=r['common_h']['dedekind_lower']
        assert s[0]>dd[1] or s[1]<dd[0]
        if s[0]>dd[1]:standalone_wins.append(d)
        if r['equal_halves_quadratic_upper']['minimum'][1]<0:swings.append(d)
        for x in r['two_lobe']['rows']:
            t=x['test']
            assert t['minimum'][0]>0 or t['minimum'][1]<0
            if t['minimum'][1]<0:
                assert t['physical_negative_witness']['charge_over_metric'][1]<0
                bonus_negative.append((d,x['alpha']))
            if x['versus_single_lobe_c_eighth']=='increases':bonus_better.append((d,x['alpha']))
        assert r['matched']['lower']==[2725,2740]
        assert r['two_lobe']['zero_extra_weight_control_lags']==30
        if d==1451:assert r['all_residues_euler_checked']==1451
    assert nonpositive==[(1451,'1/2')] and bonus_negative==[(643,'1')]
    assert len(bonus_better)==5
    assert [d for d in standalone_wins if d!=1451]==[163,1007] and 1007 in swings

def main():
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');p.add_argument('--check',action='store_true');args=p.parse_args()
    out=HERE/'receipt.json'
    if args.check:validate(json.loads(out.read_bytes()));return
    legacy=[];allrows=[]
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/'powers';subprocess.run(['c++','-std=c++17','-O3',str(HERE/'power_bank.cpp'),'-o',str(exe)],check=True)
        table=table_text(); cont=continuous_common()
        for d in CONDUCTORS:
            print('Repricing conductor',d,flush=True)
            data=source_rows(exe,d,table)
            assert d!=1451 or (d%4==3 and d in factors_small(d))
            rec=chart(d,exe,table,cont,data)
            legacy.append(rec)
            alt=optional_charts(d,exe,table,data[0],rec['old_and_new'][1]['forms']['quadratic'])
            fixed=legacy[0]['old_and_new'][1]['forms']['zeta']
            allrows.append(chart_v14(rec,fixed,alt))
    regress={'evidence_class':'CERTIFIED_FINITE','scale':S,'spectral_denominator':Q,'rows':legacy[:4]}
    check_v13(regress);independent_gamma(regress)
    digest=sha256(encode(regress)).hexdigest()
    assert digest==LEGACY_SHA
    result={'evidence_class':'CERTIFIED_FINITE','matrix_denominator':S,'spectral_denominator':Q,
            'legacy_receipt_sha256':digest,'legacy_receipt_bytes':len(encode(regress)),'rows':allrows}
    validate(result);blob=encode(result)
    if args.write:out.write_bytes(blob)
    else:assert out.read_bytes()==blob

if __name__=='__main__':main()
