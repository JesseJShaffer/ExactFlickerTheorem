"""Apply exact windows at the 15 centered shifts of the archived Run 38 grid."""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path
from fourier import discrete_bands
from interval_pencil import add,multiple,rayleigh,sector

HERE=Path(__file__).resolve().parent
DISPLAY=10**14
WINDOWS=['W0','W1','FT1_1/4','FT1_1/3','FT1_1/2','FT1_2/3','FT2_1/4']

def coefficients(name):
    if name=='W0':return [1]*15
    if name=='W1':return [u*(16-u) for u in range(1,16)]
    family,ramp=name.split('_');R=int(8*F(ramp))
    def w(u):
        y=min(u,16-u,R)
        return y*y*(3*R-2*y) if family=='FT1' else y**3*(10*R**2-15*R*y+6*y*y)
    return [w(u) for u in range(1,16)]

def ticks(pair):
    return [pair[0].numerator*DISPLAY//pair[0].denominator,-(-pair[1].numerator*DISPLAY//pair[1].denominator)]

def quad(lags,v,scale):
    lo=hi=0
    for k,(a,b) in enumerate(lags):
        coefficient=sum(v[i]*v[i+k] for i in range(15-k))*(2 if k else 1)
        lower,upper=(a,b) if coefficient>=0 else (b,a)
        lo+=coefficient*lower;hi+=coefficient*upper
    return F(lo,scale),F(hi,scale)

def ratio(a,b):
    assert b[0]>0
    bounds=[x/y for x in a for y in b]
    return min(bounds),max(bounds)

def scaled(pair,s):return tuple(x*s for x in pair)

def paired(energy,W,continuous=False):
    literal_W=scaled(W,F(1,5040));literal_energy=scaled(energy,F(1,5040)) if continuous else energy
    code=ratio(energy,W);literal=ratio(literal_energy,literal_W)
    factor=1 if continuous else 5040
    assert literal==scaled(code,factor)
    row={'band_over_Weil_literal':ticks(literal),'band_over_Weil_code':ticks(code)}
    if energy[0]>0:
        code_recip=ratio(W,energy);literal_recip=ratio(literal_W,literal_energy)
        assert code_recip==scaled(literal_recip,factor)
        row.update(Weil_over_band_literal=ticks(literal_recip),Weil_over_band_code=ticks(code_recip))
    return row

def dense_crosscheck(D,W,bounds):
    # Independently build the 15 physical shift coordinates, before the parity split.
    from mpmath import mp
    with mp.workdps(65):
        def dense(lags):
            return mp.matrix([[mp.mpf(sum(lags[abs(i-j)]))/2 for j in range(15)] for i in range(15)])
        dm=dense(D);wm=dense(W)
        inv=mp.inverse(mp.cholesky(dm))
        values=mp.eigsy(inv*wm*inv.T,eigvals_only=True)
        rho=max(abs(x-1) for x in values)
        assert bounds[0]<=rho*(2**35)<=bounds[1]
        return int(mp.floor(rho*(2**45)))

def compute():
    archive=json.loads((HERE/'v11_input.json').read_text());rows=[];count=0
    for src in archive['charts']:
        D,W=src['operator']['D'],src['operator']['W']
        upper=add(multiple(D,2),W,-1)
        restricted=[]
        for even in (True,False):
            for target in (W,upper):
                restricted.append(rayleigh(sector(target,even),sector(D,even),bits=35))
        gap=min(t[0] for t in restricted),min(t[1] for t in restricted)
        full_rho=[2**35-gap[1],2**35-gap[0]]
        assert gap[0]>0 and full_rho[0]<=src['rho'][1]*32 and 32*src['rho'][0]<=full_rho[1]
        midpoint_check=dense_crosscheck(D,W,full_rho)
        directions=[]
        for d in src['vectors']:
            even=d['sector']=='even'
            for convention in ('generalized','ordinary'):
                v=d[convention]
                results={}
                for name in WINDOWS:
                    a=[x*y for x,y in zip(v,coefficients(name))]
                    assert min(coefficients(name))>0 and a[0]==coefficients(name)[0]*v[0] and a[-1]==coefficients(name)[-1]*v[-1]
                    Wv=quad(W,a,archive['scale']);Dv=quad(D,a,archive['scale'])
                    complement=quad(upper,a,archive['scale'])
                    assert min(Wv[0],Dv[0],complement[0])>0
                    energies=discrete_bands(a,even)
                    bands={k:paired(E,Wv) for k,E in energies.items()}
                    bands['continuous']=paired(quad(src['nyquist'],a,archive['scale']),Wv,True)
                    corr=[sum(x*y for x,y in zip(a,a[k:])) for k in range(15)]
                    # The exact discrete zero-extension translation identity preserves endpoints.
                    translation=[sum(((a[i] if 0<=i<15 else 0)-(a[i-k] if 0<=i-k<15 else 0))**2 for i in range(15+k)) for k in range(15)]
                    assert translation==[2*(corr[0]-c) for c in corr]
                    # The homogeneous ratios can also be read for D-normalized vectors.
                    normalized={k:ticks(ratio(E,Dv)) for k,E in energies.items()}
                    normalized['continuous']=ticks(ratio(quad(src['nyquist'],a,archive['scale']),Dv))
                    residual=add(W,D,-1)
                    perlag=[ticks(tuple(F(x,archive['scale']) for x in sorted((lo*corr[k]*(2 if k else 1),hi*corr[k]*(2 if k else 1))))) for k,(lo,hi) in enumerate(residual)]
                    results[name]={'bands':bands,'energy_over_D_code':normalized,'signed_residual_lag_ticks':perlag,'W_over_D':ticks(ratio(Wv,Dv)),'upper_over_D':ticks(ratio(complement,Dv)),
                                   'autocorrelation':corr,'translation_square_norm':translation}
                    count+=1
                directions.append({'sector':d['sector'],'target':d['target'],'proposal_convention':convention,'windows':results})
        rows.append({'evidence_class':'CERTIFIED_FINITE','D':src['D'],'c':src['c'],'baseline_rho_dyadic30':src['rho'],'full_rho_dyadic35':full_rho,'full_minima_dyadic35':restricted,'independent_full_grid_midpoint_rho_floor_dyadic45':midpoint_check,'directions':directions})
    return {'evidence_class':'CERTIFIED_FINITE','display_denominator':DISPLAY,'window_rules':{k:coefficients(k) for k in WINDOWS},
            'chart_count':len(rows),'tapered_direction_tests':count,'rows':rows,
            'congruence_identity':'Each taper is positive at all 15 physical shifts u=j+1. Invertible simultaneous congruence preserves both generalized spectra and the full optimized two-sided contraction in each reversal sector.'}

def check(r):
    assert r['window_rules']['W1']==[u*(16-u) for u in range(1,16)] and all(min(w)>0 for w in r['window_rules'].values())
    assert len(r['rows'])==35 and r['tapered_direction_tests']==1960
    for row in r['rows']:
        assert len(row['directions'])==8 and row['full_rho_dyadic35'][1]<2**35
        for d in row['directions']:
            assert set(d['windows'])==set(WINDOWS)
            for w in d['windows'].values():
                assert w['W_over_D'][0]>0 and w['upper_over_D'][0]>0
                assert w['bands']['continuous']['band_over_Weil_literal']==w['bands']['continuous']['band_over_Weil_code']
                assert w['translation_square_norm']==[2*(w['autocorrelation'][0]-a) for a in w['autocorrelation']]
                low=w['bands']['B_low']
                assert low['band_over_Weil_literal'][0]<=5040*low['band_over_Weil_code'][1]
                assert 5040*low['band_over_Weil_code'][0]<=low['band_over_Weil_literal'][1]
                if d['sector']=='odd':assert w['bands']['B0']['band_over_Weil_code']==[0,0]

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--check',action='store_true');p.add_argument('--write',action='store_true');a=p.parse_args()
    dest=HERE/'receipt.json'
    if a.check:check(json.loads(dest.read_text()))
    else:
        data=compute();check(data);payload=json.dumps(data,sort_keys=True,separators=(',',':'))+'\n'
        if a.write:dest.write_text(payload)
        else:assert dest.read_text()==payload
