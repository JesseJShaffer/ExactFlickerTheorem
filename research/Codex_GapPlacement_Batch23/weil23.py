"""Integer spectral certificates on fixed-support and exact fixed-step principal sections."""
from weil23_columns import *
from weil22_pivots import UNIT, GRID, PREC, eigencert,inverse_sobolev
import json
from fractions import Fraction as Q
from math import floor,ceil
from hashlib import sha256
from copy import deepcopy
DIMS=(128,256,384,512)
ORDERS=dict(Fejer=2,Hann=3,B3=4,Sonine=2)
EIGS=10**44
HIST=json.loads((B21/'weil_high_precision.json').read_bytes())
ROWS={(r['H'],r['M'],r['shape']):r['columns128'] for r in HIST}

def mul(b,w,den):
    vals=[Q(x*y,den) for x in b for y in w]
    return [floor(min(vals)),ceil(max(vals))]

def scalar_lower(proof,cap,raw):
    """Uniform pencil bound from W >= a I, D <= C I uses exact integers."""
    lo=raw['band'][0]
    if lo<=0:
        return proof
    t=lo*GRID//cap-1
    if t<=proof['band'][0]:
        return proof
    assert t<proof['band'][1]
    return dict(band=[t,proof['band'][1]],min_pivot_numerator=(lo*GRID-t*cap)*PREC**2,
                method='ordinary_to_metric',metric_row_upper=cap,direct=proof)

def one(data,wid,m,shape,previous=None):
    wl,wu,unit=wid
    gram=[r[:2] for r in data]
    eye=[[GRID,GRID]]+[[0,0]]*(m-1)
    sb=inverse_sobolev(m,ORDERS[shape],gram[0])
    # Direct integer enclosures of D/w. All D entries are nonnegative Fourier coefficients.
    coerc=[[x*unit//wu,ceil(Q(y*unit,wl))] for x,y in sb]
    mets={'G':gram,'D':sb,'D_over_w':coerc}
    defs={k:eigencert(v,eye) for k,v in mets.items()}
    assert all(v['band'][0]>0 for v in defs.values())
    caps={k:v[0][1]+2*sum(max(abs(x),abs(y)) for x,y in v[1:]) for k,v in mets.items()}
    spectra={}
    for disc,col in zip(DS,COLS):
        wc=[r[2*col:2*col+2] for r in data]
        raw=eigencert(wc,eye)
        answers={'I':raw}
        for k,v in mets.items():
            answers[k]=scalar_lower(eigencert(wc,v),caps[k],raw)
        direct=answers['D_over_w']['band']
        scaled=mul(answers['D']['band'],[wl,wu],unit)
        combined=[max(direct[0],scaled[0]),min(direct[1],scaled[1])]
        assert combined[0]<=combined[1]
        answers['D_over_w']['intersect_scaled_D']=combined
        # Transfer between G and I in either direction when lambda(W,G)>0.
        t=answers['G']['band'][0]*defs['G']['band'][0]//UNIT
        if answers['G']['band'][0]>0 and t>raw['band'][0]:
            raw['transfer_lower']=t
            stronger={'band':[t,raw['band'][1]]}
            if t>0:
                more=scalar_lower(answers['D'],caps['D'],stronger)
                if more['band'][0]>answers['D']['band'][0]:
                    answers['D']=more
                better=mul(answers['D']['band'],[wl,wu],unit)
                combined[0]=max(combined[0],better[0])
        if previous:
            old=previous['spectra'][str(disc)]['D_over_w']['intersect_scaled_D']
            assert combined[0]<=old[1] # minimax on principal sections
        spectra[str(disc)]=answers
    return dict(M=m,shape=shape,width_grid=list(wid),metric_min=defs,metric_row_upper=caps,spectra=spectra)

def baseline(shape,m):
    if m==128: return ROWS[27720,128,shape]
    return [list(map(int,x.split())) for x in (B22/'weil_columns'/f'27720_{m}_{shape}.tab').read_bytes().splitlines()]

def run(replay=False,from_columns=False):
    if not from_columns:
        from weil23_columns import run as generate
        generate(replay)
    iv.prec=123  # same enclosing grid in staged and end-to-end fresh processes
    out=[]
    for key in ('fixed27720',*MODELS):
        for shape in SHAPES:
            prev=None
            for m in DIMS:
                if key!='fixed27720' and m>MODELS[key]:continue
                if key=='fixed27720':
                    data=baseline(shape,m)
                    x,y=ends(iv.ln(I(27720))/(m+2))
                    wid=floor(x*EIGS),ceil(y*EIGS),EIGS
                else:
                    data=read_table(key,shape,m)
                    wid=bounds(key)
                row=one(data,wid,m,shape,prev)
                cap=27720 if key=='fixed27720' else horizon(key,m)
                row.update(model=key,support_ceiling=cap)
                out.append(row)
                if key!='fixed27720':prev=row
            print(key,shape,flush=True)
    data=(json.dumps(dict(unit=UNIT,column_grid=GRID,pivot_denominator=UNIT*GRID*PREC**2,rows=out),
                     sort_keys=True,separators=(',',':'))+'\n').encode()
    put(HERE/'weil23.json',data,replay)
    print('weil23.json',sha256(data).hexdigest(),flush=True)

if __name__=='__main__':
    run('--replay' in sys.argv,'--from-columns' in sys.argv)
