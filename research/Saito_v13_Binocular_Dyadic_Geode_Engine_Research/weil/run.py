"""Build complete shell-aimed character, Dedekind and deck-basis price matrices."""
import argparse
import json
import subprocess
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from mpmath import mp
from analysis_tools import iv,S,Z,rat,ticks,as_iv,local_rows,row,gamma_moments,arch_price,continuous_common,continuous_rows
from arithmetic import source_rows,table_text,prices
from interval_pencil import sector,rayleigh,negative_inertia,mid_radius
from fourier import discrete_bands
from audit import independent_gamma
HERE=Path(__file__).resolve().parent
DS=(163,427,643,1007)

def eigen(W,D):return [rayleigh(sector(W,e),sector(D,e),bits=24) for e in (True,False)]

def inertia_range(lags):
    out=[]
    for e in (True,False):
        mid,delta=mid_radius(sector(lags,e));n=len(mid)
        ends=[negative_inertia([[mid[i][j]+(sign*delta[i] if i==j else 0) for j in range(n)] for i in range(n)]) for sign in (1,-1)]
        assert None not in ends and ends[0]<=ends[1]
        out.append(ends)
    return out

def price(form,v):
    return sum((x*sum(v[i]*v[i+j] for i in range(15-j))*(1 if j==0 else 2) for j,x in enumerate(form)),Z)

def pit(x):return [ticks(v) for v in x]

def bareiss(a):
    b=[r[:] for r in a];sign=1;prior=1
    for k in range(len(b)-1):
        nonzero=next((i for i in range(k,len(b)) if b[i][k]),None)
        if nonzero is None:return 0
        if nonzero!=k:b[k],b[nonzero]=b[nonzero],b[k];sign=-sign
        p=b[k][k]
        for i in range(k+1,len(b)):
            for j in range(k+1,len(b)):
                n=p*b[i][j]-b[i][k]*b[k][j]
                assert n%prior==0;b[i][j]=n//prior
        prior=p
    return sign*b[-1][-1]

def blockcheck(a,b):
    out=[]
    for e in (True,False):
        z=[[sum(p) for p in line] for line in sector(a,e)]
        c=[[sum(p) for p in line] for line in sector(b,e)]
        n=len(z)
        p=[[z[i][j]+c[i][j] for j in range(n)]for i in range(n)]
        m=[[z[i][j]-c[i][j] for j in range(n)]for i in range(n)]
        B=[p[i]+m[i] for i in range(n)]+[m[i]+p[i] for i in range(n)]
        db=bareiss(B);expect=bareiss(z)*bareiss(c)*4**n
        assert db==expect
        # Invert the first principal block by exact fraction arithmetic; independently take its Schur complement.
        P=[[F(x) for x in lin]+[F(x) for x in right] for lin,right in zip(p,m)]
        for i in range(n):
            if P[i][i]==0:
                pick=next(k for k in range(i+1,n) if P[k][i]);P[i],P[pick]=P[pick],P[i]
            pivot=P[i][i];P[i]=[x/pivot for x in P[i]]
            for k in range(n):
                if k!=i and P[k][i]:
                    f=P[k][i];P[k]=[u-f*v for u,v in zip(P[k],P[i])]
        sch=[[p[i][j]-sum(m[i][k]*P[k][n+j] for k in range(n)) for j in range(n)] for i in range(n)]
        den=1
        for rr in sch:
            for v in rr:
                if den%v.denominator:den*=v.denominator
        di=bareiss([[int(v*den) for v in rr] for rr in sch])
        assert db*den**n==bareiss(p)*di
        out.append({'dim':2*n,'char_mid_inertia':[negative_inertia(z),negative_inertia(c)],
                    'deck_mid_inertia':negative_inertia(B),'Schur_residual':0,'det_congruence_residual':db-expect})
    return out

def directions(W,D,e):
    # Decimal midpoint eigensolver proposes, never certifies. Integer vectors freeze the tested direction.
    with mp.workdps(55):
        ws=mp.matrix([[mp.mpf(sum(p))/2 for p in r] for r in sector(W,e)])
        ds=mp.matrix([[mp.mpf(sum(p))/2 for p in r] for r in sector(D,e)])
        inv=mp.inverse(mp.cholesky(ds));E,V=mp.eigsy(inv*ws*inv.T)
        g=inv.T*V[:,0]
        # The sector coordinates have basis lengths sqrt(2), except for the center.
        norm=mp.diag([mp.sqrt(2)]*(7)+([1] if e else []))
        ni=mp.inverse(norm);O,U=mp.eigsy(ni*ws*ni)
        out=[]
        for a in (g,ni*U[:,0]):
            pivot=max(range(len(a)),key=lambda k:abs(a[k]))
            a=a/a[pivot]
            x=[int(mp.nint(a[i]*(1<<40))) for i in range(len(a))]
            v=(x+x[:7][::-1]) if e else (x+[0]+[-t for t in x[::-1]])
            out.append(v)
        return out

def bands(v,even,wl,dl,cl):
    W=price(wl,v);D=price(dl,v); assert D.a>0
    M=abs(W)
    assert M.a>0
    entries={}
    def band(a,label,cont=False):
        raw=(a/M);lit=(a/5040)/(M/5040) if cont else a/(M/5040)
        c=ticks(raw);l=ticks(lit)
        rows={'band_over_absW_code':c,'band_over_absW_literal':l,'energy_over_D_code':ticks(a/D)}
        if cont:assert c==l
        else:assert l[0]<=5040*c[1] and 5040*c[0]<=l[1]
        if a.a>0:
            code=M/a;literal=(M/5040)/(a/5040 if cont else a)
            rows.update(absW_over_band_code=ticks(code),absW_over_band_literal=ticks(literal))
        entries[label]=rows
    for name,p in discrete_bands(v,even).items():band(iv.mpf([rat(p[0]).a,rat(p[1]).b]),name)
    band(price(cl,v),'continuous',True)
    return {'physical_vector':v,'W_over_D':ticks(W/D),'complement_over_D':ticks((2*D-W)/D),'bands':entries}

def realpair(D,h,wide,wl,dl):
    out=[]
    for a,b in ((1,4),(1,2),(1,1)):
        beta=1-rat(F(a,b))/iv.log(D);s=beta-iv.mpf(1)/2
        z=s*h/2
        f=h*(s*s-iv.mpf(1)/4)*((iv.exp(z)-iv.exp(-z))/(2*z))**4
        f2=f*f
        if wide:f2*=2+iv.exp(90*h*s)+iv.exp(-90*h*s)
        pair_lags=[f2*(iv.exp(s*h*i)+iv.exp(-s*h*i)) for i in range(15)]
        pair_min=eigen(pit([w-p for w,p in zip(wl,pair_lags)]),pit(dl))
        for label,v in [('center',[0]*7+[1]+[0]*7),('flat',[1]*15)]:
            V=sum((x*iv.exp(s*(i-7)*h) for i,x in enumerate(v)),Z)
            Vminus=sum((x*iv.exp(-s*(i-7)*h) for i,x in enumerate(v)),Z)
            P=2*f2*V*Vminus
            quoted=price(pair_lags,v)
            assert quoted.a<=P.b and P.a<=quoted.b
            W=price(wl,v)
            out.append({'c':[a,b],'beta':ticks(beta),'vector':label,'P_real_code':ticks(P),'W_code':ticks(W),
                        'P_minus_W_code':ticks(P-W),'P_minus_W_literal':ticks((P-W)/5040),'W_minus_P_minima_dyadic24':pair_min})
    return out

def chart(D,exe,table,continuous):
    h=iv.log(D)/36;rows=local_rows(h)
    bank,bank_checks=source_rows(exe,D,table);ar=prices(bank,rows,D)
    mom=gamma_moments(h)
    arch={k:[arch_price(k,j,h,rows,mom) for j in range(2)] for k in ar}
    psi_half=-iv.euler-2*iv.log(2)
    psiz=-iv.euler-iv.pi/2-3*iv.log(2);psic=-iv.euler+iv.pi/2-3*iv.log(2)
    constants=[-iv.log(iv.pi)+psiz,iv.log(iv.mpf(D)/iv.pi)+psic]
    lift=2*iv.log(iv.pi)-2*psi_half
    assert (sum(constants)-(iv.log(iv.mpf(D)/(4*iv.pi**2))+2*psi_half)).a<=0
    cases=[]
    for wide in (False,True):
        def transform(data,k,t):
            val=data[k][t]
            return 2*val+data[90-k][t]+data[90+k][t] if wide else val
        kernel=[(2 if wide else 1)*row(rows,k)[0] for k in range(15)]
        output={};Wchannels=[];Dchannels=[]
        for j,label in enumerate(('zeta','quadratic')):
            aa=[transform(arch,k,j) for k in range(15)]
            rr=[transform(ar,k,j) for k in range(15)]
            pure=[c+constants[j]*g for c,g in zip(aa,kernel)]
            dd=[a+lift*g/2 for a,g in zip(pure,kernel)]
            ww=[a+r for a,r in zip(pure,rr)]
            Wchannels.append(ww);Dchannels.append(dd)
            output[label]={'gram':pit(kernel),'arch_integral':pit(aa),'Dplus':pit(pure),'R':pit(rr),'D0':pit(dd),'W':pit(ww),
                           'complement':pit([2*d-w for d,w in zip(dd,ww)])}
        wl=[a+b for a,b in zip(*Wchannels)];dl=[a+b for a,b in zip(*Dchannels)]
        wu=pit(wl);du=pit(dl);twou=pit([2*d-w for d,w in zip(dl,wl)])
        cl=continuous_rows(continuous[int(wide)],h)
        output['dedekind']={'W':wu,'D0':du,'complement':twou,'continuous_nyquist':pit(cl)}
        common_metric={}
        for j,key in enumerate(('zeta','quadratic')):
            fair=pit([x/2 for x in dl]);comp=pit([x-w for x,w in zip(dl,Wchannels[j])])
            common_metric[key]={'lower':eigen(output[key]['W'],fair),'upper':eigen(comp,fair)}
        for key in ('zeta','quadratic','dedekind'):
            m=output[key];m['lower_minima_dyadic24']=eigen(m['W'],m['D0'])
            m['upper_minima_dyadic24']=eigen(m['complement'],m['D0'])
            m['negative_inertia_range']={f:inertia_range(m[f]) for f in ('W','D0','complement')}
        selected=[]
        for e in (True,False):
            for target,form in (('lower',wu),('upper',twou)):
                for name,v in zip(('generalized','ordinary'),directions(form,du,e)):
                    selected.append({'evidence_class':'CERTIFIED_FINITE','sector':'even' if e else 'odd','target':target,
                                     'convention':name,**bands(v,e,wl,dl,cl)})
        block=[output[x][m+'_minima_dyadic24'] for x in ('zeta','quadratic') for m in ('lower','upper')]
        scalar=[output['dedekind'][m+'_minima_dyadic24'] for m in ('lower','upper')]
        def worst(sets):
            allx=[pair for s in sets for pair in s];return [min(p[i] for p in allx) for i in range(2)]
        br,sr=worst(block),worst(scalar)
        blk_lo=worst([output[x]['lower_minima_dyadic24'] for x in ('zeta','quadratic')]);scl_lo=worst(scalar[:1])
        fair=worst([common_metric[x][m] for x in ('zeta','quadratic') for m in ('lower','upper')])
        assert br[0]<=sr[1]
        cases.append({'evidence_class':'CERTIFIED_FINITE','aimed':wide,'forms':output,'spectral_directions':selected,
                      'real_pair_dedekind':realpair(D,h,wide,wl,dl),
                      'real_pair_quadratic':realpair(D,h,wide,Wchannels[1],Dchannels[1]),
                      'deck_rational_tests':blockcheck(output['zeta']['W'],output['quadratic']['W']),
                      'block_two_sided_min_dyadic24':br,'scalar_two_sided_min_dyadic24':sr,
                      'block_lower_min_dyadic24':blk_lo,'scalar_lower_min_dyadic24':scl_lo,
                      'alternative_equal_metric_share':{'individual':common_metric,'block_two_sided_min_dyadic24':fair},
                      'strict_block_loss':br[1]<sr[0]})
    summary={str(q):{'all':sum(v[0] for (j,c),v in bank.items() if j>=71 and c==q),
                     'higher':sum(v[2] for (j,c),v in bank.items() if j>=71 and c==q),
                     'one_mod_four':sum(v[1] for (j,c),v in bank.items() if j>=71 and c==q)} for q in (-1,0,1)}
    return {'evidence_class':'CERTIFIED_FINITE','D':D,'independent_source_check':bank_checks,'h':ticks(h),'shell':[D**2,D**3],'shell_record_counts':summary,
            'old_and_new':cases,'integer_bank_sha256':sha256(repr(sorted(bank.items())).encode()).hexdigest()}

def check(a):
    assert a['evidence_class']=='CERTIFIED_FINITE' and len(a['rows'])==4
    for D,r in zip(DS,a['rows']):
        assert r['D']==D and r['shell']==[D**2,D**3] and sum(t['all'] for t in r['shell_record_counts'].values())>0
        old,new=r['old_and_new']
        assert old['aimed'] is False and new['aimed'] is True
        for t in (old,new):
            assert t['strict_block_loss'] and t['block_two_sided_min_dyadic24'][0]>0
            assert len(t['spectral_directions'])==8 and all(x['Schur_residual']==0 for x in t['deck_rational_tests'])
            for v in t['spectral_directions']:
                c=v['bands']['continuous'];assert c['band_over_absW_code']==c['band_over_absW_literal']
                if v['sector']=='odd':assert v['bands']['B0']['band_over_absW_code']==[0,0]
        for tag in ('real_pair_dedekind','real_pair_quadratic'):
            assert len(new[tag])==6
            for case in new[tag]:
                assert all(pair[0]>0 for pair in case['W_minus_P_minima_dyadic24'])
        for o,n in zip(old['real_pair_dedekind'],new['real_pair_dedekind']):
            assert o['P_minus_W_code'][1]<n['P_minus_W_code'][0] or n['P_minus_W_code'][1]<o['P_minus_W_code'][0]

def main():
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');p.add_argument('--check',action='store_true');args=p.parse_args()
    dest=HERE/'receipt.json'
    if args.check:
        archive=json.loads(dest.read_bytes());check(archive);independent_gamma(archive);return
    table=table_text();continuous=continuous_common()
    with TemporaryDirectory() as td:
        exe=Path(td)/'bank';subprocess.run(['c++','-std=c++17','-O3',str(HERE/'power_bank.cpp'),'-o',str(exe)],check=True)
        result={'evidence_class':'CERTIFIED_FINITE','scale':S,'spectral_denominator':1<<24,'rows':[chart(d,exe,table,continuous) for d in DS]}
    check(result);independent_gamma(result);data=json.dumps(result,sort_keys=True,separators=(',',':'))+'\n'
    if args.write:dest.write_text(data)
    else:assert dest.read_text()==data
if __name__=='__main__':main()
