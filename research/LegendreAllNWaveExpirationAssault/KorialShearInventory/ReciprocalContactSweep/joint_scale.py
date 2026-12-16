"""Price both axes against Z and the signed pair trigger. No numerical primality inputs."""
from sweep import HERE, X, D, MODES, Q, sha256, json
from collections import Counter

def ln_interval(a,b):
    # ln(a/b)=2 sum_{j>=0} t^(2j+1)/(2j+1); retain geometric upper remainder.
    t=Q(a-b,a+b)
    assert 0<t<1
    s=2*sum(t**(2*j+1)/(2*j+1) for j in range(32))
    return s,s+2*t**65/(65*(1-t*t))

def ppm(x):
    return x*10**6//1

def model():
    # Ratio estimates are sensitivity checks under the stated power laws only.
    true=ln_interval(9,8)
    integrated=ln_interval(13,9)
    out={}
    for name,c in [('full_shared',34),('full_decoupled',18)]:
        top=[Q(c,4)*i for i in integrated]
        assert top[0]>1
        out[name]=[ppm(top[0]),ppm(top[1])+1]
    out['prime_model']=[ppm(true[0]),ppm(true[1])+1]
    # Fully discrete tip inequalities. For n>=32768, A=2^(n+4), f=n+4,
    # P0=floor(W/A²), R_D=A^(2k), R_E=A², B=A^8 R_D² R_E².
    # 8 B^7 R_D^4 R_E^2 U <= P^3 since W>=A^(102+36k).
    # 2^(n+1) P0/(2 phi) <= f/A. Moderate strand cost <= 1/6000.
    # f/A decreases and 13*f/A <= 1/100000 after n=32768.
    assert 13*32772*10**5 < 2**32772
    for k in (64,128,256,1024):
        for K in (2,16):
            wide=K==2
            u=2*k if wide else 2
            aperture=70+18*(2*k)+16*u
            assert aperture==3+7*(8+2*(2*k+u))+4*(2*k)+2*u+2+9
            tip=Q(4*K,(K-1)*k)
            base=1-Q(812,1000)-tip-Q(1,100000)-Q(1,6000)
            out[f'tip_{K}_{k}']=dict(aperture=aperture,debit=str(tip),post_moderate_ppm=ppm(base))
            if (K,k)==(16,256):
                assert base>Q(171,1000)
    return out

def get(base,file,key):
    data=(base/file).read_bytes()
    assert sha256(data).hexdigest()+'  '+file in (base/'SHA256SUMS').read_text().splitlines()
    return json.loads(data)[key]

def run():
    scales=model()
    print('power tests, ppm',scales['full_shared'],scales['full_decoupled'],scales['prime_model'])
    cases=[]
    stats=Counter()
    for src,cost,contact in zip(get(X,'receipt_tensor.json','rows'),get(D,'receipt_supply.json','tests'),
                                get(X,'receipt_contacts.json','rows'),strict=True):
        n,t=src['n'],src['t']
        assert (n,t)==(cost['n'],cost['t'])==(contact['n'],contact['t'])
        unit=Q(src['unit'])
        base=contact['physical']
        count=base['N']
        row=dict(n=n,t=t)
        for mode in MODES:
            a,b,c=src[mode],cost[mode]['C'],contact[mode]
            outer=Q(c['outer'],count)
            loss=Q(count-c['N'],count)
            shifted=Q(c['inner']+c['outer']-base['inner']-base['outer'],count)
            Z,E,X0=Q(b['zero'])/unit,Q(a['excess'][1])/unit,Q(b['extra'])/unit
            joint=Q(a['joint_charge'])/unit
            inactive=joint-E
            assert 0<=E<=joint and min(X0,Z)>=0
            reserve=1-loss-Q(c['inner'],count)-outer
            assert reserve-Z+X0==Q(a['limit'])/unit
            # No rebate. Actual moderate cost retained in the finite margin.
            actual=reserve-Z+X0-joint
            simulated=Q(171,1000)-loss-shifted-Z+X0-E
            raw=Q(171,1000)-loss-shifted-Z-E
            if mode!='physical':
                assert actual<=0
            stats[n,mode,'physical_budget']+=int(actual>0)
            stats[n,mode,'frontier']+=int(simulated>0)
            stats[n,mode,'no_credit']+=int(raw>0)
            vals=dict(outer=outer,loss=loss,change=shifted,Z=Z,E=E,unused=X0,moderate=inactive,
                      physical_budget=actual,frontier=simulated,no_credit=raw)
            row[mode]={k:ppm(v) for k,v in vals.items()}
        cases.append(row)
    for n in range(3,7):
        print('stage',n,'tests',sum(r['n']==n for r in cases),
              *[(key,[stats[n,mode,key] for mode in MODES]) for key in ('physical_budget','frontier','no_credit')])
    for r in cases[-2:]:
        print(r['t'],r['physical'])
    assert all(row[mode]['frontier']<0 for row in cases[-2:] for mode in MODES[1:])
    data=dict(scales=scales,rows=cases,all_checks_ok=True,
              native_operator_receipts=dict(common_switch=len(cases),synthetic=2*len(cases),
                 signed_modes=sum(v['modes'] for v in get(X,'receipt_tensor.json','rows'))))
    (HERE/'receipt_joint_scale.json').write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')

if __name__=='__main__':
    assert __debug__
    run()
