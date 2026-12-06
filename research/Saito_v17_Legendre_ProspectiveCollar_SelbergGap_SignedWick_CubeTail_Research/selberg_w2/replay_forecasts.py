"""Reprice the frozen zero-query F3/F4 integer witnesses from raw supported counts."""
import hashlib,zlib
from exact import *
from spectral_forecast import run as spectral_run

def reprice(n,certs):
    s=Support(n);q=s.Q;lo=n*n-2*n;hi=n*n+4*n
    ds0=[]
    for low,high in [(1,n),(lo+1,hi)]:
        for h,fs in domain(n,low,high):
            ds0.append((h,divisors(fs,q),sum(ln(p)[1] for p in fs)))
    rows=[]
    for cert in certs:
        b=cert['base'];den,aa,_,M,H=standard(s,b);rate=int(cert['price_unit']);u=S*den**2
        y={int(d):int(v) for d,v in cert['deficit_dual_ticks']}
        assert all(1<=j<=q for j in y)
        for h,ds,hlog in ds0:
            w=sum(aa.get(d,0) for d in ds)**2 if gcd(h,b)==1 else 0
            cost=max(0,w*(ln(hi)[0]-hlog))
            assert sum(y.get(d,0) for d in ds)*u<=cost*rate,(n,b,h)
        floor=F(M*(ln(s.l)[0]-ln(hi)[1]),u)+F(sum(v*s.row(d) for d,v in y.items()),rate)
        norm=H/(den*den)
        rows.append({'N':n,'base':b,'collar':'BUF(1)','head_profiles_exhaustively_priced':len(ds0),
            'B_safe_lower_ticks_2^-66':str(ticks(floor)),'B_safe_over_H_lower_ticks_2^-66':str(ticks(floor/norm)),
            'certificate_status':'pointwise feasible dual; sharp optimum separately requires a matching primal',
            'proposal':cert['proposal'],'raw_period_max':s.max_period,'target_label_queries':s.target_label_queries,
            'trivial_M_logU_over_H_reference_lower_ticks_2^-66':str(ticks(F(M*ln(s.u)[0],S)/H)),
            'trivial_B_over_H_reference_lower_ticks_2^-66':str(ticks(F(M*(ln(s.l)[0]-ln(s.u)[1]),S)/H))})
    return rows

def verify_witness(rec):
    n=rec['N'];s=Support(n);q=s.Q;db={}
    for low,high in [(1,n),(7*n*n//8+1,9*n*n//8)]:
        for h,fs in domain(n,low,high):db[h]=set(divisors(fs,q))
    a,b=rec['left'],rec['right'];assert db[a]==db[b]
    mass={h:F(int(x),int(y)) for h,x,y in rec['primal']}
    assert min(mass.values())>0 and mass[a]==2 and b not in mass
    board=[F(0) for _ in range(q+1)]
    for h,x in mass.items():
        for d in db[h]:board[d]+=x
    nonhead=set(primes(q))-set(primes(n))
    assert all(board[d]==s.row(d) for d in range(1,q+1) if d not in nonhead)
    dump(ROOT/'selberg_w2'/'identifiability.json',rec)

def main():
    data=json.loads(zlib.decompress((Path(__file__).parent/'forecast_witnesses.dat').read_bytes()))
    verify_witness(data['moment_witness']);out=[];by={}
    for n in (128,256,512,1024,2048,4096,8192,16384,32768):
        group=[v for v in data['models'] if v['N']==n]
        for r in reprice(n,group):
            by[n,r['base']]=r
            if n>=512 and r['base'] in (1,2,6):out.append(r)
    dump(ROOT/'forecasts'/'F3.json',{'id':'F3','evidence_class':'PROSPECTIVE_SEALED','target_label_queries':0,
        'definition':'Certified lower for standard harmonic weights with z=floor(sqrt(2N/b)) in the linear BUF(1) aggregate forbidden-gap model. Global optimum can only improve a feasible dual.','rows':out})
    spectral_run(by)
if __name__=='__main__':main()
