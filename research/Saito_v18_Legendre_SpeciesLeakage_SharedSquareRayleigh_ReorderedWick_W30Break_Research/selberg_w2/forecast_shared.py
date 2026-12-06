"""Certify a chosen selector, the finite shared LP, and a global prospective outer interval."""
from optimize import *
from caps import selbergcap,wheelcap
import argparse

def price(n,b,kind,disc):
    j=Joint(n,b);path=ROOT/'selberg_w2/witness'/f'{kind}_{n}_{b}.dat'
    if kind=='opt':
        wt=read_wit(path);v=wt['v']
        h=Heads(n,b,j);budget,_=h.cert(v,wt['yp'])
        for c in wt['g']['cuts']: j.add_square(c)
        lo,hi=j.price(v,wt['g'])
    else:
        v=j.stdv
        if disc:
            j.train(v,3);(lo,hi),gs=j.solve(v);write_wit(path,dict(g=gs))
        else:
            gs=read_wit(path)['g']
            for c in gs['cuts']:j.add_square(c)
            lo,hi=j.price(v,gs)
        rec=json.loads((ROOT/'selberg_w2/primal_extra/bounds'/f'{n}_{b}_buf1.json').read_bytes())
        den,_,_,_,H=standard(j.s,b)
        budget=F(int(rec['lower_tick66']),T)*H/(den**2)
    row={'N':n,'base':b,'basis':j.es,'selector_den':str(v[0]),'selector_numerators':[str(t)for t in v],
         'B_safe_lower_tick66':ticks(budget),'G_joint_interval_tick66':[ticks(lo),-ticks(-hi)],
         'ratio_lower_tick66':ticks(budget/hi),'global_optimum_status':'certified achievable lower only',
         'adaptive_gram_cuts':len(j.cuts),'shared_resources':len(j.raw),'target_label_queries':0,'weight_witness':path.name}
    return row,j,budget/hi

def shared(disc=False):
    rows=[];outer=[]
    for n in (128,256,512,1024,2048,4096,8192,16384,32768):
        for b in ((1,2,6,30)if n<=8192 else (6,30)):
            opt=ROOT/'selberg_w2/witness'/f'opt_{n}_{b}.dat'
            methods=['opt'] if opt.exists() else ['std']
            row,j,rat=price(n,b,methods[0],disc);rows.append(row)
            if n<=4096:
                min_g,d=j.floor_for_F4()
                pcap=min(selbergcap(j.s,1),wheelcap(j.s,1,primes(n)))
                hi=1+F(pcap*ln(n*n)[1],S)/min_g
                assert hi>=rat
                outer.append(dict(N=n,base=b,lower_tick66=ticks(rat),upper_tick66=-ticks(-hi),feasible_prime_head_slice=d,prime_upper=pcap,target_label_queries=0))
            print(n,b,methods[0],float(rat),row['G_joint_interval_tick66'][1]-row['G_joint_interval_tick66'][0],flush=True)
    dump(ROOT/'forecasts/F3.json',dict(forecast='F3',evidence_class='PROSPECTIVE_SEALED',target_label_queries=0,rows=rows))
    dump(ROOT/'forecasts/F4.json',dict(forecast='F4',evidence_class='PROSPECTIVE_SEALED',target_label_queries=0,rows=outer,derivation='A feasible mixed mass at one head with amplitude 1 certifies a uniform positive denominator; Bphysical <= Gjoint + Psupported log L; achievable F3 lower.'))
if __name__=='__main__':
    pp=argparse.ArgumentParser();pp.add_argument('--discover',action='store_true');shared(pp.parse_args().discover)
