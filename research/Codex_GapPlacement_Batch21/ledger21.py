"""Deterministic tiered CSV with separate domains, units and input comparisons."""
from shared import *
import csv
import io

def run():
    out=io.StringIO(newline='');w=csv.writer(out,lineterminator='\n')
    w.writerow(['tier','track','carrier_or_input','quantity','value','comparison_or_scope','receipt'])
    def row(t,k,i,q,v,s,p):w.writerow([t,k,i,q,v,s,p])
    for k,q,s in [
        ('T4','disjoint reserve','sum of positive bucket deficits; physical bank conjunction gives exact reserve'),
        ('T4','wheel cancellation','eta/Sodd = eta_cop times outside-prime corrections'),
        ('T4','void intersection','survivors = left_clear + right_clear + both_hit - population'),
        ('T1','chiral Catalan','positive lane masses and exact (2k+1) Abel correction'),
        ('T2','signed phase floor','s>pL and squared surplus required together'),
        ('T3-A','character shift','A=lcm(D,W) preserves both periodic labels'),
        ('T3-A','Mellin pole component','[P(2sigma)-P(2)]/(1-sigma) per normalized ordinary pole'),
        ('T3-B','Gram symbol','w times generator norm times (2 cos(theta)-2 cosh(w/2))^2')]:
        row('A',k,'under stated hypotheses',q,'identity',s,'ARITHMETIC_IDENTITIES_Batch21.md')
    for k,q,s in [
        ('T4','historic/sub-half intersection','all 600 empty; translated cohort is a different physical test'),
        ('T4','anti-shield','wheel phase density and hyperbola model alone give no clipped upper bound'),
        ('T1','G6','four prescribed shells; three distinct levels of source information'),
        ('T2','cutoff','U=2q^3 is the chosen outer edge; square cutoff determines sources'),
        ('T3-A','analytic transfer','Tonelli and the signed one-sided boundary have different pole behavior'),
        ('T3-A','Lean ingestion','integer packets and derivation; character and class-number identifications required'),
        ('T3-B','fixed support','Gram Theta(M^-5); no all-M lower bound on Weil generalized minima')]:
        row('B',k,'scope',q,'bounded inference',s,'REPORT_Codex_GapPlacement_Batch21.md')
    for r in read(HERE/'goldbach.json'):
        for w1,m,co,sat,occ,ex,sat2,delta in r['charts']:
            i=(r['E'],r['d'],r['A'],w1,m)
            row('C','T4',i,'joint reserve',ex,f'B20 {co}; occupied {occ}; saturated {sat} -> {sat2}; original sub-half {r["sub"]}','goldbach.json')
    for r in read(HERE/'matched.json'):
        row('C','T4',(r['E'],r['d'],r['A']),'translated 240/30',r['charts'][2][2] if r['pop'] else '',
            f'population {r["pop"]}; phase-preserving shift {r["shift"]}','matched.json')
    for r in read(HERE/'shield.json')['rows']:
        for k,ledger in enumerate(r['ledger']):
            for j,(T,l,u,cc,clear) in enumerate(ledger):
                row('C','T4',(r['M'],k,j),'stage survivors',clear,f'T={T} left_clear={l} right_clear={u} both_hit={cc}','shield.json')
    g=read(HERE/'cofactor.json')
    for r,c in zip(read(HERE/'legendre.json')['rows'],g):
        for A,v in r['charts'].items():
            row('C','T1',(r['S'],A),'head+cofactor chart floor',sum(c['charts'][A]['capped']),
                f'base H1 {r["historical"]}; lane chart {v["lower"]}; complete owner {c["owner_floor"]}','cofactor.json')
    for r in read(HERE/'whole_shell.json')['rows']:
        row('C','T1',(r['S'],r['A'],r['lane']),'whole-shell count pincer',r['count'],
            f'positive mass bounds {r["mass"]} / 10^70; fixed head {r["head"]}','whole_shell.json')
    for r in read(HERE/'twins.json'):
        for x in r['rows']:
            z=x['carriers'][2]
            row('C','T2',(r['q'],x['p'],*x['ds']),'square-cutoff signed surplus',z['surplus'],
                f'odd {x["carriers"][0]["surplus"]}; through 13 {x["carriers"][1]["surplus"]}; cube {x["carriers"][3]["surplus"]}; secant {z.get("secant")}','twins.json')
    cert=read(HERE/'order4.json')
    for g in ('champions','blocks','deep'):
        for r in cert[g]:
            z=r['endpoint']
            row('C','T3-A',(g,z['D']),'endpoint lower numerators',z['lower'],
                f'mesh {z["mesh"]}; K {r["K"]}; F4/F2 signed margin {r["scalar"]["margin2"]}','order4.json')
    for r in read(HERE/'transport.json')['adaptive']:
        row('C','T3-A',(r['D'],r['medium'],r['operator'],r['threshold']),'Tonelli J interval',r['tonelli'],
            f'k {r["k"]}; critical debit {r["debit"]}; scale 10^9','transport.json')
    for r in read(HERE/'mellin.json')['rows']:
        row('C','T3-A',(r['D'],r['operator'],r['threshold']),'operator-normalized Mellin collar',r['own_mellin'],
            f'pole {r["own_pole_collar"]}; scale 10^9','mellin.json')
    for r in read(HERE/'weil_high_precision.json'):
        for d,z in r['rows'].items():
            row('C','T3-B',(r['H'],r['M'],r['shape'],d),'raw and whitened enclosures',[z['raw'],z['mu']],
                f'Gram {r["gram"]}; scale 10^19','weil_high_precision.json')
    for f,d,n,margin in read(HERE/'fidelity.json')['prefix']['rows']:
        row('C','T3-B',(f,d),'smallest signed node numerator',margin,f'{n} ordered negative nodes','fidelity.json')
    data=out.getvalue().encode();p=HERE/'batch21_summary.csv'
    if '--replay' in sys.argv:assert data==p.read_bytes()
    else:p.write_bytes(data)
    print('batch21_summary',hashlib.sha256(data).hexdigest())
if __name__=='__main__':run()

