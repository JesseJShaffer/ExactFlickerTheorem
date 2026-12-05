from argparse import ArgumentParser
from fractions import Fraction
from math import isqrt, gcd
from pathlib import Path
import json
from character_sets import rough, harmonic_band, Channels, PrimeRanks

HERE=Path(__file__).resolve().parent

def replay():
    base=json.loads((HERE.parent/'reference/legacy_character.json').read_text())
    census=[]
    bands=[]
    for row in base['rough']:
        r=rough(row['D'])
        assert r['species_counts_with_all_factors_split']==row['species_counts_with_all_factors_split']
        assert r['Q3_counts']=={k:v['count'] for k,v in row['Q3_actual_counts_and_moments'].items()}
        w=row['strict_square_subwindow']
        assert r['subwindow']=={'rough':w['rough_addresses'],'split':w['split_Q1_prime_addresses'],'Q3':w['Q3_count']}
        census.append(r)
    census.append(rough(11))
    for row in base['bands']:
        r=harmonic_band(row['D'],16)
        scale=r['scale']
        groups=row['reversal_even_channels']
        assert r['counts']==[g['split_count'] for g in groups]+[g['inert_count'] for g in groups]
        lo,hi=r['split_harmonic_interval']
        slo,shi=row['split_harmonic_ticks']
        assert Fraction(lo,scale)<=Fraction(slo,row['tick'])<=Fraction(shi,row['tick'])<=Fraction(hi,scale)
        assert r['relative_contraction_lower']>0
        bands.append(r)
    for d in [4,7,8,11,15,20,24]:
        ch=Channels(d)
        assert ch.seeds(0)==[0,0,0,0]
        for x in [34,257,510]:
            tab=PrimeRanks(x,ch)
            primes=[p for p in range(5,x+1) if gcd(p,6*d)==1 and all(p%i for i in range(2,isqrt(p)+1))]
            for j in range(1,isqrt(x)+1):
                v=x//j
                assert tab.at(v)==[sum(ch.labels[p%ch.period]==i for p in primes if p<=v) for i in range(4)]
    return {'rough':census,'bands':bands,'band_method':'Exact class cardinalities, endpoint reciprocal weights, sixteen strata'}
if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('--output',type=Path)
    a=p.parse_args()
    out=json.dumps(replay(),indent=2)+'\n'
    if a.output: a.output.write_text(out)
    else: assert out==(HERE/'character_receipt.json').read_text()
    print("Character counts, rank species and harmonic enclosures passed.")
