"""Reprice all horizon scores in the inverse parent graph and by explicit square excision."""
from hashlib import sha256
import subprocess,tempfile,json
from pathlib import Path
from forecast import HERE,ROOT,dump
def main():
    sets=json.loads((ROOT/'receipts/wick_chains.json').read_bytes())
    with tempfile.TemporaryDirectory() as td:
        b=Path(td)/'checker';subprocess.run(['g++','-O3','-std=c++17',str(HERE/'chain_check.cpp'),'-o',str(b)],check=True)
        count=0;finger=sha256()
        for a in sets['horizons']:
            for m,*expected in a['exhaustive_integer_M_scores']:
                raw=subprocess.check_output([str(b),str(a['N']),str(m)])
                got=list(map(int,raw.split()))
                assert got==[a['N'],m,*expected],(got,expected)
                finger.update(raw);count+=3
        # All sequence chains are tested at the declared pure-prime head.
        short=0
        for a in sets['chains']:
            raw=subprocess.check_output([str(b),str(a['N']),str(a['M'])])
            assert list(map(int,raw.split()))==[a['N'],a['M'],*[x['head_score'] for x in a['shapes']]]
            finger.update(raw);short+=3
    dump(ROOT/'receipts/wick_chain_independent.json',dict(evidence_class='CERTIFIED_FINITE',
        all_integer_M_horizon_margins=count,sequence_chain_margins=short,expanded_score_sha256=finger.hexdigest(),mismatches=0))
if __name__=='__main__':main()
