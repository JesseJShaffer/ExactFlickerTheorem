"""Commit source-only supported-tree forecasts and algebraic counterexamples."""
import json
from pathlib import Path
from basis import Case,all_cases
from trees import suite
from catalog import produce
HERE=Path(__file__).resolve().parent
def main():
    out={'evidence_class':'CERTIFIED_FINITE','target_label_queries':0,
      'cutoffs':[suite(Case(*k)) for k in all_cases()],'first_failure':produce()}
    (HERE/'prospective.json').write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
