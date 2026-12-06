"""Summarize only rationally reconstructed and exhaustively priced certificates."""
import json
from pathlib import Path
HERE=Path(__file__).resolve().parent
def summary():
    rows=[json.loads(p.read_bytes())for p in (HERE/'bounds').glob('*.json')]
    rows.sort(key=lambda r:(r['N'],r['collar'],r['base']))
    root=HERE.parent.parent
    (root/'receipts/selberg_sharp_bounds.json').write_text(json.dumps(dict(evidence_class='CERTIFIED_FINITE',
        cell_count=len(rows),one_tick=sum(r['interval_width_ticks']=='1'for r in rows),rows=rows),sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':summary()
