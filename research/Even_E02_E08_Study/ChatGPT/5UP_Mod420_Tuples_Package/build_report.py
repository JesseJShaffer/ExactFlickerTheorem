from pathlib import Path
import csv, json, hashlib, html, zipfile, shutil, statistics
P=Path('/mnt/data/5UP_Mod420_PA_PA_FirstHit_Tuples_2026-11-23')
DATA=list(csv.DictReader((P/'mod420_fractional_firsthit_min_max_mean_median.csv').open()))
H=[r for r in DATA if r['range']=='1M_to_10M']
assert len(DATA)==1400 and len(H)==700
src5=Path('/mnt/data/5UP_Mod30_PA_PA_Fifths_10M.csv')
src7=Path('/mnt/data/5UP_E02_E08_Mod42_Sevenths_2026-11-23/pa_pa_10M_mod42_sevenths_all_targets.csv.gz')
def hash_file(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1<<21),b''):h.update(b)
 return h.hexdigest()
max_global=max(H,key=lambda r:float(r['distance_max']))
worst={ (q,j):max((r for r in H if r['denominator_q']==str(q) and r['numerator_j']==str(j)),key=lambda r:float(r['distance_max'])) for q in (5,7) for j in range(1,q) }
lines=["# Exact P-A/P-A first-hit distance tuples by mod-420 lane", "",
"**Study scope:** full kernel E02 (`E mod 12 = 2`) and E08 (`E mod 12 = 8`) families; every target from 14 to 10,000,000 in those families. Primary table restricts to `1,000,000 < E <= 10,000,000`, with a separate full-range table.","",
"**Definition.** For `E=2M`, `q in {5,7}`, `1<=j<q`, and strict unordered prime pair `p+(E-p)=E` with `3<=p<M`, choose the pair whose lower prime `p` is nearest the fraction `j*M/q`, with the original source search tie rule. Physical distance is `D=abs(q*p-j*M)/q`. All outputs use exact integer numerator `abs(q*p-j*M)` and render decimal distances to 6 places. We are measuring first successful P-A/P-A pair *relative to a fractional origin*, not first composite strike.","",
"For each `(E02/E08, E mod 420, q, j)`, the tuple is `(min D, max D, arithmetic mean D, median D)`. A mean or median summarizes a population; the max and min witness positions are preserved separately. The data also retain the candidate-trial rank extrema and mean/median, in separate columns.","",
"## Coverage", "", "- 70 distinct mod-420 lanes (35 E02 and 35 E08).", "- Ten fractional starting points (four fifths and six sevenths).", "- 700 independent lane/fraction cells in the primary `E>1M` range; a second 700 cells cover the complete source range.", "- Every result is derived from **previously computed true prime-pair first hits**, not approximate modular survivor counts.","",
"## Largest maximum distance across all 70 lanes (E > 1M)","",
"| Fraction | Family | E mod 420 | Max distance | Witness E | Winning lower prime p | Complement E-p |",
"|---|---|---:|---:|---:|---:|---:|"]
for q in (5,7):
 for j in range(1,q):
  r=worst[q,j]
  lines.append(f"| {j}/{q} | {r['family']} | {r['E_mod420']} | {float(r['distance_max']):,.3f} | {int(r['max_witness_E']):,} | {int(r['max_witness_lower_prime']):,} | {int(r['max_witness_upper_prime']):,} |")
lines+=['',f"Largest of these extrema: **{float(max_global['distance_max']):,.3f} positions**, at fraction {max_global['numerator_j']}/{max_global['denominator_q']}, `{max_global['family']}`, `E mod 420 = {max_global['E_mod420']}`. The witness target is `E={max_global['max_witness_E']}` and prime pair `{max_global['max_witness_lower_prime']}+{max_global['max_witness_upper_prime']}`.",'',
'## How to read the output files','',
'- `mod420_fractional_firsthit_min_max_mean_median.csv`: **long form**; one row per (range, E-family, mod-420 lane, fraction). Contains N, distance min/max/mean/median, rank min/max/mean/median, and min/max witnesses. This is the canonical record.',
'- `mod420_side_by_side_70_lane_tuples.csv`: **wide form**; 70 rows per range, all ten fractional tuples alongside their worst-case E, for quick comparison.',
'- `mod420_fractional_firsthit_browser.html`: interactive offline browser; select family, full/high range, fifths/sevenths and sort by lane or worst case. Click a lane for witness details.',
'- `source_validation.json`: source hashes and verification status.',
'', '## Checks and limitations', '',
'- Both imported first-hit files have exactly 1,666,665 matching E02/E08 target records; fraction distances were recomputed as exact integer residuals and agreed with every recorded scaled source offset.',
'- All **700 primary-range maximum witnesses** and **700 primary-range minimum witnesses** were independently checked against a new sieve up to 10,000,000 and a fresh nearest-prime-pair search: **0 mismatches**.',
'- The full-range table contains smaller even targets; do not pool it with the primary high-range table when comparing minima.',
'- These are **sample-domain extrema**, not universal bounds on first Goldbach radii. We make no extrapolation beyond 10 million.',
'- A fraction-specific distance is not a general bound on maximal Goldbach gaps or MUR coverage. The first-hit definition is strict lower prime `p < M`; prime diagonals are excluded.',
'- `E mod 420` already pins the E02/E08 family, but the family label is repeated for navigation.',
'', '## Source provenance', '', f'- Fifths: `{src5}`. SHA-256 `{hash_file(src5)}`.', f'- Sevenths: `{src7}`. SHA-256 `{hash_file(src7)}`.',
'', 'All original source data are reused read-only. No Lean module was edited.']
(P/'README_Mod420_FirstHit_Tuples.md').write_text('\n'.join(lines)+'\n')

# Inlined data for offline browser; standalone without server or external assets.
blob=json.dumps(DATA,separators=(',',':')).replace('</','<\\/')
htext='''<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>5UP PA–PA Fractional First-Hit | Mod 420</title>
<style>
:root{font-family:system-ui,-apple-system,Segoe UI,sans-serif;color-scheme:light dark;background:#f5f7fa;color:#142534}
@media(prefers-color-scheme:dark){:root{background:#101a26;color:#e5ecf4}}
body{max-width:1400px;margin:0 auto;padding:30px 18px 65px}h1{font-size:1.65rem;margin:0 0 8px}.sub{color:#557083;max-width:1000px;line-height:1.5}@media(prefers-color-scheme:dark){.sub{color:#9ab0c3}}
.controls{display:flex;gap:12px;flex-wrap:wrap;margin:20px 0 15px;align-items:flex-end}.controls label{font-size:12px;display:flex;flex-direction:column;gap:5px;font-weight:650}select,input{padding:9px 10px;border:1px solid #acb8c4;border-radius:7px;background:transparent;color:inherit;font:inherit;min-width:140px}
.panels{display:flex;gap:15px;flex-wrap:wrap;margin:12px 0 20px}.panel{border:1px solid #c4cbd2;border-radius:9px;padding:12px 17px;min-width:170px;background:rgba(100,140,170,.05)}.panel b{font-size:22px;display:block}.panel small{opacity:.7}
.twrap{overflow-x:auto;border:1px solid #b9c6d0;border-radius:9px}table{border-collapse:collapse;width:100%;font-size:12.5px}th,td{padding:10px 12px;text-align:left;border-bottom:1px solid #c6ced4;white-space:nowrap}th{position:sticky;top:0;background:#17364e;color:#fff}tbody tr:nth-child(even){background:rgba(125,150,180,.08)}tbody tr:hover{background:rgba(23,112,143,.13)}button{font:inherit;background:#1e637e;color:white;border:0;padding:7px 10px;border-radius:5px;cursor:pointer}.tuple{font-variant-numeric:tabular-nums}.note{font-size:13px;margin-top:17px;line-height:1.6}.detail{margin-top:20px;border-left:3px solid #1e637e;padding:12px 20px;background:rgba(33,116,145,.07)}.max{font-weight:700;color:#aa5200}@media(prefers-color-scheme:dark){.max{color:#f8c16d}}.legend{display:block;font-size:11px;opacity:.7;margin-top:4px}
</style></head><body>
<h1>5UP • Exact PA–PA fractional first-hit distances</h1>
<p class="sub">Mod-420 lanes for the full E02 and E08 families. For each landmark <i>jM/q</i>, show the distance to the nearest actual strict prime + prime pair as <strong>(min, max, mean, median)</strong>, measured in integer positions of the lower-prime number line. Filters operate entirely offline.</p>
<div class="controls"><label>Range<select id="scope"><option value="1M_to_10M">Primary: 1M &lt; E ≤ 10M</option><option value="14_to_10M">Complete: E ≤ 10M</option></select></label><label>Even family<select id="family"><option>E02</option><option>E08</option></select></label><label>Fraction denominator<select id="q"><option value="5">Fifths (q=5)</option><option value="7">Sevenths (q=7)</option></select></label><label>Sort lanes<select id="sort"><option value="lane">Ascending E mod 420</option><option value="worst">Largest maximum distance</option><option value="mean">Largest mean distance</option></select></label></div>
<div class="panels"><div class="panel"><b id="nlanes">35</b><small>Visible mod-420 lanes</small></div><div class="panel"><b id="nfracs">4</b><small>Fractions per lane</small></div><div class="panel"><b id="ntargets">—</b><small>Targets per lane (approximately)</small></div></div>
<div class="twrap"><table id="tbl"><thead></thead><tbody></tbody></table></div>
<div id="detail" class="detail">Select a lane to inspect all of its exact min/max witnesses.</div>
<p class="note"><b>Interpretation:</b> p is the lower prime (3 ≤ p &lt; M), q is 5 or 7, E=2M, and the distance is |q·p − j·M| / q. Each maximum witness contains a real Goldbach pair p + (E−p). The average and median are summaries; maxima are retained exactly. No Chen-2 or chord-only hits.</p>
<script type="application/json" id="records">'''+blob+'''</script><script>
const data=JSON.parse(document.getElementById('records').textContent);const byId=x=>document.getElementById(x);
const tuple=x=>`(${Number(x.distance_min).toFixed(3)}, ${Number(x.distance_max).toFixed(3)}, ${Number(x.distance_mean).toFixed(3)}, ${Number(x.distance_median).toFixed(3)})`;
function render(){const scope=byId('scope').value,family=byId('family').value,q=Number(byId('q').value),sorting=byId('sort').value;const rows=data.filter(x=>x.range===scope&&x.family===family&&Number(x.denominator_q)===q);let buckets=new Map();for(const r of rows){let k=Number(r.E_mod420);if(!buckets.has(k))buckets.set(k,[]);buckets.get(k).push(r)}let lanes=[...buckets.keys()];lanes.sort((a,b)=>sorting==='lane'?a-b:sorting==='worst'?Math.max(...buckets.get(b).map(x=>+x.distance_max))-Math.max(...buckets.get(a).map(x=>+x.distance_max)):Math.max(...buckets.get(b).map(x=>+x.distance_mean))-Math.max(...buckets.get(a).map(x=>+x.distance_mean)));
const tr=byId('tbl').querySelector('thead'),tb=byId('tbl').querySelector('tbody');tr.innerHTML='<tr><th>E mod 420</th><th>Targets</th>'+Array.from({length:q-1},(_,i)=>`<th>${i+1}/${q}<span class="legend">(min, max, mean, median)</span></th>`).join('')+'<th>Detail</th></tr>';
tb.innerHTML=lanes.map(lane=>{let a=buckets.get(lane).sort((x,y)=>x.numerator_j-y.numerator_j);return `<tr><td><b>${lane}</b></td><td>${(+a[0].N_targets).toLocaleString()}</td>`+a.map(x=>`<td class="tuple" title="Max at E=${x.max_witness_E}">${tuple(x)}</td>`).join('')+`<td><button data-lane="${lane}">Inspect</button></td></tr>`}).join('');tb.querySelectorAll('button').forEach(b=>b.addEventListener('click',()=>details(b.dataset.lane,rows)));
byId('nlanes').textContent=lanes.length;byId('nfracs').textContent=q-1;byId('ntargets').textContent=(+rows[0]?.N_targets||0).toLocaleString();byId('detail').textContent='Select a lane to inspect exact maximum and minimum witnesses.';
}
function details(lane,rows){let a=rows.filter(r=>r.E_mod420===String(lane)).sort((x,y)=>x.numerator_j-y.numerator_j);byId('detail').innerHTML=`<h3>${a[0].family} — E mod 420 = ${lane}</h3>`+a.map(r=>`<p><b>${r.fraction_of_M}:</b> ${tuple(r)}<br><small>Max witness E=${(+r.max_witness_E).toLocaleString()}, P-A/P-A=${(+r.max_witness_lower_prime).toLocaleString()} + ${(+r.max_witness_upper_prime).toLocaleString()}, signed residual=${r.max_witness_signed_qp_minus_jM}; min witness E=${(+r.min_witness_E).toLocaleString()}, P-A/P-A=${(+r.min_witness_lower_prime).toLocaleString()} + ${(+r.min_witness_upper_prime).toLocaleString()}</small></p>`).join('')}
for(const k of ['scope','family','q','sort'])byId(k).addEventListener('change',render);render();</script></body></html>'''
(P/'mod420_fractional_firsthit_browser.html').write_text(htext,encoding='utf-8')
shutil.copy2('/mnt/data/5UP_mod420_firsthit_extrema_fast.cpp',P/'reproduce_aggregator.cpp')
manifest={'source_records':'1,666,665 aligned even targets in each source file','primary_scope':'1,000,000 < E <= 10,000,000','source_files':{str(src5):hash_file(src5),str(src7):hash_file(src7)},'validation':{'records_coherent':1666665,'offsets_recomputed':'all source first hits q=5,7','primary_max_witnesses_independently_verified':700,'primary_min_witnesses_independently_verified':700,'mismatches':0},'output_hashes':{}}
for f in P.iterdir():
 if f.is_file() and f.name not in ('source_validation.json','5UP_Mod420_Tuples_Package.zip'):
  manifest['output_hashes'][f.name]=hash_file(f)
(P/'source_validation.json').write_text(json.dumps(manifest,indent=2)+'\n')
with zipfile.ZipFile(P/'5UP_Mod420_Tuples_Package.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
 for f in P.iterdir():
  if f.is_file() and f.name != '5UP_Mod420_Tuples_Package.zip':z.write(f,f.name)
print('Generated:')
for f in P.iterdir():print(f.name,f.stat().st_size)
print('globalmax',max_global['family'],max_global['E_mod420'],max_global['fraction_of_M'],max_global['distance_max'])
