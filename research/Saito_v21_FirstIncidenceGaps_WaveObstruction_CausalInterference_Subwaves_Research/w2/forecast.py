"""An independently specified native structural point statistic, without calibration."""
from pathlib import Path
from fractions import Fraction
import json,sys
from phase import floor_row,WHEELS
def text(q):return str(q.numerator)+'/'+str(q.denominator)
def run():
    rows=[];fib=[0,1]
    for _ in range(40):fib.append(sum(fib[-2:]))
    luc=lambda i:fib[i-1]+fib[i+1]
    for g in range(2,541,2):
        allw=[floor_row(w,g) for w in WHEELS]
        # Use a fixed native phase scale to make the statistic directly
        # comparable to the historical 210-anchor analysis.
        c=allw[2]; u=c['min_endpoint_admissible']
        k=2
        while k*(k+1)//2<u:k+=1
        k=max(4,k)
        d2,d3,d5=c['active_depth_2_3_5']
        # A rational position in the first clamped pocket. Excess available
        # strikes, and higher source-clock activations, enter only as markers.
        spare=max(0,c['future_capacity']-u)
        pos=Fraction(1+d3+d5,2+d2+d3+d5+spare)
        tooth=fib[k]+pos*(luc(k-1)-fib[k])
        assert fib[k]<luc(k-1)<fib[k+1]<luc(k)
        floor=max(x['L_min_det'] for x in allw)
        pred=Fraction(floor)*tooth**2
        rows.append(dict(g=g,p_hat=text(pred),L_min_det=floor,W=210,
            argmin=c['min_endpoint_phase'],open_slots=u,gear_index=k,
            pocket_position=text(pos),future_capacity=c['future_capacity'],
            active_square_cube_fifth=[d2,d3,d5]))
    return dict(rows=rows,evidence_class='PROSPECTIVE_SEALED',target_label_queries=0,
        specification='Choose minimum-open admissible 210 phase, lift to first triangular incidence index with triangular(k)>=u and k>=4. Select rational contact position in [F_k,L_(k-1)] from square/cube/fifth activation and excess future capacity. Multiply the deterministic floor by its squared tooth. This uncalibrated score is a prediction, not a bound.',
        controls='Predefined same exact width and [p/2,2p] left endpoints; omit all 71 declared strict/repeat records and the target address. Use nearest ten by absolute distance, breaking ties to the smaller address. Report fewer when the checked search domain is exhausted; any bounded search reports its coverage.',
        comparison='Held out g>154. Score unique widths in census union strict records, scoring repetitions separately only as diagnostics.',
        historical_comparator={'tag':'HISTORICAL_COMPARATOR','log_MAE':'2557/5000','signed_range':['-8619/5000','13449/10000']})
if __name__=='__main__':
    op=Path(sys.argv[1]);op.mkdir(exist_ok=True,parents=True)
    (op/'F2.json').write_text(json.dumps(run(),sort_keys=True,separators=(',',':'))+'\n')
