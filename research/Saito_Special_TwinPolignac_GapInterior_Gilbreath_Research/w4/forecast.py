"""TP-W4 forecasts using published calibration, without a prime-label provider."""
from decimal import Decimal, localcontext
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
class ForecastSource:
    def __init__(self):
        self.target_label_queries = 0
    def physical_label(self, *address):
        self.target_label_queries += 1
        raise PermissionError("no physical labels in the forecast stage")

def save(i, spec, source):
    assert source.target_label_queries == 0
    spec.update(evidence_class="PROSPECTIVE_SEALED", target_label_queries=source.target_label_queries,
                maximum_divisor_period_requested=0, forecast=f"F{i}")
    path = ROOT / "forecasts" / f"F{i}.json"
    path.parent.mkdir(exist_ok=True)
    path.write_text(json.dumps(spec, indent=2, sort_keys=True) + "\n")

def main():
    source = ForecastSource()
    # Extrapolate the most recent complete decade of the supplied calibration.
    locks = [15, 35, 65, 95]
    pred = locks[-1] + 3*(locks[-1]-locks[-2])
    save(7, dict(model="Recent-decade linear extrapolation from the public 10^3..10^6 calibration. Shock uses the unit slope with the median public intercept.",
                 calibration_lock_rows=locks, lock_1e9_prediction=pred, shock_slope_prediction="1",
                 shock_predictions=[[n,n+12] for n in [50,100,200,500,1000,2000,5000,10000]],
                 prediction_status="Empirical point predictions. The asymptotic slope is OPEN."), source)
    with localcontext() as ctx:
        ctx.prec=65
        n=Decimal(50001)
        # Approximate C2 is a model coefficient; precision of this expression
        # carries no certification of prime counts.
        logx=(n*n).ln()
        tw=2*Decimal("0.6601618")*2*n/logx**2
        champion=2*tw*(-4/logx).exp()
        models={}
        for key,mu in [("twin2",tw),("consecutive6",champion)]:
            tail=mu-(2*mu*Decimal(50000).ln()).sqrt()
            models[key]={"mean_at_first_shell":str(mu.quantize(Decimal(".001"))),
                         "predicted_minimum":int(tail),"certified_trivial_lower":0}
    save(8, dict(model="HL expected counts at the first band shell, Poisson extreme deviation sqrt(2 mu ln(50000)); consecutive gap 6 includes an exp(-4/ln(X)) void factor.",
                 last_zero_predictions={"twin2":122,"consecutive6":29},high_band=[50001,100000], high_band_predictions=models,
                 prediction_status="Statistical point predictions; exact minima are opened separately."), source)
if __name__=="__main__":
    main()
