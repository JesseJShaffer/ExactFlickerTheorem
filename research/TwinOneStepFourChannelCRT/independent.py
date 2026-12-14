"""Separate rational check of the weighted Ch0 correction and both payment policies."""
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path


def reject(s):
    raise ValueError(s)


def read(path):
    return json.loads(path.read_bytes(), parse_float=reject, parse_constant=reject)


def old_column(stage,p,theta):
    n, W = stage["count"],stage["period"]
    lam = theta*F(n*(p-2),W*p)
    scale = int("1"+"0"*40)
    den = num = 1
    for i in range(1,51):
        num = num*lam.numerator
        den = den*lam.denominator*i
        if i == 1:
            total = num
        else:
            total = total*i*lam.denominator + num
    inc = (total*scale)//den
    gains = [0]
    for _ in range(stage["width"]):
        v = gains[-1]
        gains.append(v+inc+v*inc//scale)
    hist = stage["joint_gap_counts"]
    s = sum(gains[x]*c for x,y,c in hist)
    signed = residual = 0
    for x,y,c in hist:
        # Strike at +1 or -1 on the 6k arms. A common translation and
        # multiplication by 6 permute all p incoming copies.
        erased = {(arm - 6*d)%p for arm in (-1,1) for d in (0,x,x+y)}
        v = (n*gains[x]-s)*(n*gains[y]-s)*c
        signed += v
        residual += (6-len(erased))*v
    assert s > 0
    return F((p-6)*signed+residual, (p-2)*n*s*s)


def main():
    assert __debug__
    root = Path(__file__).resolve().parent
    local = read(root/"receipt_onestep.json")
    pin = root.parent/"v3_37A_TwinPrimes_OneStep_Survey1_Lab/receipt_tp_onestep_survey1.json"
    assert sha256(pin.read_bytes()).hexdigest() == local["survey_sha256"]
    pinned = read(pin)["inputs"]
    wake = Path(pinned["wake_bitmap_receipt"])
    assert sha256(wake.read_bytes()).hexdigest() == pinned["wake_bitmap_sha256"]
    stages = read(wake)["cyclic_stages"]
    prev = {y["p"]:x for x,y in zip(stages,stages[1:])}
    checked = 0
    for cell in local["cells"]:
        p = cell["p"]
        z = list(map(F,cell["old_per_EY"]))
        ms = F(cell["shift_per_EY"])
        assert sum(z)-ms == F(cell["covariance_per_EY"])
        if p < 19:
            continue
        ratio = F(cell["energy_ratio"])
        assert old_column(prev[p], p, F(cell["theta"]))*ratio == z[0]
        price = F(cell["stronger_contract"])-F(cell["half_contract"])
        gain = F(cell["pay_nat"])-F(cell["half_pay"])
        assert price < 0 < gain
        assert F(cell["main_nat"]) == F(cell["stronger_contract"])+ms-z[2]-z[3]
        assert F(cell["half_contract"]) > 0 and F(cell["half_pay"]) > 0
        assert F(cell["pay_nat"])-F(cell["pay_ref"]) == F(2,13)*(1-F((p-2)*(p-2),p*p)*ratio)
        assert (F(cell["stronger_contract"])-2*price)/(-2*price) == F(cell["uniform_weight_ceiling"])
        checked += 1
    assert checked == 35
    print("Independent weighted Ch0 residual and rescaling checks PASS 35/35")


if __name__ == "__main__":
    main()
