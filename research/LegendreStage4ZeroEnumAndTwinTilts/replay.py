"""Exact v3.54B replay. Serialized rational endpoints are [numerator, denominator]."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
import json
from stage_replay import stage
from physical_lifts import rebuild
from twin_replay import (load, build_one, lean_table, evaluate, LABELS, CHANNELS,
                         COST, FLOORS, ROOT, SOURCE, SCALE)


def cell(data,r,args,theta):
    X,cols,two=args
    p,ny,w=r["p"],r["count"],r["width"]
    nx=sum(X.values())
    # Reverse evaluation of the order-50 rational series, including its unit term.
    a=theta*ny/r["period"]
    q=Q(1)
    for i in range(50,0,-1):
        q=1+q*a/i
    tick=int(SCALE*(q-1))
    t=Q(tick,SCALE)
    assert 0<t<=r["max_t"]
    g=[0]
    u=v=1
    for j in range(1,w+1):
        prev=g[-1]
        g.append(prev+tick+tick*prev//SCALE)
        assert (SCALE+prev)*(SCALE+tick)//SCALE==SCALE+g[-1]
        u*=SCALE+tick
        v*=SCALE
        loss=SCALE*(u-v)-v*g[-1]
        assert 0<=loss and loss*int("1"+"0"*20)<=j*SCALE*(u-v)
    delta=[y-x for x,y in zip(g,g[1:])]
    assert delta==sorted(delta) and g[-1]>=tick*w
    ratios,(A,B,cx,cy,V,o)=evaluate(X,cols,two,p,g)
    row=next(m for m in data["tilts"] if m["step"]==r["label"] and Q(m["theta"])==theta)
    assert row["post17"]
    old=[Q(s,ny*nx*nx*SCALE*SCALE) for s in o]
    ex=Q(A,nx*SCALE)
    ey=Q(B,ny*SCALE)*Q(B,ny*SCALE)
    C=Q(cx,nx*nx*SCALE*SCALE)
    Y=Q(cy,ny*ny*SCALE*SCALE)
    dilution=Q(2,p-2)*ex
    merge=Q(V,ny*SCALE)
    full=Q(B,ny*SCALE)-ex
    assert 0<=dilution<=merge<=full
    D=Q((p-2)*(p-2),p*p)*C-old[0]-old[1]
    S=merge*merge-old[2]-old[3]
    values=dict(CX=C,CY=Y,EY=ey,D_no_tail=D,dilution=dilution*dilution,
                ms_2merge_lb=merge*merge,delta_sup_2merge=merge-dilution,
                mshift_sq=full*full,sink_room=S,**{"oldCh"+str(i):v for i,v in enumerate(old)})
    assert all(v==Q(*row["values"][k]) for k,v in values.items())
    assert [Q(a,b)*ey for a,b in ratios]==[D,S,-Y]
    assert all(v*f>ey for v,f in zip((D,S,-Y),FLOORS))
    passed=dict(dilution_beats_23=dilution*dilution>=sum(old[2:]),
                dilution_beats_2=dilution*dilution>=old[2],
                sink_2merge_lb_beats_23=S>=0,sink_2merge_lb_beats_2=merge*merge>=old[2],
                no_tail_contract_pass=D>0)
    assert all(row["passes"][k]==v for k,v in passed.items())
    return dict(theta=theta,t=t,checks=passed,ratios=[Q(a,b) for a,b in ratios])


def serialize(z):
    if isinstance(z,Q):
        return [z.numerator,z.denominator]
    raise TypeError(type(z))


def twin():
    d=load()
    physical=rebuild(d)
    lifts=[]
    failures=[]
    passed=Counter()
    grids=[Q(1,100)]+[Q(i,20) for i in range(1,14)]
    for i,key in enumerate(LABELS):
        r,args=build_one(d,i)
        r["grid"]=[cell(d,r,args,theta) for theta in grids]
        for c in r["grid"]:
            passed.update(c["checks"])
            if not c['checks']['dilution_beats_23']:
                failures.append((key,c["theta"]))
        lifts.append(r)
    regenerated=lean_table(lifts).encode()
    assert regenerated==(ROOT/"Post17TiltCertificates.lean").read_bytes()
    assert len(failures)==13 and passed==dict(dilution_beats_23=57,dilution_beats_2=29,
        sink_2merge_lb_beats_23=70,sink_2merge_lb_beats_2=70,no_tail_contract_pass=70)
    coeff_count=0
    for r in lifts:
        for h in r["boxes"]:
            rows=h.pop("rows")
            coeff_count+=len(rows)
            h["digest"]=sha256(json.dumps(rows,separators=(",",":")).encode()).hexdigest()
    assert coeff_count==1473
    return dict(source_sha256=sha256(SOURCE.read_bytes()).hexdigest(),
        regenerated_lean_sha256=sha256(regenerated).hexdigest(),promotions=lifts,grid_cells=70,
        EFT_ON=dict(noTail=passed["no_tail_contract_pass"],sink23=passed["sink_2merge_lb_beats_23"],
                    sink2=passed["sink_2merge_lb_beats_2"]),
        EFT_OFF=dict(count23=passed["dilution_beats_23"],count2=passed["dilution_beats_2"],
                     failures23=failures),
        lower_after_rounding={key:min(r["boxes"][i]["net"] for r in lifts)
                              for i,key in enumerate(CHANNELS)},uniform_rounding=COST,
        coefficient_pairs=coeff_count,physical=physical)


def main():
    assert __debug__
    a=stage()
    b=twin()
    out=dict(all_checks_ok=True,mission="P4-LEG-V354B-STAGE4-ZERO-ENUM-AND-TWIN-TILTS",
        legendre=a,twin=b,native_operator_receipts=dict(
            generated_stage_4_supports=a["profiles"]["support_count"],
            cap2_lcm_address_lift=sum(s["quotient_lift_checks"] for s in a["samples"]),
            freshGaps_physical=len(a["samples"]),mergeChannel_histograms=len(b["physical"]),
            twoMergeMult_grid_replay=b["grid_cells"],post17_coefficient_pairs=b["coefficient_pairs"]))
    encoded=json.dumps(out,default=serialize,sort_keys=True,indent=2,allow_nan=False)
    assert json.loads(encoded,parse_float=lambda _:(_ for _ in ()).throw(ValueError()))["all_checks_ok"]
    print(encoded)


if __name__=="__main__":
    main()
