"""Pre-opening additive physical-limb check. Preserve all original corridor commitments."""
import json
from pathlib import Path
from hashlib import sha256
from seal import ROOT
def run():
    f3=json.loads((ROOT/'forecasts/F3.json').read_bytes())
    rows=[]
    for r in f3['corridors']:
        m=2;a=0;locks=[];d=r['delta'];L=r['L'];R=r['R']
        for p,j in r['phase_locks']:
            if (10**8+1)*m*p+5*d >=2**256:break
            a+=m*((-j-a)*pow(m,-1,p)%p);m*=p;locks.append([p,j])
        live=[x for x in range(-L+2,R,2) if all(x%p!=j for p,j in locks)]
        from seal import exp_floor,Fraction
        hi=exp_floor(Fraction(d,20))
        rows.append(dict(delta=d,M=m,r0=a,L=L,R=R,k_first=1,k_last=10**8,max_admissible_k=(hi+L-a)//m,phase_locks=locks,interior_uncovered_offsets=live,
             physical_limb_count=(((10**8+1)*m+5*d).bit_length()+63)//64,original_modulus=r['M']))
    receipt=dict(evidence_class='PROSPECTIVE_SEALED',target_label_queries=0,original_commitment='b4d105ef290cf5491186e90f82c7f25a9e6ac77032a9e33a93278dc50748a8c4',
      amendment='Physical 4-limb ceiling checks full translated address including spill. Use restricted rows as canonical four corridors. Original F3 stays pinned for forensic comparison.',corridors=rows)
    value=(json.dumps(receipt,sort_keys=True,indent=2)+'\n').encode();p=ROOT/'forecasts/F3_LIMBS.json'
    if p.exists():assert p.read_bytes()==value
    p.write_bytes(value)
    s=ROOT/'FORECAST_SUPPLEMENT.txt';line=sha256(value).hexdigest()+'  forecasts/F3_LIMBS.json\n'
    if s.exists():assert s.read_text()==line
    s.write_text(line);return sha256(line.encode()).hexdigest()
if __name__=='__main__': print(run())
