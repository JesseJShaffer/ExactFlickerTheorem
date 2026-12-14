"""Disjoint price reconstruction, relative scores and cross-scale transfers."""
from fractions import Fraction as F
from hashlib import sha256
from scenario import BASES,OFFSETS,encoded
from fits import fit,score
from dual import certify

OLD_PRE='b82f5d0e435612291feaf14563f9da61df36dfa3c0948471924cf776eb837632'
OLD_POST='cfe7d095476bc7fa2cbb14830a6089995c0fb66b3300dac81b86d02c91026118'
CUTS={BASES[0]:(60060,65536),BASES[1]:(120120,)}
NAMES=('prime_j','squarefree_semiprime_j','repeated_prime_j','remaining_squarefree_j')
FAMILIES=('ray','mod6','mod12','species')

def digest(v):return sha256(encoded(v)).hexdigest()
def tables(pred,receipt):
    fore={(r['n'],r['W']):r for r in pred['shells']}
    groups={}
    for r in receipt['physical']:
        base=r['base'];d=r['n']-base;S=r['species_groups']
        assert len(S)==len(r['wings']) and all(len(a)==48 for a in S)
        for sp,wing in zip(S,r['wings']):
            assert all(sum(sp[j::12])==z[0] for j,z in enumerate(wing))
        allcounts=[sum(col) for col in zip(*S)]
        for w in CUTS[base]:
            k=r['cuts'].index(w)+1
            left=[sum(col) for col in zip(*S[:k])];right=[sum(col) for col in zip(*S[k:])]
            assert right==fore[(r['n'],w)]['species_mod12']
            assert [a+b for a,b in zip(left,right)]==allcounts
            groups.setdefault((base,w),{})[d]=(left,right,allcounts)
    return groups

def evaluation(groups,desc,c):
    out=[]
    for (n,w),g in sorted(groups.items()):
        vals={d:[score(desc,c,z) for z in arr] for d,arr in g.items()}
        assert all(h+t==s for h,t,s in vals.values())
        h,t,s=vals[0]
        data={}
        for d in OFFSETS:
            H,T,S=vals[d];difference=S-s
            assert (H-h)+(T-t)==difference
            data[str(d)]={'head':str(H),'tail':str(T),'full':str(S),
                'full_minus_base':str(difference),'tail_minus_base':str(T-t),
                'relative_full':str(difference/s) if s else None}
        dmin=min(vals[d][2]-s for d in OFFSETS[1:])
        out.append(dict(base=n,W=w,shells=data,full_test_min=str(dmin),
             strictly_positive_offsets=sum(vals[d][2]>s for d in OFFSETS[1:])))
    assert all(out[0]['shells'][str(d)]['full']==out[1]['shells'][str(d)]['full'] for d in OFFSETS)
    return out

def old_regression(pred,receipt):
    oldp={k:v for k,v in pred.items() if k not in ('tail_multiray','target_label_queries','shells')}
    oldp['shells']=[{k:y for k,y in row.items() if k!='species_mod12'} for row in pred['shells']]
    assert digest(oldp)==OLD_PRE
    oldr={k:v for k,v in receipt.items() if k in ('evidence_class','physical','conserved_offsets','bilateral')}
    oldr['commitment_sha256']=OLD_PRE
    oldr['physical']=[{k:v for k,v in row.items() if k!='species_groups'} for row in oldr['physical']]
    assert digest(oldr)==OLD_POST
    return {'forecast_sha256':OLD_PRE,'post_sha256':OLD_POST,'bilateral_count':len(oldr['bilateral'])}

def measure(pred,receipt):
    groups=tables(pred,receipt)
    controls=[]
    for label,c in [('parity',[0,1]),('native',[1,0]),('historical',['37/103','66/103'])]:
        controls.append({'price':label,'family':'ray','coefficients':c,'evaluation':evaluation(groups,'ray',c)})
    assert controls[0]['evaluation'][2]['shells']['0']['full']=='878561'
    assert controls[2]['evaluation'][0]['shells']['455']['full_minus_base']=='365331/103'
    source=[]
    for a in pred['tail_multiray']:
        fam=a['family'];c=a['coefficients'];val=evaluation(groups,fam,c)
        trained=next(v for v in val if (v['base'],v['W'])==(a['base'],a['W']))
        assert all(trained['shells'][str(d)]['tail_minus_base']==a['scores'][str(d)] for d in OFFSETS)
        s={d:parts[1] for d,parts in groups[(a['base'],a['W'])].items()}
        cert=certify(s,fam,a)
        source.append(dict(training_base=a['base'],training_W=a['W'],omitted=a['omitted'],upper_certificate=cert,
              family=fam,coefficients=c,tail_training_min=a['training_min'],evaluation=val))
    post=[]
    for base in BASES:
        s={d:p[2] for d,p in groups[(base,CUTS[base][0])].items()}
        for desc in FAMILIES:
            for omitted in (0,455,10):
                a=fit(s,desc,omitted)
                post.append(dict(training_base=base,family=desc,**a,upper_certificate=certify(s,desc,a),evaluation=evaluation(groups,desc,a['coefficients'])))
    return dict(evidence_class='CERTIFIED_FINITE',archived_projection=old_regression(pred,receipt),
        species_order=list(NAMES),unit_controls=controls,source_tail_trained=source,post_full_trained=post)
