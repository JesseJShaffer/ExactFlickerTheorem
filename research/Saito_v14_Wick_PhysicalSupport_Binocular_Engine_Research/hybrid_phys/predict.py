"""Regenerate every null-target LP certificate before any physical label is staged."""
from itertools import product
import json
from verify_case import HERE,T,one
def main():
    rows=[]
    for n,mode,track,cap in product((64,128,256,512),('canonical','physical'),('T0','T1','T2','T2b'),('PW','BandCnt','Theta')):
        p=HERE/'witnesses'/f'{n}_{mode}_{track}_{cap}.json';rows.append(one(p))
    assert len(rows)==96
    (HERE/'prospective.json').write_text(json.dumps({'evidence_class':'CERTIFIED_FINITE','target_label_queries':0,'dyadic_denominator':T,'rows':rows},separators=(',',':'),sort_keys=True)+'\n')
if __name__=='__main__':main()
