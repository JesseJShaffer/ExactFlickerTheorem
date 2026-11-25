#!/usr/bin/env python3
"""Test frozen custody under physical donor growth; larger upper hulls without
leaf refinement, same six 12! frames. No current upper PA in producer."""
import custody as c
import math
from collections import Counter
import json

def main():
    H=math.factorial(12);W=math.factorial(11)//4;G=c.Grid(H+6*720+1440);out=[];rr=[];rec=[]
    for width,policy in [(120,'frozen'),(240,'novel'),(720,'novel'),(1440,'novel')]:
        c.WIDTH=width
        frames=[(H+i*720,720,W,720,10000+2000*i,720 if not i else 10000+2000*(i-1)) for i in range(6)]
        case=f'width{width}_{policy}_growth';C,r,s=c.run_case(G,case,frames,policy,None,True);c.audit(G,C,r,s)
        for x in s:x['width']=width
        out+=s;rr+=r
        for x in C.receipts:x['width']=width
        rec+=C.receipts
    c.write('coarseness.csv',out);c.write('coarseness_targets.csv',rr);c.write('coarseness_receipts.csv',rec)
if __name__=='__main__':main()
