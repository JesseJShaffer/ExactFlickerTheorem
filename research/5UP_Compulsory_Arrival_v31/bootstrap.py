#!/usr/bin/env python3
"""Test whether the conditional block transfer inequality closes recursively.
After 12 seed targets, do not read exact predecessor PA counts in producer.
Allow the early+Newton envelope and known lower PA bank; no new header test.
Actual W read after computation only. Stops at first uncertified target.
"""
from certificate import *
def main():
    P=seed(5039);z=icbrt(E1);out=[];details=[]
    for label,L,U in [('parent',120,600),('child',60,660),('promoted',120,4920)]:
        A=np.arange(L|1,U,2,dtype=np.int64);w=6;nc=(len(A)+w-1)//w;F=pack(native(A,P)&np.isin(A%12,list(R)));M=(1<<len(A))-1
        B=np.arange(E1-int(A[0]),E0-int(A[-1])-1,-2,dtype=np.int64);V=pack(native(B,P));early,power=early_and_powered(B,P,z);S=pack(early&~power)
        elig={e:pack(np.isin((e-A)%12,list(R))) for e in range(0,12,2)};old=[];failed=None
        for t in range(6000):
            E=E0+2*t;e=E%12;cur=F&elig[e];mask=63
            if t<12:
                exact=cur&(V>>(COUNT-1-t));floor=[((exact>>(w*c))&mask).bit_count() for c in range(nc)]
            else:
                floor=[0]*nc
                for h in range(1,5):
                    prev=t-3*h;sh=3*h;ep=(E-6*h)%12;C=F&elig[ep]&(S>>(COUNT-1-prev));src=old[prev];f=[0]*nc
                    # For each old source cell, split into at most two
                    # destinations and subtract all possible hits outside the
                    # particular transferable subset from its certified count.
                    for c,l in enumerate(src):
                        if not l:continue
                        off=c*w;cc=(C>>off)&mask;assert cc.bit_count()>=l
                        for dst in range((off+sh)//w,(off+sh+w-1)//w+1):
                            if dst>=nc:continue
                            bmask=(mask<<(dst*w))&cur;transfer=((bmask>>sh)>>off)&mask
                            f[dst]+=max(0,l-(cc&~transfer).bit_count())
                    floor=[max(a,b) for a,b in zip(floor,f)]
                exact=cur&(V>>(COUNT-1-t));assert all(a<=((exact>>(w*c))&mask).bit_count() for c,a in enumerate(floor))
            old.append(floor);v=sum(floor);details.append(dict(case=label,E=E,seed=t<12,certified=v,actual=exact.bit_count()))
            if t>=12 and v==0:
                failed=E;break
        out.append(dict(case=label,seed_targets=12,subsequent_certified=max(0,len(old)-12-int(failed is not None)),first_uncertified=failed,actual_at_stop=exact.bit_count(),tested=len(old)));print(out[-1],flush=True)
    write('bootstrap_summary.csv',out);write('bootstrap_trace.csv',details)
if __name__=='__main__':main()
