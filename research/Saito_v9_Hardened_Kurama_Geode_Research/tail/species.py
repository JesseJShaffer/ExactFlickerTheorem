"""Ordered rough factorizations, binary Catalan multiplicities and prime-power correction."""
from math import isqrt

def product_banks(C,h,mask):
    cut=(C+1)**2
    assert (C+1)**5>h
    raw=bytearray(h+1);paid=bytearray(h+1)
    two=bytearray(h+1);three=bytearray(h+1);four=bytearray(h+1)
    tree3=[0]*(h+1);tree4=[0]*(h+1);rows=[]
    rough=[s for s in range(C+1,h//(C+1)+1) if not mask[s]]
    for i,r in enumerate(rough):
        if r*r>h:break
        limit=h//r
        for j in range(i,len(rough)):
            s=rough[j]
            if s>limit:break
            b=r*s;mult=1+int(r!=s)
            rows.append((r,s,b,mult));raw[b]+=1;two[b]+=mult
            if s<cut:
                assert not paid[b];paid[b]=1
    for r,s,b,mult in rows:
        three[b]+=two[s]+int(r!=s)*two[r]
        tree3[b]+=mult*(two[r]+two[s])
    for r,s,b,mult in rows:
        four[b]+=three[s]+int(r!=s)*three[r]
        tree4[b]+=mult*(tree3[r]+two[r]*two[s]+tree3[s])
    # Only prime-power bases up to the square root require a primality decision.
    # Mint them from the same lower factorization counts, in increasing order.
    power=bytearray(h+1);square=isqrt(h)
    for p in range(C+1,square+1):
        if mask[p]:continue
        val=12-6*two[p]+4*three[p]-3*four[p]-power[p]
        assert val in (0,12)
        if val:
            for e in range(2,5):
                k=p**e
                if k>h:break
                assert not power[k];power[k]=12//e
    for b in range(C+1,h+1):
        assert tree3[b]==2*three[b] and tree4[b]==5*four[b]
    return raw,paid,(two,three,four,power)
