"""Certify infinite Gram-symbol floors and finite doubling exponents of the generalized minima."""
from common19 import *
from weil19 import symbol,UNIT,SCALE
from balls16 import *
def run():
    data=read(D/'t3_weil.json');cols=read(D/'t3_weil_columns.json');grams=[]
    for z in cols:
        # Every omitted column vanishes by the measured generator's exact support.
        lim=3*z['spacing']//z['b']+1
        gram=z['gram'][:lim]
        assert all(a==[0,0] or a[0]<=0<=a[1] for a in z['gram'][lim:])
        if len(gram)==1:floor=gram[0][0]*SCALE//UNIT
        else:floor=symbol(gram,[[UNIT,UNIT]]+[[0,0]]*(len(gram)-1))['interval'][0]
        assert floor>0
        grams.append(dict(shape=z['shape'],b=z['b'],spacing=z['spacing'],lower=floor,support_lag=lim-1))
    def rate(prev,curr):
        return outer(iv.ln(hull(*prev)/hull(*curr))/iv.ln(I(2)))
    earlier={};rates=[]
    for z in data:
        key=tuple(z[k] for k in ('d','shape','b','spacing'))
        if key in earlier:
            p=earlier[key];assert z['M']==2*p['M'] and z['mu'][0]<=p['mu'][1]
            rates.append(dict(key=key,M=z['M'],mu_exponent=rate(p['mu'],z['mu']),raw_exponent=rate(p['raw'],z['raw'])))
        earlier[key]=z
    return dict(scale=SCALE,gram=grams,rates=rates)
if __name__=='__main__':run_mode('t3_spectral_laws',run)

