import json
from fractions import Fraction

def norm(x):
    if isinstance(x,Fraction):return [x.numerator,x.denominator]
    if isinstance(x,dict):return {str(k):norm(v) for k,v in x.items()}
    if isinstance(x,(list,tuple)):return [norm(v) for v in x]
    if isinstance(x,(int,str,bool)) or x is None:return x
    raise TypeError(type(x))
def dump(x,f):
    json.dump(norm(x),f,sort_keys=True,indent=2);f.write('\n')
