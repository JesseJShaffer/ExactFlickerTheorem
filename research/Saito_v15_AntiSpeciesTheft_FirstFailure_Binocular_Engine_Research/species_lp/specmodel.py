"""Exact count-unit species LP in standard form."""
from fractions import Fraction as F
from model import Model,power_data,profiles,prime_log,powers,DEN
from groups import partition

class SpecModel(Model):
    def __init__(self,n,mode,family,fixed=None,track='T2'):
        super().__init__(n,mode,track,'Theta')
        self.family=family;self.fixed=None if fixed is None else F(fixed)
        parts=partition(n,family);self.names=list(parts)
        self.band={d:i for i,g in enumerate(parts.values()) for d in g}
        self.h=[sum((F(2*n,d) for d in g),F()) for g in parts.values()]
        self.cap_count=len(parts);self.nr=self.nb+1+self.cap_count
        self.free=[self.fixed is None or s.startswith('P_pven') for s in self.names]
    def rhs(self,perturb=0):
        return self.b+[self.B+perturb]+[F() if free else self.fixed*h-F(perturb,2) for free,h in zip(self.free,self.h)]
    def col(self,key):
        if key[0]=='C':
            return {self.lrow+1+j:-self.h[j] for j,v in enumerate(self.free) if v}
        return super().col(key)
