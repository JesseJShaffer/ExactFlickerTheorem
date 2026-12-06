import json,sys
from pathlib import Path
a=json.load(open(sys.argv[1]));pr=print
pr(len(a['caps']),len(a['linear']),len(a['blocks']),a['price_den'])
pr(*a['caps']);pr(*a['price_hi'])
for rhs,co in a['linear']:pr(rhs,len(co),*(v for row in co for v in row))
for B in a['blocks']:
 m=B['M'];pr(len(m),len(B['features']),*(v for row in m for v in row))
 for j,es in B['features']:pr(j,len(es),*es)
