from common20 import *
from verify_cert import fundamental,classnumber,minimal,all_integer_minima,ray,receiver,PL,PU,X,S,primes
def run():
    champs=read(B19/'t3_lean_cert.json')['champions']
    blocks=[[170000000,170000023],[299999984,300000015],[499999976,499999999]]
    extras=set()
    for scale in (170000000,300000000,499990000,10**9,10**10):
        ds=[d for d in range(scale,scale+4096) if d%8==3 and fundamental(d)]
        def score(d):
            # Exact truncated Euler product as a screen. Class numbers of finalists are computed independently.
            z=F(1)
            for p in primes(79):
                chi=-1 if p==2 else pow(-d%p,(p-1)//2,p)
                if chi==p-1:chi=-1
                z*=F(p,p-chi)
            return z
        finalist=sorted(ds,key=lambda d:(score(d),d))[:5]
        extras.update(sorted(finalist,key=lambda d:(F(classnumber(d)**2,d),d))[:2])
    ids={d for l,u in blocks for d in range(l,u+1) if fundamental(d)}|extras|{300000007}
    allrows={}
    for d in sorted(ids):
        allrows[d]=minimal(d)
    base=dict(scale=S,x_scale=X,pi=[PL,PL+1,PU],ray=ray(),orders=[0,2,4],
              mesh_family='powers of two starting at 2, valid index and strictly positive lower endpoints')
    save('t3_m4_lean_cert.json',dict(**base,kind='blocks',blocks=blocks,stress=sorted(extras),records=[allrows[d] for d in sorted(ids)]))
    minimal_rows=all_integer_minima(sorted(set(champs)|{300000007}))
    base['mesh_family']='all integer meshes >=2; every smaller admissible mesh exhaustively rejected'
    records=[minimal_rows[d] for d in sorted(minimal_rows)]
    save('t3_lean_champions_pack.json',dict(**base,kind='champions',records=records,grh51a=receiver(records)))
if __name__=='__main__':run()
