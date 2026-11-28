from shared import *
from verify_order4 import packets,check,ray,witness,S,X,old
def run():
    out=dict(schema='Batch20RectCert.order4.v1',scale=S,x_scale=X,pi=[old.PL,old.PL+1,old.PU],ray=ray())
    for group,rows in packets().items():
        out[group]=[witness(z['D'],z['mesh']) for z in rows]
    assert check(out)==118
    return out
if __name__=='__main__':emit('order4',run())

