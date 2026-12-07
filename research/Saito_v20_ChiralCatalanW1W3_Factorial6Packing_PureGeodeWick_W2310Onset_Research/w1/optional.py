"""Optional large donor-collar searches, with deterministic rational admission only."""
from pathlib import Path
import json,sys
from w1.advanced import solve
from w1.model import matrix,objectives
from w1.lift import exe

if __name__=='__main__':
    dest=Path(sys.argv[1])
    for n,w,s,k in [(32768,2,0,4),(16384,6,1,9),(32768,2,1,6),(32768,6,0,5),(32768,6,1,7)]:
        params=(n,w,0,3,s,k)
        d=matrix(exe('geometry'),*params)
        try:
            cert=solve(d,objectives(d[3],d[4])[0],params)
            if cert:(dest/('_'.join(map(str,params))+'.optional')).write_text(json.dumps(cert,separators=(',',':')))
            print(params,'exact' if cert else 'open',flush=True)
        except Exception as e:print(params,repr(e),flush=True)
