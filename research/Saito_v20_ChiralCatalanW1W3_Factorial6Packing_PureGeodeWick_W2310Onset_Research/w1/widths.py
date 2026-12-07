"""Locate single-lane one-sided zero thresholds with nested integer-width supports."""
import gzip,json,sys
from pathlib import Path
from w1.advanced import solve
from w1.model import matrix,objectives,validate
from w1.lift import exe

def run(n,w,dest):
    prefix=f'{n}_{w}_0_3_1_'
    for obj in (1,2):
        def get(k):
            params=(n,w,0,3,1,k)
            base=prefix+str(k)
            save=dest/(base+'.width'+str(obj))
            data=matrix(exe('geometry'),*params)
            c=objectives(data[3],data[4])[obj]
            for path in (save,dest/(base+'.improved'),dest/(base+'.json')):
                if path.exists():
                    jet=json.loads(path.read_bytes())
                    cert=jet if path==save else jet[obj]
                    if cert is not None:return validate(data,c,*cert)
            cert=solve(data,c,params)
            if cert is None:raise ValueError('unresolved')
            save.write_text(json.dumps(cert,separators=(',',':')))
            return validate(data,c,*cert)
        low=1;high=2
        try:
            while get(high)>0 and high<=512:low=high;high*=2
            if high>512:continue
            while high-low>1:
                mid=(high+low)//2
                if get(mid)>0:low=mid
                else:high=mid
            print(n,w,obj,high,flush=True)
        except Exception as e:print(n,w,obj,'open',repr(e),flush=True)

if __name__=='__main__':
    dest=Path(sys.argv[1])
    for n in map(int,sys.argv[2:]):
        for w in (2,6):run(n,w,dest)
