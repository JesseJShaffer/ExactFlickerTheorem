"""Solve from narrow to wide, reusing certified zero primals on supersets."""
import argparse
import json
import warnings
from fractions import Fraction
from pathlib import Path
from scipy.optimize import OptimizeWarning
from receiver import BASE, interval, solve
warnings.filterwarnings('ignore',category=OptimizeWarning)
def write(p,obj):
    p.write_text(json.dumps(obj,separators=(',',':'))+'\n')
def ladder(n,w,selected=False):
    dest=BASE/'witnesses';dest.mkdir(exist_ok=True)
    experiments=[('BUF',p) for p in [1,2,4,8,16,32]]+[('SYM',p) for p in [2,4,8,16,32,64,128]]
    if selected:experiments=[('BUF',4),('SYM',16)]
    experiments.sort(key=lambda z:interval(n,*z)[1]-interval(n,*z)[0])
    experiments.append(('OMEGA3',0)) if not selected else None
    solved=[]
    for kind,p in experiments:
        name=f'{n}_{w}_{kind}_{p}.json';file=dest/name
        if file.exists():
            rec=json.loads(file.read_text())['receipt']
        else:
            lo,hi,om=interval(n,kind,p)
            subset=next((parent for l,h,parent in solved if not om and lo<=l and h<=hi),None)
            if subset:
                rec={'N':n,'W':w,'universe':kind,'parameter':p,'status':'EXACT','minimum':'0','target_label_queries':0}
                write(file,{'receipt':rec,'zero_from':subset})
            else:
                rec,cert=solve(n,w,kind,p,60)
                print(n,w,kind,p,rec.get('minimum',rec['status']),flush=True)
                if cert is not None:write(file,{'receipt':rec,**cert})
        if rec.get('minimum')=='0' and kind!='OMEGA3':
            l,h,_=interval(n,kind,p);solved.append((l,h,name))
if __name__=='__main__':
    import sys
    ladder(int(sys.argv[1]),int(sys.argv[2]),len(sys.argv)>3)
