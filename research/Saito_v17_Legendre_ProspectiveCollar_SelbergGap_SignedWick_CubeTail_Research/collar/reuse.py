"""Extend an exact zero optimum via the same primal and the zero dual."""
from ladder import write
from receiver import BASE, interval
import json
def propagate(n,w):
    dest=BASE/'witnesses'; refs=[]
    for f in sorted(dest.glob(f'{n}_{w}_*.json')):
        c=json.loads(f.read_text());r=c['receipt']
        if r.get('minimum')!='0' or 'x' not in c:continue
        if r['universe']=='OMEGA3':continue
        positive=[int(k) for k,z in c['x'].items() if int(k)>0]
        refs.append((min(positive),max(positive),f.name))
    for kind,params in [('BUF',(1,2,4,8,16,32)),('SYM',(2,4,8,16,32,64,128))]:
        for p in params:
            f=dest/f'{n}_{w}_{kind}_{p}.json'
            if f.exists():continue
            lo,hi,om=interval(n,kind,p)
            src=next((ref for l,h,ref in refs if lo<l and h<=hi),None)
            if src:
                write(f,{'receipt':{'N':n,'W':w,'universe':kind,'parameter':p,'status':'EXACT','minimum':'0','target_label_queries':0},'zero_from':src})
if __name__=='__main__':
    for n in (128,216,256,512,1024,2048,4096,8192,16384,32768):
        for w in (2,6,30):propagate(n,w)
