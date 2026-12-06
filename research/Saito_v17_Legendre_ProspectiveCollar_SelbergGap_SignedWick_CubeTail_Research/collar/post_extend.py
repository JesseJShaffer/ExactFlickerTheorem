from post_budget import *
from verify import factor
def ext():
    dest=BASE/'post';nws={}
    for f in sorted(dest.glob('*.json')):
        z=json.loads(f.read_text())
        if 'x_lo' not in z:continue
        if z.get('upper')!='0':continue
        n,w=z['N'],z['W'];ss=[int(k) for k in set(z['x_lo'])|set(z['x_hi']) if int(k)>0]
        if not ss:continue
        nws.setdefault((n,w),[]).append((min(ss),max(ss),f.name))
    for (n,w),refs in nws.items():
        for kind,params in [('BUF',(1,2,4,8,16,32)),('SYM',(2,4,8,16,32,64,128)),('OMEGA3',(0,))]:
            for p in params:
                f=dest/f'{n}_{w}_{kind}_{p}.json'
                if f.exists():continue
                lo,hi,om=interval(n,kind,p)
                for al,ah,src in refs:
                    if lo<al and ah<=hi:
                        if om:
                            z=json.loads((dest/src).read_text())
                            if not all(len(factor(int(k),n))>=om for k in set(z['x_lo'])|set(z['x_hi']) if int(k)>0):continue
                        f.write_text(json.dumps({'N':n,'W':w,'universe':kind,'parameter':p,'evidence_class':'RETROSPECTIVE_CONTROL','lower':'0','upper':'0','zero_from':src},separators=(',',':'))+'\n')
                        break
if __name__=='__main__':seal();ext()
