"""After opening, lift the Ω3 six-pillar bracketing laws across multiples of 3."""
from post_budget import *
from cap_check import fac
def run():
    n=32768;w=2;f=BASE/'post/32768_2_OMEGA3_0.json'
    if f.exists():return
    bl,bh=Bint(n,w);l=n*n;U=l+2*n;ext={}
    # Odd multiples of 3 have no target prime. Factor the complementary rail
    # exclusively within this labeled retrospective control.
    from collections import Counter
    ext=Counter()
    grid=list(range((l//3+1)*3,U+1,3));rem={s:s for s in grid if s%2}
    for p in range(2,n+1):
        if len(divisors(p))!=2:continue
        step=3*p if p!=3 else 3
        for s in range((l//step+1)*step,U+1,step):
            if s not in rem:continue
            while rem[s]%p==0:rem[s]//=p
    for s,r in rem.items():
        if r==1:ext[s]+=1
        else:ext[-(s//r)]+=1
    refs=['heron_OMEGA3_266865.json','heron_OMEGA3_267045.json']
    out={'N':n,'W':2,'universe':'OMEGA3','parameter':0,'evidence_class':'RETROSPECTIVE_CONTROL','lower':'0','upper':'0','complement_laws':refs,'complement':dict(ext)}
    f.write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':seal();run()
