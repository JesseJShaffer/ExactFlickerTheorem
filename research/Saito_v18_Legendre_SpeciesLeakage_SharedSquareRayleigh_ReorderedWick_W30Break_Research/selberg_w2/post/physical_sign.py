"""Reprice post-opening sign certificates on cells whose first global interval crosses one."""
from separation import *
import os
SIGN=WIT/'physical_sign'

def evaluate_cell(n,b,base_lo,base_hi,mode,spd,cycles):
    j=Joint(n,b);lo,hi=matrix(n,b,j.es);file=SIGN/f'{n}_{b}.dat'
    if mode:
        wt=cone_search(j,[hi],cycles)
        if wt is None:return
        if not admissible(j,wt['x'],wt['den'],spd):return
        cap=certify_upper(j,wt['x'],wt['den'],hi,spd)
        if cap is None:return
        wt['kind']='common'
        if cap<1:
            write_wit(file,wt)
            print(n,b,'NEG',float(cap),flush=True);return
        print(n,b,'upper',float(cap),flush=True)
        if not file.exists() or read_wit(file).get('kind')!='direction':
            write_wit(file,wt)
        common_x,common_den=wt['x'],wt['den']
        wt=discover_direction(n,b,j,lo,wt,cycles)
        if wt is not None:
            wt['common']=dict(x=common_x,den=common_den)
            write_wit(file,wt)
        return
    if not file.exists():
        return dict(N=n,base=b,global_ratio_tick66=[base_lo,base_hi],status='unresolved')
    wt=read_wit(file);kind=wt['kind']
    if kind=='direction':
        v=wt['v'];g=wt['g']
        for c in g['cuts']:j.add_square(c)
        gl,gh=j.price(v,g);ratio=F(bil(v,lo),S*v[0]**2)/gh
        assert ratio>1
        if 'common' in wt:
            common=wt['common'];cap=certify_upper(j,common['x'],common['den'],hi,spd)
            assert cap is not None and cap>=ratio
            base_hi=min(base_hi,-ticks(-cap)) if base_hi is not None else -ticks(-cap)
        return dict(N=n,base=b,global_ratio_tick66=[max(base_lo,ticks(ratio)),base_hi],status='attainable_above_one',selector=v,extra_full_gram_cuts=len(j.cuts),G_joint_ticks=[ticks(gl),-ticks(-gh)])
    assert kind=='common'
    cap=certify_upper(j,wt['x'],wt['den'],hi,spd);assert cap is not None
    upper=min(base_hi,-ticks(-cap)) if base_hi is not None else -ticks(-cap)
    return dict(N=n,base=b,global_ratio_tick66=[base_lo,upper],status='uniform_below_one' if upper<T else 'unresolved',raw_mixed_allocation_admissible=True)

def discover_direction(n,b,j,lo,upperwt,cycles):
    # Find useful directions in both the near-tangent space of the common
    # allocation and of the previously repriced selector. Directions discovered
    # using physical charges are explicitly retrospective.
    if n>4096 or b==1 and n>2048:return None
    old=read_wit(WIT/f'case_{n}_{b}.dat');oldv=old['v']
    for c in old['g']['cuts']:j.add_square(c)
    B=np.array([[u/S for u in r]for r in lo]);J=j.J;fees=np.array([u/S for u,_ in j.lens])
    x=np.array([u/upperwt['den'] for u in upperwt['x']]);G=J.T@(J*(x*fees)[:,None])
    spec,V=eigh(B,G);basis=V[:,-min(6,len(V)):];w0=np.array(oldv)/oldv[0]
    seeds=[w0]
    for v in basis.T[::-1]:
        if abs(v[0])>1e-10:seeds.extend([v/v[0],.5*(w0+v/v[0])])
    def encode(w):return normalized([int(round(y*(1<<26))) for y in w])
    def ev(w):
        v=encode(w);x=j.numeric(v)[0];a=J@w;obj=np.dot(a*a*fees,x)
        val=(w@B@w)/obj
        grad=(2/obj)*(B@w-val*J.T@(a*fees*x));return val,grad
    best,w=0,None
    for z in seeds:
        try:score,_=ev(z)
        except ArithmeticError:continue
        if score>best:best,w=score,z
    if w is None:return None
    for epoch in range(12 if n==2048 and b==2 else 4):
        j.train(encode(w),4)
        for _ in range(15):
            val,grad=ev(w);best=val
            grad[0]=0
            if np.linalg.norm(grad)<1e-12:break
            step=grad/np.linalg.norm(grad)
            for h in (.5,.25,.1,.04,.015,.006,.002):
                u=w+h*step
                try:uu,_=ev(u)
                except ArithmeticError:continue
                if uu>best+1e-10:best=uu;ne=u
            if best<=val+1e-10:break
            w=ne
            if best>1.00001:break
        print(n,b,'direction',epoch,best,flush=True)
        if best>1:
            v=encode(w);(gl,gh),g=j.solve(v);ratio=F(bil(v,lo),S*v[0]**2)/gh
            if ratio>1:
                print(n,b,'POS',float(ratio),flush=True);return dict(kind='direction',v=v,g=g)
    return None

def main():
    p=argparse.ArgumentParser();p.add_argument('--discover',action='store_true');p.add_argument('--cycles',type=int,default=70);p.add_argument('cells',nargs='*')
    a=p.parse_args();seal();rows=[];spd=Inertia()
    try:
        for old in json.loads((ROOT/'receipts/selberg_minimax.json').read_bytes())['rows']:
            n=old['N'];b=old['base'];l,h=old['global_ratio_ticks']
            if a.cells and f'{n},{b}' not in a.cells:continue
            if l>T or h is not None and h<T:continue
            row=evaluate_cell(n,b,l,h,a.discover,spd,a.cycles)
            if row:rows.append(row)
    finally:spd.close()
    if not a.discover and not a.cells:dump(ROOT/'receipts/selberg_physical_sign.json',dict(evidence_class='RETROSPECTIVE_CONTROL',interval_scale=T,rows=rows))
if __name__=='__main__':main()
