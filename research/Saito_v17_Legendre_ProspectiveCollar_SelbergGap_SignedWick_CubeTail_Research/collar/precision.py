"""Refine dual prices on an approximately active face; verify every column."""
from post_budget import *
from fractions import Fraction as F
from pathlib import Path
from math import lcm
P=1<<135

def executable():
    src=BASE/'refine_solve.cpp'
    exe=Path(tempfile.gettempdir())/('saito_v17_log_interpolation_'+hashlib.sha256(src.read_bytes()).hexdigest()[:16])
    if not exe.exists():
        temp=exe.with_suffix('.'+str(os.getpid()))
        subprocess.run(['g++','-O3','-std=c++17',str(src),'-lgmpxx','-lgmp','-o',str(temp)],check=True);os.replace(temp,exe)
    return exe

def dual_price(a,b,keys,logs,yy,rho,bl,bh,correct):
    viol=0
    for j,s in enumerate(keys):
        t=(sum(yy.get(i,0) for i in a.indices[a.indptr[j]:a.indptr[j+1]])-int(j==0)*P)*SCALE+rho*logs[j][1 if rho>=0 else 0]
        viol=max(viol,t)
    if correct:yy[0]=yy.get(0,0)-(viol+SCALE-1)//SCALE
    else:assert viol==0
    return F(sum(int(v)*yy.get(i,0) for i,v in enumerate(b)),P)+F(rho*(bl if rho>=0 else bh),P*SCALE)

def improve(name):
    z=json.loads((BASE/'post'/name).read_text());n,w,k,p=z['N'],z['W'],z['universe'],z['parameter']
    a,b,rr,keys,nb=matrix(n,w,k,p);bl,bh=Bint(n,w);old=F(z['lower']);ub=F(z['upper'])
    yy={int(i):int(v) for i,v in z['y_ticks66'].items()};eta=int(z['charge_dual_ticks66'])
    lo={int(s):F(t) for s,t in z['x_lo'].items()};hi={int(s):F(t) for s,t in z['x_hi'].items()}
    # Interpolation gives the proxy charge slope from two exact incidence laws.
    ch=[logprice(n,int(key)) for key in keys]
    dc=sum(v*logprice(n,s)[1] for s,v in hi.items())-sum(v*logprice(n,s)[1] for s,v in lo.items())
    tau=hi.get(-1,F())-lo.get(-1,F())
    if tau==0:return
    slope=tau/dc;inds=sorted(yy);index={i:j for j,i in enumerate(inds)}
    near=[]
    for j in range(len(keys)):
        ds=a.indices[a.indptr[j]:a.indptr[j+1]]
        gap=(int(j==0)*QLOG-sum(yy.get(i,0) for i in ds))*SCALE-eta*ch[j][1]
        if abs(gap)*10**7>QLOG*SCALE:continue
        ids=[index[i] for i in ds if i in index]
        near.append(f'{len(ids)} {F(int(j==0))-slope*ch[j][1]} '+' '.join(f'{i} 1' for i in ids))
    free=' '.join(str(F(yy[i],QLOG)) for i in inds)
    txt=f'{len(near)} {len(inds)}\n'+'\n'.join(near)+'\n'+free
    try:cp=subprocess.run([str(executable())],input=txt,encoding='ascii',capture_output=True,timeout=60)
    except subprocess.TimeoutExpired:return
    if cp.returncode:return
    v=list(map(F,cp.stdout.splitlines()));y={i:v[j]*P//1 for j,i in enumerate(inds)};rho=slope*SCALE*P//1
    lower=dual_price(a,b,keys,ch,y,rho,bl,bh,True)
    if lower<=old:return
    assert lower<=ub
    return {'source':name,'lower_ticks66':str(lower*QLOG//1),'upper_ticks66':str(-(-ub*QLOG//1)),
        'row_prices_ticks135':{str(i):str(t) for i,t in y.items() if t},'charge_ticks135':str(rho),'lower':str(lower)}

def run(search=False):
    dst=BASE/'precision_witnesses';dst.mkdir(exist_ok=True)
    cells=json.loads((BASE/'ladder_summary.json').read_text())['cells']
    names=[f"{z['N']}_{z['W']}_{z['universe']}_{z['parameter']}.json" for z in cells if z['budget_status']=='DIRECTED_OPTIMUM_ENCLOSURE']
    names += [f.name for f in sorted((BASE/'post').glob('*_T2b_*.json'))]
    receipt=[]
    for name in names:
        dest=dst/name;z=json.loads((BASE/'post'/name).read_text())
        if search and not dest.exists():
            o=improve(name)
            if o:dest.write_text(json.dumps(o,separators=(',',':'))+'\n')
        if not dest.exists():continue
        o=json.loads(dest.read_text())
        if not search:
            a,b,rr,keys,nb=matrix(z['N'],z['W'],z['universe'],z['parameter']);bl,bh=Bint(z['N'],z['W'])
            ch=[logprice(z['N'],int(s)) for s in keys];y={int(i):int(t) for i,t in o['row_prices_ticks135'].items()}
            lb=dual_price(a,b,keys,ch,y,int(o['charge_ticks135']),bl,bh,False)
            assert lb==F(o['lower'])<=F(z['upper']) and int(o['lower_ticks66'])==lb*QLOG//1 and int(o['upper_ticks66'])==-(-F(z['upper'])*QLOG//1)
        receipt.append({key:o[key] for key in ['source','lower_ticks66','upper_ticks66']})
    (BASE/'precision_results.json').write_text(json.dumps(receipt,separators=(',',':'))+'\n')
    print('precision',len(receipt),'one_tick',sum(int(r['upper_ticks66'])-int(r['lower_ticks66'])<=1 for r in receipt))
if __name__=='__main__':seal();run('--search' in sys.argv)
