#!/usr/bin/env python3
"""v35 immutable upper-cell cardinality custody; no current upper PA labels
in producer. Exact late semiprime COUNT in a complete physical upper cell,
not identities. Native lower PA and smaller cofactor grid. Independent audit
only after all online decisions have frozen. NumPy, pure integer arithmetic."""
from packet import seed,cbrt,lanes,native_bits,independent_sieve,upper_audit,CofactorPrefix,excess
import numpy as np, math, csv, json, time
from pathlib import Path
from collections import Counter, defaultdict
ROOT=Path(__file__).parent
WIDTH=120

def write(name,rows):
    if not rows:return
    with (ROOT/name).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)

class Grid:
    def __init__(self,maxE):
        self.z=cbrt(maxE);self.P=seed(math.isqrt(maxE)+1)
        self.p=np.array(self.P,dtype=np.int64);self.p2=self.p*self.p
        self.early=self.p[self.p<=self.z];self.late=self.p[self.p>self.z]
        self.inv=np.array([pow(int(p),-1,12) for p in self.late],np.int64)
        self.bits=native_bits(max(maxE//(self.z+1)+1,30000),self.P)
        self.tab=CofactorPrefix(self.bits,12);self.maxE=maxE
        assert np.array_equal(self.bits,independent_sieve(len(self.bits)-1))
    def cell(self,key):
        # Full cell is immutable across targets; clip only at fixed grid horizon.
        k,r=key;lo=k*WIDTH;hi=min((k+1)*WIDTH-1,self.maxE)
        l=lo+(r-lo)%12;h=hi-(hi-r)%12
        x=np.arange(l,h+1,12,dtype=np.int64);assert len(x)>0 and x[0]>self.z and all(math.gcd(int(b),12)==1 for b in x)
        # Square-depth and early proper source pulses, independent of PA labels.
        N=np.any(x[None,:]%self.p2[:,None]==0,axis=0)
        K=np.any((x[None,:]%self.early[:,None]==0)&(x[None,:]>=self.early[:,None]**2),axis=0)&~N
        S=x[~(N|K)]
        p=self.late;low=np.maximum(p+1,(l+p-1)//p);high=h//p
        q=self.tab.count(low,high,(r*self.inv)%12)
        C=int(q.sum());assert C<=len(S)
        # Unique p<q and both >z, hence exact late count on WHOLE upper cell.
        return S,C,int(N.sum()),int(K.sum()),len(x)

class Custody:
    def __init__(self,grid,case):self.grid=grid;self.case=case;self.cells={};self.receipts=[];self.stats=Counter()
    def query(self,key,E,frame):
        assert key not in self.cells
        S,C,N,K,n=self.grid.cell(key);self.cells[key]=(S,C,E,frame)
        self.receipts.append(dict(case=self.case,frame=frame,first_E=E,block=key[0],rail=key[1],slots=n,K=K,N=N,clear=len(S),late=C,prime_count=len(S)-C,clear_addresses=';'.join(map(str,S))))
        self.stats['cells']+=1
    def floor(self,key,T):
        if key not in self.cells:return 0
        S,C,_,_=self.cells[key]
        # T is the actual reflected lower PA bank in this upper bin.
        return max(0,sum(int(x) in T for x in S)-C)

def groups(E,A):
    out=defaultdict(set)
    for b in E-A:
        b=int(b);out[b//WIDTH,b%12].add(b)
    return out

def run_case(grid,name,frames,policy='novel',packet=None,strict=True):
    """frames=(H,delta,W,L,U,newlo). All legal admitted lower addresses may
    reuse stored receipts; novel policy queries only bins hit by new band.
    The base uses its entire declared bank; optional packet controls base.
    Policies 'novel','any','frozen'. No oracle seeds or exact witnesses."""
    C=Custody(grid,name);rows=[];summ=[];previous_U=None
    for frame,(H,delta,W,L,U,newlo) in enumerate(frames):
        A=np.flatnonzero(grid.bits[L:U])+L;A=A[np.isin(A%12,[1,5,7,11])]
        if strict:assert W<=H and L>=delta and U<=W-delta
        if frame and policy=='novel':assert newlo>=previous_U
        before=len(C.cells);rr=[]
        for E in range(H+2,H+delta+1,2):
            e=E%12;D=A[np.isin(A%12,[a for a,b in lanes(e)])];assert len(D) and max(D)<=E//2
            if packet is not None and frame==0:D=D[np.isin(D,packet[e])]
            if strict:
                s=(E-H-2)//2;j=(H-1-(E-D))//2
                assert np.all(j>=0) and np.all(2*j+1<=H) and np.all(3+2*(s+j)==D) and np.all(H-1-2*j==E-D)
                assert np.all(E-D>H-W+delta) and np.all(E-D<=H)
            G=groups(E,D);f0=sum(C.floor(k,T) for k,T in G.items());f=f0;nq=0;newfloor=0;merged=0;old_same=0
            # Same receipt from an earlier frame vs this frame's receipts.
            seam=sum(C.floor(k,T) for k,T in G.items() if k in C.cells and C.cells[k][3]<frame)
            if not f:
                fresh=D[D>=newlo] if policy=='novel' and frame else D
                if policy=='frozen' and frame:fresh=np.array([],np.int64)
                F=groups(E,fresh)
                # Prioritize physical group occupancy only; do not know upper labels.
                for k,Tn in sorted(F.items(),key=lambda kv:(-len(kv[1]),kv[0])):
                    if k in C.cells:continue
                    C.query(k,E,frame);nq+=1;f+=C.floor(k,G[k]);newfloor+=C.floor(k,Tn)
                    if f:break
                if f and not newfloor:merged=1
            # Reanchoring custody: physical b is unchanged under reset.
            if frame and strict:
                prevH=frames[frame-1][0];dH=H-prevH
                for k,T in G.items():
                    if k not in C.cells or C.cells[k][3]>=frame:continue
                    for b in C.cells[k][0]:
                        if int(b) not in T or b>prevH-1:continue
                        j0=(prevH-1-int(b))//2;j1=(H-1-int(b))//2
                        assert j0>=0 and j1==j0+dH//2 and H-1-2*j1==int(b);C.stats['seam_address_checks']+=1
            # Independent factorial head lock, when H_base is actual 12!.
            locked=0
            if name.startswith('fact12'):
                dist=D-(E-math.factorial(12));head=np.zeros(len(D),bool)
                for p in (5,7,11):
                    hit=dist%p==0;assert np.all((E-D[hit])%p==0) and np.all(E-D[hit]>=p*p);head|=hit
                locked=int(head.sum());C.stats['factorial_head_incidences']+=len(D)
            rr.append(dict(case=name,frame=frame,H=H,Delta=delta,W=W,L=L,U=U,newlo=newlo,E=E,family=f'E{e:02}',donors=len(D),due_floor=f0,seam_floor=seam,new_cells=nq,new_only_floor=newfloor,merged_repair=merged,floor=f,locked_head=locked))
        rows+=rr;summ.append(dict(case=name,frame=frame,H=H,L=L,U=U,newlo=newlo,targets=len(rr),due=sum(r['due_floor']>0 for r in rr),seam=sum(r['seam_floor']>0 for r in rr),fresh=sum(r['due_floor']==0 and r['floor']>0 for r in rr),fresh_only=sum(r['new_only_floor']>0 for r in rr),merged=sum(r['merged_repair'] for r in rr),certified=sum(r['floor']>0 for r in rr),new_cells=len(C.cells)-before,cumulative_cells=len(C.cells),excess=excess(np.array([r['floor']>0 for r in rr]))))
        previous_U=U
        print(name,frame,[(k,summ[-1][k]) for k in ('targets','due','seam','fresh','certified','new_cells','excess')],flush=True)
    # Return entire frozen state for independent audit. Never feed audited
    # labels or counts back into any future online decision.
    return C,rows,summ

def audit(grid,C,rows,summ,packet=None):
    # Independent marking of exact upper PA, LPF and powered state, after decisions.
    for f in sorted(set(r['frame'] for r in rows)):
        rr=[r for r in rows if r['frame']==f];L=rr[0]['L'];U=rr[0]['U'];lo=rr[0]['E']-U-WIDTH;hi=rr[-1]['E']-L+WIDTH+1
        live,owner,power=upper_audit(lo,hi);A=np.flatnonzero(grid.bits[L:U])+L;A=A[np.isin(A%12,[1,5,7,11])]
        for r in rr:
            E=r['E'];e=E%12;D=A[np.isin(A%12,[a for a,b in lanes(e)])]
            if packet is not None and f==0:D=D[np.isin(D,packet[e])]
            b=E-D;W=int(live[b-lo].sum());assert r['floor']<=W
            r['actual']=W;r['failure']='' if r['floor'] else ('physical' if not W else 'certificate_or_admission')
            r['K']=int((~live[b-lo]&~power[b-lo]).sum());r['N']=int(power[b-lo].sum());assert W+r['K']+r['N']==len(D)
        # receipt count and K/N audit for cells first obtained here
        for rec in C.receipts:
            if rec['frame']!=f:continue
            k=rec['block'];r=rec['rail'];x=np.arange(k*WIDTH+r,min((k+1)*WIDTH,grid.maxE+1),12,dtype=np.int64)
            assert int(live[x-lo].sum())==rec['prime_count']
            assert int(power[x-lo].sum())==rec['N']
            assert int((~live[x-lo]&~power[x-lo]&(owner[x-lo]<=grid.z)).sum())==rec['K']
        ss=summ[f];ss['actual_positive']=sum(r['actual']>0 for r in rr);ss['actual_min']=min(r['actual'] for r in rr);ss['certificate_holes']=sum(r['floor']==0 and r['actual']>0 for r in rr);ss['physical_holes']=sum(r['actual']==0 for r in rr)
    return rows,summ

def main():
    start=time.monotonic();H=math.factorial(12);W=math.factorial(11)//4
    grid=Grid(H+6*720+120);allr=[];alls=[];allc=[];checks=Counter()
    # six actual consecutive 360-target J1 resets. Strict new band growth.
    cases=[('fact12_novel',[(H+i*720,720,W,720,10000+2000*i,720 if not i else 10000+2000*(i-1)) for i in range(6)],'novel',None,True),
           ('fact12_frozen',[(H+i*720,720,W,720,10000,720) for i in range(2)],'frozen',None,True),
           ('fact12_sameband',[(H+i*720,720,W,720,10000,720) for i in range(2)],'any',None,True)]
    for name,fr,pol,pkt,strict in cases:
        C,rr,ss=run_case(grid,name,fr,pol,pkt,strict);audit(grid,C,rr,ss,pkt);allr+=rr;alls+=ss;allc+=C.receipts;checks.update(C.stats)
    # v31 bootstrap stop controls on the original fixed physical carriers.
    # Not strict single reset: explicitly fixed clip with time stepping.
    small=Grid(25402000)
    for name,L,U in [('parent',120,600),('child',60,660),('promoted',120,4920)]:
        C,rr,ss=run_case(small,'v31_'+name,[(25281600,720,0,L,U,L)],'any',None,False);audit(small,C,rr,ss);allr+=rr;alls+=ss;allc+=C.receipts;checks.update(C.stats)
    # Genuine old->new physical band, same target frame: 18 prior controls.
    # Old receipts acquired first. Replay same frame with old and novel band;
    # receipt origin may have later target than replay target (offline promotion
    # comparison, NOT causal forward induction). Separate from causal tests.
    for E in [int(r['E']) for r in csv.DictReader((ROOT/'input_binding.csv').open())]+[25281600]:
        H0=E-60
        # use a legal sequential next reset, preserving old bank and adding new
        # band; test exact guards, not retrospective re-use of future receipts.
        fr=[(H0,120,720,120,600,120),(H0+120,120,5040,120,4920,600)]
        C,rr,ss=run_case(small,f'binding_{E}',fr,'novel',None,True);audit(small,C,rr,ss);allr+=rr;alls+=ss;allc+=C.receipts;checks.update(C.stats)
    write('targets.csv',allr);write('frames.csv',alls);write('upper_cell_receipts.csv',allc)
    # six species totals separated by policy and case group
    agg=defaultdict(Counter)
    for r in allr:
        key=('binding' if r['case'].startswith('binding') else r['case'],r['frame'],r['family']);c=agg[key];c['targets']+=1;c['due']+=r['due_floor']>0;c['seam']+=r['seam_floor']>0;c['certified']+=r['floor']>0;c['actual_positive']+=r['actual']>0;c['new_cells']+=r['new_cells']
    write('species.csv',[dict(case=k[0],frame=k[1],family=k[2],**v) for k,v in sorted(agg.items())]);(ROOT/'audit.json').write_text(json.dumps(dict(targets=len(allr),receipts=len(allc),checks=checks,seconds=time.monotonic()-start,violations=0,scope='finite; no universal closure; no upper PA labels used by producer'),indent=2));print('DONE',len(allr),len(allc),checks,flush=True)
if __name__=='__main__':main()
