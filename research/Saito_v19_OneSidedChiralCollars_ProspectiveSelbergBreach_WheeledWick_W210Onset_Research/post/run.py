"""Open only on the committed sources. Use both physical receivers on the stored domain."""
from guard import ROOT,check
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction
import json,math,sys,os,subprocess,time

def save(name,obj):
    (ROOT/'receipts'/name).write_text(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n')
def factors(m):
    p=2;ans=[]
    while p*p<=m:
        while m%p==0:ans.append(p);m//=p
        p=3 if p==2 else p+2
    if m>1:ans.append(m)
    return ans
def slots(n,w):
    L=n*n;U=L+2*n
    return sum((U+w-r)//w-(L+w-r)//w for r in range(1,w+1) if math.gcd(r,w)==1)
def main():
    started=time.monotonic()
    seal=check();f=json.loads((ROOT/'forecasts/F7.json').read_bytes())
    with TemporaryDirectory() as room:
        exe=Path(room)/'physical'
        subprocess.run(['g++','-O3','-std=c++17','-fopenmp',str(ROOT/'post/physical.cpp'),'-o',str(exe)],check=True)
        with subprocess.Popen([str(exe),'45000000'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,env=dict(os.environ,OMP_NUM_THREADS=os.environ.get('SAITO_W4_THREADS','8'))) as child:
            def query(batch):
                child.stdin.write(str(len(batch))+'\n'+''.join(' '.join(map(str,t))+'\n' for t in batch));child.stdin.flush()
                raw=[child.stdout.readline().strip() for t in batch]
                assert all(r and not r.startswith('ERROR') for r in raw),[r for r in raw if not r or r.startswith('ERROR')]
                return [tuple(map(int,r.split())) if r!='REJECT' else r for r in raw]
            A=dict();both=set()
            def load(cells,mode=0):
                new=sorted(set(cells).difference(A if mode==1 else both))
                if not new:return
                for (n,w),r in zip(new,query([(n,w,2,A[n,w][2]) if (n,w) in A else (n,w,mode,0) for n,w in new])):
                    if (n,w) in A:assert r==A[n,w]
                    A[n,w]=r
                    if mode==0:both.add((n,w))
            base=f['predetermined_W210_shells'];control=[a[0] for a in f['algebraic_cube_controls']]
            anchors=[10**4,10**5,10**6,10**7,45000000]
            load([(n,210) for n in set(base+anchors+control)],1)
            crossing=lambda n:10*A[n,210][1]<=A[n,210][0]
            l,h=next((a,b) for a,b in zip(base,base[1:]) if not crossing(a) and crossing(b))
            initial=[l,h];trace=[]
            while h-l>1:
                n=(l+h)//2;load([(n,210)],1);trace.append(n)
                if crossing(n):h=n
                else:l=n
            local=list(range(h-25,h+25))
            load([(n,210) for n in set(base+anchors+control+trace+local)])
            assert not crossing(l) and crossing(h)
            load([(n,2) for n in range(8,1046)]+[(112707,6),(2504409,30),(2575578,30)])
            x2=next(n for n in range(8,1046) if A[n,2][0] and 10*A[n,2][1]<=A[n,2][0])
            y2=next(n for n in range(8,1046) if A[n,2][5])
            early2=[n for n in range(8,322) if A[n,2][0] and 10*A[n,2][1]<=A[n,2][0]]
            assert (x2,early2,y2,A[y2,2][-1])==(18,[18,70,79,93],1045,1092727)
            assert A[112707,6][-1]==12702922231 and A[2575578,30][-1]==6633606980839
            assert query([(34280752,210,3,A[34280752,210][2])])==['REJECT']
            child.stdin.close()
    def row(n,w):
        C,S,q,tail,equal,bad,m=A[n,w];U=n*n+2*n
        assert (n,w) in both and C>0 and 10*tail<=C<10*(tail+equal)
        assert (10*S<=C)==(q**3<=U)
        fac=factors(m) if m else []
        assert bool(bad)==bool(m)
        if m:assert len(fac)>=3 and math.prod(fac)==m and min(fac)>q and math.gcd(m,w)==1 and n*n<m<=U
        return dict(N=n,W=w,C=C,S=S,q90=q,q90_cubed_minus_U=q**3-U,strict_tail=tail,equal_at_q=equal,failures=bad,least_failed_product=m,prime_factors=fac,alpha_star=str(Fraction(C-S,C)))
    rows=[row(n,210) for n in sorted(n for n,w in both if w==210)]
    pred={(v['N'],v['W']):v for v in f['alpha_lower']};curve=[]
    for n in anchors:
        c,s=A[n,210][:2]
        for w in (2,6,30,210):
            C=c+slots(n,w)-slots(n,210);a=Fraction(C-s,C);b=pred[n,w]
            assert a>=Fraction(b['alpha_star_lower'])
            curve.append(dict(N=n,W=w,C=C,S=s,alpha_star=str(a),model=b['model_alpha_display'],forecast_floor=b['alpha_star_lower']))
    for x in rows:
        if (x['N'],210) in pred:assert Fraction(x['alpha_star'])>=Fraction(pred[x['N'],210]['alpha_star_lower'])
    save('w4_census.json',dict(evidence_class='RETROSPECTIVE_CONTROL',seal=seal,method='Square-cutoff least-factor histogram and independent 4-bit wheel; exact equality of C, S, rank ties, strict tail, failures and least exception.',W210=rows,predetermined=base,cube_controls=control,initial_adjacent_samples=initial,bisection=trace,local_adjacent_transition=[l,h],local_scan=local,first_observed_failure=min(x['N'] for x in rows if x['failures']),exhaustive_W2=[8,1045],earlier_W2_crossings=[row(n,2) for n in early2],prior_wheel_checks=[row(n,w) for n,w in [(322,2),(1045,2),(112707,6),(2504409,30),(2575578,30)]],alpha_curve=curve,checked_shells=len(both),W210_checked=len(rows)))
    save('w4_mutation.json',dict(evidence_class='FALSIFIED_OR_REFUTED',seal=seal,cell=[34280752,210],nibble_state=15,rejected=True,bounds_emitted=0))
    elapsed=time.monotonic()-started
    if elapsed>=45:raise RuntimeError(f'W4.1 physical census took {elapsed:.2f}s; budget <45s')
    print(f'W4.1 compiled dual-engine physical runtime {elapsed:.2f}s; {len(rows)} W210 shells; crossing {l}/{h}',flush=True)
if __name__=='__main__':main()
