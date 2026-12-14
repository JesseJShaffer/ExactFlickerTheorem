"""Post-seal square-cutoff histogram, independent HELPc nibbles and a third receiver."""
from post.guard import ROOT,check,save
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import cache
from math import gcd, isqrt, prod
import hashlib,json,os,subprocess,time
from post.receivers import Receivers
from contextlib import closing
@cache
def prime_trial(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
@cache
def prime_mr(n):
    if n<2:return False
    if n%2==0:return n==2
    d=n-1;s=0
    while d%2==0:d//=2;s+=1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        if a%n==0:continue
        b=pow(a,d,n)
        if b in (1,n-1):continue
        for _ in range(s-1):
            b=b*b%n
            if b==n-1:break
        else:return False
    return True
def units(n,w):
    L=n*n;U=L+2*n
    return sum((U-r)//w-(L-r)//w for r in range(1,w+1) if gcd(r,w)==1)
def main():
    seal=check()
    f7=json.loads((ROOT/'forecasts/F7.json').read_bytes());f8=json.loads((ROOT/'forecasts/F8.json').read_bytes())
    W=2310;A={};dual=set()
    with TemporaryDirectory() as folder:
        start=time.monotonic()
        with closing(Receivers(folder)) as pair:
            timings={}
            def load(cells,paired=False,threads=None):
                new=sorted(set(cells).difference(A))
                for off in range(0,len(new),64):
                    chunk=new[off:off+64]
                    for key,r in zip(chunk,pair.batch(False,[(n,w,1,0) for n,w in chunk],threads)):
                        A[key]=r
                if paired:mark_dual(cells,threads)
            def mark_dual(cells,threads=None):
                todo=sorted(set(cells).difference(dual))
                for off in range(0,len(todo),40):
                    chunk=todo[off:off+40]
                    for key,r in zip(chunk,pair.batch(True,[(n,w,2,A[n,w][2]) for n,w in chunk],threads)):
                        assert r==A[key][:9],key
                        dual.add(key)
            def crossing(n):return 10*A[n,W][1]<=A[n,W][0]
            def row(n,w):
                c,s,q,tail,e,nb,m,plus,minus,*ts=A[n,w];L=n*n;U=L+2*n
                assert 10*tail<=c<10*(tail+e) and (10*s<=c)==(q**3<=U) and len(ts)==3*nb and plus+minus==nb
                triples=[tuple(ts[k:k+3]) for k in range(0,len(ts),3)]
                assert all(q<a<=b<=d and L<a*b*d<=U and all(prime_mr(p) and prime_trial(p) for p in (a,b,d)) for a,b,d in triples)
                if triples: assert (q+1)**4>U
                products=[prod(t) for t in triples];assert len(set(products))==nb and min(products,default=0)==m and sum(p%4==1 for p in products)==plus
                return dict(N=n,W=w,C=c,S=s,q90=q,strict_tail=tail,equal_at_q=e,exception_count=nb,least_exception=m,chiral_exceptions=[plus,minus],triples=triples,dual=(n,w) in dual,cube_crossing=10*s<=c,alpha=str(Fraction(c-s,c)))
            base=f7['samples'];controls=[v['N'] for v in f7['cube_controls']];anchors=f7['physical_anchors']
            load([(n,W) for n in base+controls])
            timings['checkpoint histogram']=time.monotonic()-start
            # Overlap independent known-quantile checks with inherently serial bisection.
            init_check=pair.executor.submit(mark_dual,[(n,W) for n in base+controls],max(1,pair.threads-1))
            pairs=[(a,b) for a,b in zip(base,base[1:]) if not crossing(a) and crossing(b)]
            if not pairs:raise ValueError('no adjacent false-to-true transition on predetermined checkpoints')
            lo,hi=pairs[0];trace=[]
            while hi-lo>1:
                n=(hi+lo)//2;load([(n,W)],False);trace.append(n)
                if crossing(n):hi=n
                else:lo=n
            timings['bisection histogram']=time.monotonic()-start
            local=list(range(hi-15,hi+15))
            init_check.result()
            trace_check=pair.executor.submit(mark_dual,[(n,W) for n in trace],max(1,pair.threads//2))
            load([(n,W) for n in local],threads=max(1,pair.threads//2))
            trace_check.result()
            timings['local histogram and trace nibble']=time.monotonic()-start
            last_check=pair.executor.submit(mark_dual,[(n,W) for n in local+[lo,hi]],max(1,pair.threads-1))
            hot=sorted(set(base+controls+trace+local+[lo,hi]))
            actual=[row(n,W) for n in hot]
            xp=next((r for r in actual if r['exception_count']),None)
            third_keys=sorted({lo,hi,next(r['N'] for r in actual if r['cube_crossing'])}|({xp['N']} if xp else set()))
            independent=subprocess.check_output([pair.third],input=''.join(f'{n} {A[n,W][2]}\n' for n in third_keys),text=True)
            checks=[]
            for line,n in zip(independent.splitlines(),third_keys,strict=True):
                w,which,*v=map(int,line.split());assert (w,which)==(W,n) and v[:7]==A[n,W][:7]
                if v[6]:assert tuple(v[7:])==next(t for t in row(n,W)['triples'] if prod(t)==v[6])
                else:assert not v[7:]
                checks.append([w,n,*v])
            last_check.result()
            actual=[row(n,W) for n in hot];xp=next((r for r in actual if r['exception_count']),None)
            assert all(r['dual'] for r in actual)
            assert pair.batch(True,[(194336943,W,3,A[194336943,W][2])])==['REJECT']
            special_time=time.monotonic()-start
            save('w4_2310_census.json',dict(evidence_class='RETROSPECTIVE_CONTROL',seal=seal,rows=actual,checkpoint_first_cross=next(n for n in base if crossing(n)),least_observed_cross=next(r['N'] for r in actual if r['cube_crossing']),adjacent_pair=[lo,hi],checkpoint_bracket=pairs[0],bisection_path=trace,local_scan=local,earliest_sampled_exception=xp,third_receiver=checks,nibble_payload_center_bytes=(units(194336943,W)+1)//2))
            save('w4_mutant.json',dict(wheel=W,N=194336943,mutation='reserved nibble state 15',rejected=True,bounds_emitted=0))
            print('W4 stage timings',timings,'W2310_complete',round(special_time,3),flush=True)
            # Direct receiver rather than inferred counts on all five anchor wheels.
            load([(n,w) for n in anchors for w in (2,6,30,210,2310)],False)
            prices={(v['N'],v['W']):Fraction(v['alpha_lower']) for v in f7['alpha']}
            ladder=[]
            for n in anchors:
                c0,s0=A[n,W][:2]
                for w in (2,6,30,210,2310):
                    C,S=A[n,w][:2];assert (C,S)==(c0+units(n,w)-units(n,W),s0)
                    a=Fraction(C-S,C);assert a>=prices[n,w];ladder.append([n,w,C,S,str(a),str(prices[n,w])])
            save('w4_five_wheel_identity.json',dict(seal=seal,columns=['N','W','C','S','observed_alpha','prospective_floor'],rows=ladder))
            domain=sorted(set(f8['dense']+f8['coarse']));load([(n,210) for n in domain],False)
            dense=[row(n,210) for n in domain]
            save('w4_210_onset_band.json',dict(evidence_class='RETROSPECTIVE_CONTROL',seal=seal,rows=dense,dense_count=len(f8['dense']),least_sampled_cross=next((r['N'] for r in dense if r['cube_crossing']),None),least_sampled_exception=next((r['N'] for r in dense if r['exception_count']),None)))
            print('W4 complete wall seconds',round(time.monotonic()-start,3),flush=True)
    return special_time
if __name__=='__main__':main()
