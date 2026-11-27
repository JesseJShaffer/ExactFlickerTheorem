from common15 import *
from collections import Counter
from b13_budget import optimize
from endpoint15 import upper_endpoint
from b12_budget import gap_gain
from b14_legendre import depth_pulses
import b14_legendre
def depth(lo,hi,A):
    # Sum the gcd-reduced clock by complete residue blocks; independent floor crosscheck.
    out=[]
    for p in (2,3,5,7,11,13):
        previous=hi-lo+1
        for e in range(1,5):
            pe=p**e;g=math.gcd(pe,A);T=pe//g;inv=pow(A//g,-1,T)
            # Physical count is whole lcm periods plus the two clipped quotient bounds.
            a=max(lo,p*p);total=0
            for r in range(0,A,g):
                j=(-r//g*inv)%T
                total+=((hi-r)//A-j)//T-(((a-1-r)//A)-j)//T
            assert total==hi//pe-(a-1)//pe
            out.append([p,e,g,T,total,p*total-previous]);previous=total
    return out
def endpoints(weights):
    active=[(k,v) for k,v in weights.items() if v]
    if not active:return {'defined':False}
    strata={}; bands={}; population={}
    sources=(3,5,7,11,13)
    for k,v in active:
        f=factors(k)
        if sum(f.values())<2:continue
        label=str((len(f),max(f.values())))
        population[label]=population.get(label,0)+v
        for p in sources:
            prev=1
            for e in range(1,5):
                pulse=int(f.get(p,0)>=e);key=f"{label}/{p}/{e}"
                bands[key]=bands.get(key,0)+v*(p*pulse-prev);prev=pulse
        # Product of the first omega eligible primes is the minimal squarefree contribution.
        seeds=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67)
        eligible=[p for p in seeds if p>=min(min(f),7)]
        assert k>=math.prod(eligible[:len(f)]) and len(f)<=len(eligible)
        a=strata.setdefault(label,[0,0,0]);a[0]+=1;a[1]+=v;a[2]+=v*v
    c=sum(a[0] for a in strata.values());q=sum(a[1] for a in strata.values());l=sum(a[2] for a in strata.values())
    return dict(weights_sha=sha(encode(sorted(active))),strata=strata,weighted_depthBandH=bands,defined=bool(q),C=c,Q=q,L=l,kappa_trim=fraction(c*l,q*q),pincer=pincer(c*l,q*q))
def run():
    spec=json.loads((D/'prospective_batch15_spec.json').read_text())['t1']
    rows=[];controls={}
    prior=json.loads((D14/'t1_prospective.json').read_bytes())
    for scale in (10**8,10**9):
        top=None
        for row in prior:
            if row['scale']!=scale:continue
            best=min(row['anchors'],key=lambda a:Q(a['ratio']))
            m=row['m'];K=m-row['survivors'];v=Q(best['ratio'])
            if top is None or v>top[0]:top=(v,row['s'],best['A'],fraction(K,m),str(v*m/K))
        controls[str(scale)]=list(map(str,top))
    for s in spec['shell_indices']:
        n=spec['local_odd_slots'];z=math.isqrt(s);c=root((s+1)**2-1,3);ambient=(c+1)**3-(c-1)*c*c-1
        clips=[s*s+1,s*s+s+1-n,(s+1)**2-2*n]
        pulses={A:depth(s*s+1,(s+1)**2-1,A) for A in spec['anchors']}
        for first in clips:
            first|=1;last=first+2*(n-1);assert s*s<first<=last<(s+1)**2
            head=[];weights=Counter()
            for x in range(first,last+1,2):
                fs=factors(x);lp=min(fs);ispa=fs=={x:1}
                if lp>z:head.append((x,s+1 if ispa else lp))
                for p in fs:
                    if z<p<=c:
                        for q in fs:
                            if c<q and q*q<=x and p*q<=ambient:weights[x//(p*q)]+=1
            m=len(head);K=sum(p<=s for _,p in head)
            for A in spec['anchors']:
                stages=[];previous=z
                for end in sorted({min(s,z*2**j) for j in range(1,s.bit_length())}):
                    choices=[]
                    for width in spec['tile_odd_widths']:
                        cells={};rank=0;last_rank=-1;gap=0
                        for x,p in head:
                            index=(x-(first//A)*A)//(2*width)
                            t=cells.setdefault(index,[0,0]);t[0]+=1;t[1]=max(t[1],p)
                        for pop,owner in cells.values():
                            if owner>end:
                                gap=max(gap,rank+pop-1-last_rank);last_rank=rank
                            rank+=pop
                        choices.append(max(gap,m-last_rank))
                    stages.append(dict(hi=end,raw=sum(previous<p<=end for _,p in head),D=min(choices)))
                    previous=end
                result=optimize(stages,m);v=Q(result['ratio']);assert v==Q(result['optimal'],m*(m+1))
                rows.append(dict(s=s,A=A,first=first,last=last,m=m,K=K,K_m=fraction(K,m),Cbar_over_m1=str(v*m/K) if K else None,**result,stages=stages,
                  local_depth=depth(first,last,A),whole_shell_depth=pulses[A],cofactors=endpoints(weights)))
    return dict(rows=rows,B14_worst=controls,whole_shell_endpoint=[upper_endpoint(s,spec['anchors']) for s in spec['shell_indices']])
