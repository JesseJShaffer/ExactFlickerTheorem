"""Post-opening complete physical addresses, source powers and absorber coordinates."""
from bisect import bisect_left, bisect_right
from collections import Counter
from math import gcd,isqrt,prod
from functools import lru_cache
NAMES=('Unit','P-A','P-B','SQ-A','SQ-B','SQ/SQ','C-A','SQ-A/C-A',
       'SQ-B/C-A','C/C','P/SQ','P/C','SQ/C','P/SQ/C')
def primes(n):
    b=bytearray([1])*(n+1);b[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if b[p]:b[p*p::p]=bytes((n-p*p)//p+1)
    return [p for p in range(2,n+1) if b[p]]
@lru_cache(None)
def independent_source_ceiling(n):
    # Odd-only source generator, independent of the caller's full-integer bank.
    odd=bytearray([1])*((n+1)//2)
    if odd:odd[0]=0
    for q in range(3,isqrt(n)+1,2):
        if odd[q//2]:
            j=q*q//2
            odd[j::q]=bytes((len(odd)-1-j)//q+1)
    return tuple(([2] if n>=2 else [])+[2*i+1 for i in range(1,len(odd)) if odd[i]])
def validate_bank(upper,actual):
    maxq=isqrt(upper)
    ref=independent_source_ceiling(1<<(maxq-1).bit_length())
    expected=ref[:bisect_right(ref,maxq)]
    if tuple(actual)!=expected:
        raise ValueError("incorrect local square-cutoff bank")
    return actual
def local_bank(upper,base):
    maxq=isqrt(upper)
    return validate_bank(upper,base[:bisect_right(base,maxq)])
def classify(fs):
    k=j=l=share=B=0;R=S=C=1
    for p,e in fs:
        cb=int(e>=3 and e%2==1)
        a=(e-3*cb)//2
        if e==1:k+=1;R*=p
        if a:j+=1;B+=a;S*=p**a
        if cb:l+=1;C*=p
        share+=int(cb>0 and a>0)
    n=prod(p**e for p,e in fs)
    Asq,T=R*C,S*C
    assert n==R*S*S*C**3==Asq*T*T and gcd(Asq,T)==C
    if n%2:
        multiplicity=sum(e for _,e in fs)
        assert 3**multiplicity<=n
        # F28 and F29 retain their exact source-level exponent budget.
        for q,e in fs:
            assert q**e*3**(multiplicity-e)<=n
    independent=j-share
    if not fs:label='Unit'
    elif k and independent and l:label='P/SQ/C'
    elif k and independent:label='P/SQ'
    elif k and l:label='P/C'
    elif independent and l:label='SQ/C'
    elif k:label='P-A' if k==1 else 'P-B'
    elif l>1:label='C/C'
    elif l:label='C-A' if not share else ('SQ-A/C-A' if B==1 else 'SQ-B/C-A')
    elif j>1:label='SQ/SQ'
    else:label='SQ-A' if B==1 else 'SQ-B'
    return label,[k,independent,l,share,B],R,S,C,Asq,T,sum((e+1)//2 for _,e in fs),sum(e%2 for _,e in fs)+int(T>1)
def locations(left,g,bank):
    hi=left+g
    bs=local_bank(hi,bank)
    vals=list(range(left,hi+1));fac=[[] for _ in vals]
    for q in bs:
        start=(-left)%q
        for i in range(start,g+1,q):
            if (left+i)%2==0 and left+i!=2:continue
            e=0
            while vals[i]%q==0:vals[i]//=q;e+=1
            if e:fac[i].append((q,e))
    chosen=[left]+list(range(left+1+(left%2),hi,2))+[hi]
    rows=[]
    for n in chosen:
        i=n-left
        if vals[i]>1:fac[i].append((vals[i],1))
        fs=fac[i]
        assert fs and prod(p**e for p,e in fs)==n
        label,ind,R,S,C,Asq,T,rA,rB=classify(fs)
        q=fs[0][0];t,r=divmod(n,210);u,rem=divmod(n,q)
        assert t*210+r==q*u+rem==n and rem==0
        if n in (left,hi):assert fs==[(n,1)]
        else:assert q>2 and q*q<=n and u>=q
        rows.append([n,fs,label,ind,[R,S,C],[Asq,T],rA,rB,q,fs[-1][0],[t,r,u,rem]])
    return rows
@lru_cache(None)
def fib_pockets():
    F=[0,1]
    while F[-1]<2**52:F.append(sum(F[-2:]))
    return [(i,F[i],F[i-2]+F[i],F[i+1],F[i-1]+F[i+1]) for i in range(4,len(F)-1)]
def features(left,g,rows,bank):
    inside=rows[1:-1]
    count=Counter(r[2] for r in inside);ranks=Counter(r[7] for r in inside)
    units=[r[0] for r in inside if gcd(r[0],210)==1]
    nodes=[left,*units,left+g];steps=[y-x for x,y in zip(nodes,nodes[1:])]
    energy=sum(d*d for d in steps)
    # Sorted deletions from left to right. The total is independent of this choice.
    acc=steps[0];gain=0
    for s in steps[1:]:gain+=2*acc*s;acc+=s
    assert acc==g and gain==g*g-energy
    j=bisect_right(bank,isqrt(left))
    nearest=min((abs(left-z*z),z) for z in bank[max(0,j-1):j+1])
    pockets=[]
    for i,*teeth in fib_pockets():
        for s,(a,b) in enumerate(zip(teeth,teeth[1:])):
            if a<=left<b:pockets.append([i,s,left-a,b-a])
    stages={}
    for w in (2,6,30,210,2310,30030):
        seats=[left,*(r[0] for r in inside if gcd(r[0],w)==1),left+g]
        de=[y-x for x,y in zip(seats,seats[1:])]
        stage_energy=sum(t*t for t in de);gain_w=g*g-stage_energy
        stages[str(w)]=dict(open_slots=len(seats)-2,energy=stage_energy,coalescence_gain=gain_w)
    assert stages['210']['coalescence_gain']==gain
    budgets={}
    for cut in (2,3,5,7,11,13):
        rough=[r for r in inside if r[8]>cut]
        T=sum(sum(q*q<=r[0] for q,e in r[1] if q>cut) for r in rough)
        assert len(rough)<=T
        budgets[str(cut)]=[len(rough),T]
    return dict(exact_species_counts_14={k:count[k] for k in NAMES},pseudo_model_A_counts=dict(Counter(r[6] for r in inside)),
        pseudo_model_B_counts=dict(ranks),RSC_index_histogram=dict(Counter(','.join(map(str,r[3])) for r in inside)),
        lpf_histogram=dict(Counter(r[8] for r in inside)),pure_P2=sum(r[2]=='P-B' and r[3][0]==2 for r in inside),
        pure_P3_plus=sum(r[2]=='P-B' and r[3][0]>=3 for r in inside),
        square_backbone=sum(r[3][1]+r[3][3]>0 for r in inside),cube_sources=sum(r[3][2]>0 for r in inside),
        odd_squares=sum(r[5][0]==1 for r in inside),square_distance=nearest[0],nearest_prime_root=nearest[1],
        pockets=pockets,wheel_stages=stages,wheel210_energy=energy,wheel210_energy_gain=gain,future_strikes_RQ_TQ=budgets)
