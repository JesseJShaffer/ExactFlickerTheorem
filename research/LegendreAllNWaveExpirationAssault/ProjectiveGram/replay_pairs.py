"""Separate repeated addresses from distinct pairs before charging the Gram."""
from replay_fano import U,CASES,src,Q,Counter,HERE,LARGE,sha256,isqrt,json


def one(n,row,ops,verify):
    s=isqrt(n)
    F=row[9:18]
    bills=row[18:27]
    A=list(map(Q,row[:9]))
    early=row[:9]
    gram=[Counter() for _ in range(9)]
    M=[0]*3
    num=[0]*3
    original=[n]+row[:27]
    for idx in range(27,len(row),19):
        p=row[idx]
        original.extend(row[idx:idx+10])
        for k in src.SPLIT[p%12]:
            if p>s:
                M[k]+=2*U//(p+1)
                num[k]+=1
            for i in range(3):
                j=3*k+i
                h=row[idx+1+j]
                diag=row[idx+10+j]
                assert 0<=diag<=h*h
                if p<=s:
                    A[j]*=Q(p-1,p+1)
                    early[j]-=h
                    continue
                a=gram[j]
                assert diag<=4*h*(1+(i==2))
                r=2*F[j]
                q=p+1
                if q>r:
                    a['sparse']+=h
                    continue
                a['M']+=U*r//q
                a['n']+=1
                a['H']+=h
                a['T']+=q*h
                a['off']+=q*(h*h-diag)
                a['diag']+=q*diag
                if q*h>r:
                    a['pos']+=1
                    a['pM']+=U*r//q
                    a['pH']+=h
                    a['pT']+=q*h
                    a['pOff']+=q*(h*h-diag)
                    a['pDiag']+=q*diag
    verify.update((" ".join(map(str,original))+"\n").encode())
    assert early==F
    results={}
    for i,label in enumerate(CASES):
        D=Counter()
        for j in range(i,9,3):
            h=gram[j]
            assert h['H']+h['sparse']==bills[j]
            for a,c in h.items():
                D[a]+=Q(c,2*F[j]) if a in ('T','pT','off','diag','pOff','pDiag') else c
        f=sum(F[i::3]);b=sum(bills[i::3])
        base=sum(A[i::3])
        T=D["T"]+D["sparse"]
        G=D['off']+D['diag']-2*D['H']+Q(D['M'],U)
        E=D['pOff']+D['pDiag']-2*D['pH']+Q(D['pM'],U)
        Ehi=E+Q(D['pos'],U)
        L=Ehi-D['pDiag']
        assert -Q(D['n'],U)<=G and 0<=Ehi and E<=G+Q(D['n'],U)
        assert D["H"]<=Q(7,6)*Q(D['M']+D['n'],U)+Q(3,2)*Ehi
        assert Q(D['M'],U)<=sum(Q(M[j//3]+num[j//3],U)*F[j] for j in range(i,9,3))
        if F[i]+F[3+i]+F[6+i]:
            ops[label+"_F_half_A"]+=int(f>=base/2)
            ops[label+"_D_5over2T"]+=int(2*Ehi<=5*D["T"])
            ops[label+"_both_Gram_inputs"]+=int(2*Ehi<=5*D["T"] and f>=base/2)
            ops[label+"_lag_branch_inputs"]+=int(3*D["off"]+Q(3,16)*base<4*f)
            ops[label+"_D_2T"]+=int(Ehi<=2*D["T"])
            ops[label+"_D_4T"]+=int(Ehi<=4*D["T"])
            ops[label+"_centered_off_nonpos"]+=int(L<=0)
            ops[label+"_off_le_F"]+=int(D['off']<=f)
            ops[label+"_T_small"]+=int(T<=base/64)
            ops[label+"_joint_large_rule_below_onset"]+=int(f>=base/2 and Ehi<=2*D['T'])
        guarded=Q(16,3)*sum(Q(M[j//3]+num[j//3],U)*F[j] for j in range(i,9,3)) + 3*D["off"]+12*T
        if i!=2:
            assert 8*b<=guarded
            ops[label+"_guarded_lag"]+=int(guarded<8*f)
        else:
            assert 8*b<=guarded+12*T
            ops[label+"_guarded_lag"]+=int(guarded+12*T<8*f)
        # Guarded receiver at the actual rate, exact clipped sparse hit bill.
        price=sum(Q(M[j//3]+num[j//3],U)*F[j] for j in range(i,9,3))
        sparse=D["sparse"]
        for tag,price0 in [('directed',Q(7,6)*price+Q(3,2)*Ehi+sparse),
                 ('two_sided',Q(7,6)*price+Q(3,2)*(G+Q(D['n'],U))+sparse),
                 ('pooled',Q(7,6)*Q(D["M"]+D["n"],U)+Q(3,2)*Ehi+sparse)]:
            assert b<=price0
            ops[label+'_'+tag]+=int(price0<f)
            if i:assert price0>=f
        results[label]=dict(F=f,B=b,A=str(base),H=D["H"],S=sparse,T=str(T),dense_T=str(D["T"]),
            off=str(D['off']),diag=str(D['diag']),gram_lo=str(G),gram_hi=str(G+Q(D['n'],U)),
            upper_lo=str(E),upper_hi=str(Ehi),upper_diag=str(D['pDiag']),upper_signed_off_hi=str(L))
    return results


def main():
    original=sha256()
    raw=src.cells.replay_fold.sweep('gram_scan.cpp')
    ops=Counter()
    samples={}
    ns=[]
    for r in raw.splitlines():
        n,*row=map(int,r.split())
        ns.append(n)
        d=one(n,row,ops,original)
        if n in LARGE or n in (30,60,210,2310,3500):samples[n]=d
    assert original.hexdigest()==json.loads((HERE.parent/'RailPressure/receipt_pressure.json').read_text())['sha256']
    assert ns==list(range(30,3501))+LARGE
    return dict(all_checks_ok=True,sha256=sha256(raw).hexdigest(),shells=len(ns),
        native_operator_receipts=dict(physical_gram_shells=len(ns)),operator="ContactGram and DirectedEnergy on gram_scan.cpp cells",
            diagonal_check="sum f(x)^2 by shell slot before projection",
        original_sha=original.hexdigest(),counts=ops,samples=samples,unit=U,
        caution="All three inputs are tested below the onset. No test may drop T unless the price bound is proved for the actual carrier.")
if __name__=="__main__":
    assert __debug__
    print(json.dumps(main(),sort_keys=True,separators=(",",":")))
