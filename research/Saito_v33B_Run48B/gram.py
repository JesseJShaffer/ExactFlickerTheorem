"""Shared-prefix #170 receiver and independent physical pulse sums."""
from common import vp,prod
from goldbach import head_residues

def run(P):
    rows=[]
    # actual bilateral head coset from locked slices; depths not target labels.
    E=518400;a=30031;b=150149;head=[p for p in P if p<=13];W,R=head_residues(head,E)
    S=sorted(r+j*W for r in R for j in range((a-r+W-1)//W,(b-r)//W+1))
    for D in (64,256,1024,4096):
        for p in (17,19,2):
            v=vp(E,p);histL=[0]*(D+1);histR=[0]*(D+1);depths=[]
            for n in S:
                aa=min(vp(n,p),D);bb=min(vp(E-n,p),D);histL[aa]+=1;histR[bb]+=1;depths.append((aa,bb))
            C=histL.copy();CR=histR.copy()
            for k in range(D-1,-1,-1):C[k]+=C[k+1];CR[k]+=CR[k+1]
            L=[p*C[k+1]-C[k] for k in range(D)];Rr=[p*CR[k+1]-CR[k] for k in range(D)]
            x=[(13*k+v)%19-9 for k in range(D)];PX=[0];PR=[0];ops=0
            for k,z in enumerate(x):PX.append(PX[-1]+z);PR.append(PR[-1]+Rr[k]*z);ops+=3
            tail=PR[D]-PR[min(D,v+1)];td=(p-1)*PX[min(D,v)]-(x[v] if v<D else 0);ops+=3
            y=[]
            for k in range(D):
                if k<v:
                    y.append((p-1)*L[k]*PX[k]+((p-1)*C[k]+(p-2)*L[k])*x[k]+(p-1)*(PR[D]-PR[k+1]));ops+=10
                elif k==v:
                    y.append((p-1)*L[k]*PX[k]+(-C[k]-L[k]-Rr[k])*x[k]-tail);ops+=8
                else:y.append(L[k]*td);ops+=1
            def coeff(k):return p-1 if k<v else -1 if k==v else 0
            def entry(k,l):
                if k>v:return L[k]*coeff(l)
                if l>v:return coeff(k)*Rr[l]
                if k==l:return -C[k]-L[k]-Rr[k] if k==v else (p-1)*C[k]+(p-2)*L[k]
                return (p-1)*(Rr[l] if k<l else L[k])
            if D<=256:
                z=[sum(entry(k,l)*x[l] for l in range(D)) for k in range(D)];assert z==y
            # independent physical outer-product using sparse bands, not prefix formula
            z=[0]*D
            for aa,bb in depths:
                dot=sum((p-1)*x[i] for i in range(bb))-(x[bb] if bb<D else 0)
                for i in range(aa):z[i]+=(p-1)*dot
                if aa<D:z[aa]-=dot
            assert y==z and ops<=18*D+16
            rows.append({'D':D,'p':p,'v':v,'E':E,'physical_carrier':len(S),'ops':ops,'dense_ops':D*(2*D-1),'rayleigh_num':sum(a*b for a,b in zip(x,y)),'rayleigh_den':sum(a*a for a in x),'output_checksum':sum(y),'dense_allocated':False,'dense_entry_comparison':D<=256,'physical_comparison':True})
    return rows
