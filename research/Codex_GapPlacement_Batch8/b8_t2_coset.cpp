#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>
using I=std::int64_t;
using U=std::uint32_t;
using B=std::uint8_t;
using W=std::uint64_t;

struct Plane {
    I first=0,n=0;
    std::vector<W> dense,defect,prime;
};
static void set(std::vector<W>& x,I j) {x[j/64]|=W(1)<<(j%64);}
static W read(const std::vector<W>& x,I j) {
    const int r=j%64;
    return r?(x[j/64]>>r)|(x[j/64+1]<<(64-r)):x[j/64];
}
static W mask(I n) {return n>=64?~W(0):(W(1)<<n)-1;}
static int pop(W n) {return __builtin_popcountll(n);}

static std::array<Plane,12> streams(I lo,I hi,const U* owner,const B* truth,
                                    bool audit,I cutoff,bool reverse) {
    std::array<Plane,12> out;
    for(I r=1;r<12;r+=2) {
        const I a=lo+(r-lo%12+12)%12, b=hi-(hi%12-r+12)%12;
        Plane& k=out[r];
        k.first=a/12;
        k.n=std::max<I>(0,(b-a)/12+1);
        const I size=(k.n+63)/64+2;
        k.dense.resize(size);k.defect.resize(size);k.prime.resize(size);
        for(I j=0;j<k.n;++j) {
            const I x=a+12*j, s=(x-lo)/2, y=reverse?k.n-1-j:j;
            const bool prime=audit?truth[s]:owner[s]==0;
            const bool dense=owner[s]==0 || owner[s]>cutoff;
            if(dense) set(k.dense,y);
            if(dense && !prime) set(k.defect,y);
            if(prime) set(k.prime,y);
        }
    }
    return out;
}

static I count(const std::vector<W>& pre,I a,I b) {
    return a<=b?pre[b+1]-pre[a]:0;
}

// Row geometry is physical E, first odd lower donor slot, and last odd slot.
extern "C" I compile_coset(I alo,I ahi,I blo,I bhi,I cutoff,
    const U* A,const U* Bp,const B* AT,const B* BT,I audit,
    const I* frame,I n,const I* edges,I ned,I* omc,I* lane,I* delta,I stress) {
    constexpr std::array<int,4> rails={1,5,7,11};
    const auto low=streams(alo,ahi,A,AT,audit,cutoff,false);
    const auto high=streams(blo,bhi,Bp,BT,audit,cutoff,true);
    std::vector<W> al((ahi-alo)/2+2),up((bhi-blo)/2+2);
    for(I j=0;j<I(al.size())-1;++j) al[j+1]=al[j]+(audit?AT[j]:!A[j]);
    for(I j=0;j<I(up.size())-1;++j) up[j+1]=up[j]+(audit?BT[j]:!Bp[j]);
    const int preferred[6]={5,7,5,7,1,5};
    int errors=0;
    #pragma omp parallel for num_threads(8) schedule(static) reduction(+:errors)
    for(I t=0;t<n;++t) {
        const I e=frame[3*t],L=frame[3*t+1],R=frame[3*t+2],family=e%12;
        I* r=omc+12*t;
        r[0]=e;
        r[1]=(R-L)/2+1;
        r[2]=count(al,(L-alo)/2,(R-alo)/2);
        r[3]=count(up,(e-R-blo)/2,(e-L-blo)/2);
        for(int j=0;j<4;++j) {
            const I a=rails[j],b=(family-a+12)%12;
            if(std::find(rails.begin(),rails.end(),b)==rails.end()) continue;
            const auto& A=low[a]; const auto& B=high[b];
            const I l=L+(a-L%12+12)%12,h=R-(R%12-a+12)%12;
            if(l>h) continue;
            const I at=l/12-A.first, bt=B.n-1-((e-l)/12-B.first);
            const I length=(h-l)/12+1;
            I C=0,LF=0,LR=0,X=0,total=0;
            for(I k=0;k<length;k+=64) {
                const W m=mask(length-k);
                total+=pop(read(A.prime,at+k)&read(B.prime,bt+k)&m);
                if(!stress) {
                    const W x=read(A.dense,at+k)&m,y=read(B.dense,bt+k);
                    const W dx=read(A.defect,at+k)&m,dy=read(B.defect,bt+k);
                    C+=pop(x&y);LF+=pop(dx&y);LR+=pop(x&dy);X+=pop(dx&dy);
                }
            }
            if(!stress) {
                I* v=lane+(t*4+j)*7;
                v[0]=C;v[1]=LF;v[2]=LR;v[3]=X;v[4]=total;v[5]=l;v[6]=h;
                errors+=total!=C-LF-LR+X;
            }
            r[6]+=total;r[7]+=(a%4==1?1:-1)*total;
            if(b!=1) {r[8]+=total;r[10]+=(a%4==1?1:-1)*total;}
            if(a==preferred[family/2]) {r[9]+=total;r[11]+=(a%4==1?1:-1)*total;}
        }
        r[4]=r[2]-r[6];r[5]=r[1]-r[2]-r[3]+r[6];
    }
    #pragma omp parallel for num_threads(8) schedule(static) reduction(+:errors)
    for(I i=0;i<ned;++i) {
        const I x=edges[2*i],y=edges[2*i+1];
        const I e=frame[3*x],f=frame[3*y],family=e%12;
        const I cliplo=std::max(frame[3*x+1],frame[3*y+1]);
        const I cliphi=std::min(frame[3*x+2],frame[3*y+2]);
        for(int j=0;j<4;++j) {
            const I a=rails[j],b=(family-a+12)%12;
            if(std::find(rails.begin(),rails.end(),b)==rails.end()) continue;
            const auto& A=low[a];const auto& B=high[b];
            const I l=cliplo+(a-cliplo%12+12)%12,h=cliphi-(cliphi%12-a+12)%12;
            I formerly=0,now=0,both=0;
            if(l<=h) {
                const I at=l/12-A.first, u=B.n-1-((e-l)/12-B.first),v=B.n-1-((f-l)/12-B.first);
                const I length=(h-l)/12+1;
                for(I k=0;k<length;k+=64) {
                    const W m=mask(length-k),d=read(A.prime,at+k)&m;
                    const W r=read(B.prime,u+k)&d,s=read(B.prime,v+k)&d;
                    formerly+=pop(r);now+=pop(s);both+=pop(r&s);
                }
            }
            const I* before=lane+(x*4+j)*7;const I* after=lane+(y*4+j)*7;
            I* s=delta+(i*4+j)*4;
            s[0]=now-both;s[1]=formerly-both;s[2]=after[4]-now;s[3]=before[4]-formerly;
            errors+=s[2]<0||s[3]<0||after[4]-before[4]!=s[0]-s[1]+s[2]-s[3];
            if((f-e)%(cutoff==7?210:2310)==0 && before[5]==after[5] && before[6]==after[6])
                errors+=before[0]!=after[0]||before[1]!=after[1];
        }
    }
    return errors;
}
