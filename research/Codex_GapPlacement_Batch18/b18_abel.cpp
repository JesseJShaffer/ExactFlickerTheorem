#include <cstdint>
#include <algorithm>
#include <cstdlib>
using I=int64_t;
extern "C" void bins(const int32_t* A,int D,int p,int coef,const I* edges,int count,I* out){
 for(int j=0;j<count;++j){
    I l=edges[j],u=edges[j+1],len=u-l,s=0,absSum=0;
    auto v=[&](I t)->I{return A[t%D]-coef*I(A[(t/p)%D]);};
    for(I t=l;t<u;++t){I x=v(t);s+=x;absSum+=std::abs(x);}
    I pref=0,m=0;
    for(I t=l;t<u;++t){pref+=v(t)*len-s;m=std::max(m,std::abs(pref));}
    out[3*j]=s;out[3*j+1]=m;out[3*j+2]=absSum;
 }
}

