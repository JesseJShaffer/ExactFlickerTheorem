#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using i64=std::int64_t;
std::vector<int> ps;std::map<i64,i64> memo;int N;
i64 rec(i64 t,size_t st){
    auto a=ps.begin()+st,hi=std::upper_bound(a,ps.end(),t);i64 c=hi-a;
    for(size_t i=st;i<ps.size()&&i64(ps[i])*ps[i]<=t;i++)c+=rec(t/ps[i],i);
    return c;
}
i64 psi(i64 x){
    if(x<=N)return x;
    auto it=memo.find(x);if(it!=memo.end())return it->second;
    return memo[x]=1+rec(x,0);
}
int main(int argc,char**argv){
    N=std::stoi(argv[1]);std::vector<bool> is(2*N+1,true);is[0]=is[1]=false;
    for(int p=2;p*p<=2*N;p++)if(is[p])for(int j=p*p;j<=2*N;j+=p)is[j]=false;
    for(int p=2;p<=N;++p)if(is[p])ps.push_back(p);
    i64 L=i64(N)*N,U=L+2*N;
    for(int c:{2,4,8,16,-1,-4,-16}){
        i64 low=c<0?L+2*c*N:L*(c-1)/c;
        i64 high=c<0?U-2*c*N:std::max(U,L*(c+1)/c);
        i64 count=N+psi(high)-psi(low), nnz=0;
        for(int d=1;d<=2*N;d++){
            if(d>N&&is[d])continue;
            nnz+=N/d+psi(high/d)-psi(low/d);
        }
        std::cout<<N<<" "<<c<<" "<<count<<" "<<nnz<<"\n"<<std::flush;
    }
}
