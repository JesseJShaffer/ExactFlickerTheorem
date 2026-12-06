#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using Word=std::array<int,23>;
using Mark=std::pair<int,Word>;
const int head[]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53};
int Q;
long long ceiling;
std::vector<Word> features;
long long count=0,total=0;
std::map<Word,int> profiles;
int choose(int n,int k){
    if(k<0 || k>n)return 0;
    int res=1;
    for(int j=1;j<=k;++j)res=res*(n-j+1)/j;
    return res;
}
Word divisor_feature(int d) {
    int l=0,t=0,h=0;
    for(int p:head){
        int exp=0;
        while(d%p==0){d/=p;++exp;}
        if(exp==1)++l;
        if(exp>=2){++t;h+=exp-2;}
    }
    Word out{};
    if(d>1)return out;
    int i=0;
    for(int degree=0;degree<=5;++degree)
        for(int b=0;b<=degree;++b)
            out[i++]=choose(t,degree-b-l)*choose(h,b-t);
    out[i++]=choose(t,6-l)*choose(h,-t);
    out[i]=choose(t,7-l)*choose(h,-t);
    return out;
}
void emit(long long m,int idx,const std::vector<int>& ds,const Word& word) {
    ++count;total+=m;
    if(m>1){
        auto it=profiles.emplace(word,int(m));
        if(!it.second)it.first->second=std::min(it.first->second,int(m));
    }
    for(int i=idx;i<16;++i){
        const int p=head[i];
        if(m*p>ceiling)break;
        std::vector<int> next=ds;Word acc=word;
        for(long long pe=p;m*pe<=ceiling;pe*=p){
            if(pe<=Q){
                for(int d:ds){
                    if(d*pe>Q)continue;
                    const int v=int(d*pe);
                    next.push_back(v);
                    for(int j=0;j<23;++j)acc[j]+=features[v][j];
                }
            }
            emit(m*pe,i+1,next,acc);
        }
    }
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    int n=std::atoi(argv[1]);
    if(n!=256 && n!=1024 && n!=4096 && n!=16)return 2;
    Q=2*n;ceiling=1LL*n*n+2*n;
    for(int d=0;d<=Q;++d)features.push_back(d?divisor_feature(d):Word{});
    emit(1,0,std::vector<int>{1},features[1]);
    std::ofstream out(argv[2],std::ios::binary);
    // Explicit byte order is part of the portable certificate representation.
    auto integer=[&out](int x){for(int j=0;j<4;++j)out.put((x>>(8*j))&255);};
    for(const auto& kv:profiles){
        integer(kv.second);
        for(auto v:kv.first)integer(v);
    }
    std::cout<<count<<" "<<total<<"\n";
    return !out;
}
