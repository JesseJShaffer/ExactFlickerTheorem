// Independent Goldbach OMC6 by direct square-onset labels, after the frozen forecast.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using I=std::int64_t;
using Vec=std::array<I,6>;
void put(Vec& v,bool a,bool b){
    ++v[0];v[1]+=a;v[2]+=b;v[3]+=a&&!b;v[4]+=!a&&!b;v[5]+=a&&b;
}
void emit(const Vec& a){
    assert(a[1]==a[3]+a[5]&&a[5]==a[1]+a[2]+a[4]-a[0]);
    for(I x:a)std::cout<<' '<<x;
}
int main(){
    std::vector<int> es;int e;while(std::cin>>e)es.push_back(e);
    int hi=*std::max_element(es.begin(),es.end())+2;
    std::vector<unsigned char> comp(hi/2+1);
    for(I p=3;p*p<=hi;p+=2)if(!comp[p/2]){
        for(I a=p*p;a<=hi;a+=2*p)comp[a/2]=1;
    }
    std::array<unsigned char,30030> good{};
    for(int a=0;a<30030;++a)good[a]=a%2&&a%3&&a%5&&a%7&&a%11&&a%13;
    for(int E:es){
        assert(E%2==0);
        Vec strict{},retained{},dyadic{};std::array<Vec,4> masks{};
        std::array<I,4> join{},whole{};I new_mid=0;int sq=1;
        for(int a=3;a<E/2;a+=2){
            int b=E-a;while((sq+1)*(sq+1)<=a)++sq;
            bool p=!comp[a/2],q=!comp[b/2];put(dyadic,p,q);
            bool left=good[a%30030],right=good[b%30030];
            if((left||(a<=13&&p))&&(right||(b<=13&&q)))put(retained,p,q);
            bool at_E=left&&right&&p&&q;
            bool at_next=left&&good[(b+2)%30030]&&p&&!comp[(b+2)/2];
            ++whole[2*at_E+at_next];
            if(left&&right){
                put(strict,p,q);put(masks[2*(a%4==3)+(a>sq*(sq+1))],p,q);
                ++join[2*(p&&q)+(p&&!comp[(b+2)/2])];
            }
        }
        assert(retained[5]==dyadic[5]);std::cout<<E;
        emit(strict);emit(retained);emit(dyadic);
        for(auto& v:masks)emit(v);
        for(auto v:join)std::cout<<' '<<v;
        std::cout<<' '<<(E/2%2==1&&!comp[(E/2)/2]);
        int half=E/2;
        if(half%2==1)new_mid=good[half%30030]&&good[(half+2)%30030]&&!comp[half/2]&&!comp[(half+2)/2];
        assert(whole[2]+whole[3]==strict[5]);
        for(I count:whole)std::cout<<' '<<count;
        std::cout<<' '<<new_mid<<'\n';
    }
}
