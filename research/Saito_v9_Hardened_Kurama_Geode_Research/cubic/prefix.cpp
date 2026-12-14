#include "../common/coordinates.hpp"
#include <algorithm>
#include <array>
#include <iostream>
#include <string>
#include <vector>
constexpr U S=U(1)<<54;
struct Sum{U count=0,ticks=0;};
struct Mass{U count=0;Wide low=0,high=0;};
struct Atom{U p,ticks;unsigned cls;};
std::string digits(Wide v){
    std::string s;do{s+=char('0'+v%10);v/=10;}while(v);std::reverse(s.begin(),s.end());return s;
}
int main(){
    U d,n;if(!(std::cin>>d>>n))return 1;
    U y=d*d,A=30*d;Wide Z=Wide(y)*y*y;
    std::vector<int> signs(d),gates(d);
    for(U k=0;k<d;++k)std::cin>>signs[k]>>gates[k];
    std::vector<U> cuts(n);for(U& x:cuts)std::cin>>x;
    bool entire=d==163;U front=cuts.back(),top=entire?U(Z/(y+1)):front,prime_bank_max=iroot(top);
    assert(!cuts.empty()&&cuts.front()==y&&front<=top&&iroot(top)<=prime_bank_max);
    assert(Wide(top)*top<(Wide(1)<<63)&&S*Wide(top)<(Wide(1)<<120));
    std::vector<bool> flag(prime_bank_max+1);std::vector<U> primes;
    for(U p=2;p<=prime_bank_max;++p)if(!flag[p]){
        primes.push_back(p);for(U j=p*p;j<=prime_bank_max;j+=p)flag[j]=true;
    }
    std::array<Sum,4> active{},all{},pass{};std::array<Mass,16> pairs{};
    std::vector<Atom> stack;std::array<bool,16> seen{};std::array<U,4> witness{};
    U which=0,carrier_count=0;
    auto emit=[&]{std::cout<<"C "<<cuts[which++];for(int c=0;c<4;++c)
        std::cout<<" "<<all[c].count<<" "<<all[c].ticks<<" "<<pass[c].count<<" "<<pass[c].ticks;
        std::cout<<"\n";};
    emit();
    for(U l=y+1;l<=top;){
        U h=std::min(top,l+(1<<19)-1);U low=l|1;
        std::vector<unsigned char> ok((h-l)/2+2,1);
        for(U p:primes){
            if(p==2)continue;if(p*p>h)break;
            U start=std::max(p*p,(low+p-1)/p*p);if(start%2==0)start+=p;
            auto hit=locate(start,p,A,1);assert(hit.rem==0);
            for(U j=start;j<=h;j+=2*p)ok[(j-low)/2]=0;
        }
        for(U b=low;b<=h;b+=2){
            while(which<n&&cuts[which]<b)emit();
            if(!ok[(b-low)/2])continue;
            ++carrier_count;auto pos=locate(b,d,A,1);
            int sig=signs[pos.rem];assert(sig!=0);unsigned k=2*(sig==1)+(b%4==3);
            U pb=S/b;
            if(entire&&Wide(b)*b>Z){
                while(!stack.empty()&&Wide(stack.back().p)*b>Z){
                    auto a=stack.back();stack.pop_back();--active[a.cls].count;active[a.cls].ticks-=a.ticks;
                }
            }
            for(unsigned j=0;j<4;++j){
                auto a=active[j];auto &m=pairs[4*j+k];m.count+=a.count;
                m.low+=Wide(a.ticks)*pb;m.high+=Wide(a.ticks+a.count)*(pb+1);
                if(!seen[4*j+k]&&a.count){U e=witness[j];assert(e<b&&Wide(e)*b<=Z);auto u=locate(e*b,e,A,1);
                    assert(u.cof==b&&!u.rem);std::cout<<"W "<<4*j+k<<" "<<e<<" "<<b<<"\n";seen[4*j+k]=true;}
            }
            ++all[k].count;all[k].ticks+=pb;
            if(gates[pos.rem]){
                ++pass[k].count;pass[k].ticks+=pb;
                if(Wide(b)*b<=Z){
                    ++active[k].count;active[k].ticks+=pb;if(!witness[k])witness[k]=b;
                    if(entire)stack.push_back({b,pb,k});
                }
            }
        }
        while(which<n&&cuts[which]<=h)emit();l=h+1;
    }
    assert(which==n&&carrier_count>0);
    std::cout<<"H "<<carrier_count<<" "<<top<<" "<<prime_bank_max<<"\n";
    for(unsigned k=0;k<16;++k){
        auto m=pairs[k];std::cout<<"P "<<k<<" "<<m.count<<" "<<digits(m.low)<<" "<<digits(m.high)<<"\n";
    }
}
