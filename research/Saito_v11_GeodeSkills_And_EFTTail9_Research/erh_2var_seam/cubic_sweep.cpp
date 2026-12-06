#include "../common/coordinates.hpp"
#include <algorithm>
#include <array>
#include <iostream>
#include <string>
#include <vector>

constexpr U SCALE=U(1)<<54;
struct Sum { U count=0,ticks=0; };
struct Mass { U count=0; Wide low=0,high=0; };
struct Atom { U p,ticks; unsigned cls; };
std::string digits(Wide v) {
    std::string out; do {out+=char('0'+v%10);v/=10;}while(v);
    std::reverse(out.begin(),out.end());return out;
}
void locate_wide(Wide x,U p,U A,U K) {
    assert(p&&A&&K);
    Wide cof=x/p,rem=x%p,t=x/A,r=x%A,T=t/K,s=t%K;
    assert(Wide(p)*cof+rem==x);
    assert(t*A+r==x);
    assert(T*(Wide(A)*K)+s*A+r==x);
}
int main() {
    U d,requested_top; unsigned entire;
    if(!(std::cin>>d>>entire>>requested_top))return 1;
    U y=d*d,A=30*d; Wide Z=Wide(y)*y*y;
    U top=entire?U(Z/(y+1)):requested_top;
    assert(d>2&&top>y&&Wide(top)<=Z/(y+1));
    U required_root=iroot(top);
    std::vector<int> signs(d),gates(d);
    for(U j=0;j<d;++j)std::cin>>signs[j]>>gates[j];
    std::vector<bool> flag(required_root+1);
    std::vector<U> primes;
    for(U p=2;p<=required_root;++p)if(!flag[p]) {
        primes.push_back(p);
        for(U j=p*p;j<=required_root;j+=p)flag[j]=true;
    }
    U prime_bank_max=primes.back();
    for(U candidate=required_root;prime_bank_max<required_root;++candidate){
        bool prime=true;
        for(U p:primes){if(p*p>candidate)break;if(candidate%p==0){prime=false;break;}}
        if(prime){primes.push_back(candidate);prime_bank_max=candidate;}
    }
    assert(primes.back()==prime_bank_max&&iroot(top)<=prime_bank_max);
    std::array<Sum,4> active{},all{},pass{};
    std::array<Mass,16> pairs{};
    std::vector<Atom> stack;
    std::array<bool,16> seen{};
    std::array<U,4> witness{};
    U carrier_count=0,source_frames=0;
    for(U l=y+1;l<=top;) {
        U h=std::min(top,l+(U(1)<<22)-1),low=l|1;
        if(low>h){l=h+1;continue;}
        std::vector<unsigned char> ok((h-low)/2+1,1);
        for(U p:primes) {
            if(p==2)continue;if(p*p>h)break;
            U start=std::max(p*p,(low+p-1)/p*p);
            if(start%2==0)start+=p;
            auto frame=locate(start,p,A,7);assert(frame.rem==0);
            ++source_frames;
            for(U j=start;j<=h;j+=2*p)ok[(j-low)/2]=0;
        }
        for(U b=low;b<=h;b+=2)if(ok[(b-low)/2]) {
            ++carrier_count;
            auto frame=locate(b,d,A,7);
            int sign=signs[frame.rem];assert(sign!=0);
            unsigned k=2*(sign==1)+(b%4==3);
            U pb=SCALE/b;
            while(!stack.empty()&&Wide(stack.back().p)*b>Z) {
                auto a=stack.back();stack.pop_back();
                --active[a.cls].count;active[a.cls].ticks-=a.ticks;
            }
            for(unsigned j=0;j<4;++j) {
                auto a=active[j];auto& out=pairs[4*j+k];
                out.count+=a.count;
                out.low+=Wide(a.ticks)*pb;
                out.high+=Wide(a.ticks+a.count)*(pb+1);
                if(!seen[4*j+k]&&a.count) {
                    U p=witness[j];assert(p<b&&Wide(p)*b<=Z);
                    locate_wide(Wide(p)*b,p,A,7);
                    std::cout<<"W "<<4*j+k<<" "<<p<<" "<<b<<"\n";
                    seen[4*j+k]=true;
                }
            }
            ++all[k].count;all[k].ticks+=pb;
            if(gates[frame.rem]) {
                ++pass[k].count;pass[k].ticks+=pb;
                if(Wide(b)*b<=Z) {
                    ++active[k].count;active[k].ticks+=pb;
                    if(!witness[k])witness[k]=b;
                    stack.push_back({b,pb,k});
                }
            }
        }
        l=h+1;
    }
    assert(carrier_count>0&&source_frames>0);
    std::cout<<"H "<<d<<" "<<entire<<" "<<top<<" "<<prime_bank_max<<" "<<carrier_count<<" "<<source_frames<<"\n";
    for(unsigned k=0;k<4;++k)
        std::cout<<"A "<<k<<" "<<all[k].count<<" "<<all[k].ticks<<" "<<pass[k].count<<" "<<pass[k].ticks<<"\n";
    for(unsigned k=0;k<16;++k) {
        auto out=pairs[k];
        std::cout<<"P "<<k<<" "<<out.count<<" "<<digits(out.low)<<" "<<digits(out.high)<<"\n";
    }
}
