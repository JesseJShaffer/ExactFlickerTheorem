#include "../common/coordinates.hpp"
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
using I=__int128_t;
constexpr U UNIT=U(1)<<54;
struct Form{U a,b,c;};
struct Sum{U count=0,ticks=0;};
struct Witness{U prime=0,y=0;std::int64_t x=0;};
int main(){
    U D,top,nf;if(!(std::cin>>D>>top>>nf))return 1;
    const U Y=D*D,A=30*D,K=7;
    assert(top>Y&&Wide(top)<=Wide(Y)*Y&&nf>0&&nf<32);
    std::vector<Form> forms(nf);for(auto& f:forms){std::cin>>f.a>>f.b>>f.c;assert(f.b*f.b+D==4*f.a*f.c);}
    std::vector<int> chi(D);for(auto& c:chi)std::cin>>c;
    const U required_root=iroot(top);
    std::vector<bool> composite_bank(required_root+1);std::vector<U> bank;
    for(U p=2;p<=required_root;++p)if(!composite_bank[p]){
        bank.push_back(p);for(U j=p*p;j<=required_root;j+=p)composite_bank[j]=true;
    }
    U prime_bank_max=bank.back();
    for(U candidate=required_root;prime_bank_max<required_root;++candidate){
        bool prime=true;
        for(U p:bank){if(p*p>candidate)break;if(candidate%p==0){prime=false;break;}}
        if(prime){bank.push_back(candidate);prime_bank_max=candidate;}
    }
    assert(bank.back()==prime_bank_max&&iroot(top)<=prime_bank_max);
    std::vector<std::array<Sum,2>> values(nf),deep(nf);
    std::array<Sum,2> combined{},combined_deep{},all_split{};
    std::vector<std::array<Witness,2>> witness(nf),deep_witness(nf);
    std::vector<U> geometric(nf),prime_events(nf),max_y(nf);
    std::vector<std::vector<unsigned char>> y_used(nf);
    for(U f=0;f<nf;++f)y_used[f].resize(iroot(4*forms[f].a*top/D)+1);
    U physical_primes=0,missing_split=0,tiles=0,coordinate_checks=0;
    for(U lo=Y+1;lo<=top;){
        U hi=std::min(top,lo+(U(1)<<22)-1),low=lo|1;
        if(low>hi){lo=hi+1;continue;}
        U length=(hi-low)/2+1;
        std::vector<unsigned char> blocked(length);
        std::vector<std::uint32_t> mask(length),mask_deep(length);
        for(U p:bank){
            if(p==2)continue;if(p*p>hi)break;
            U start=std::max(p*p,(low+p-1)/p*p);if(start%2==0)start+=p;
            auto address=locate(start,p,A,K);assert(address.rem==0);
            for(U v=start;v<=hi;v+=2*p)blocked[(v-low)/2]=1;
        }
        for(U fi=0;fi<nf;++fi){
            auto f=forms[fi];U ymax=iroot(4*f.a*hi/D),step=2*f.a;
            for(U y=1;y<=ymax;++y){
                U dy=D*y*y,upper=4*f.a*hi-dy;
                U umax=iroot(upper),umin=0;
                if(4*f.a*lo>dy){U lower=4*f.a*lo-dy;umin=iroot(lower);if(umin*umin<lower)++umin;}
                if(umin>umax)continue;
                U residue=(f.b*y)%step;
                auto scan=[&](I left,I right){
                    if(left>right)return;
                    I rem=left%step;if(rem<0)rem+=step;
                    I start=left+(I(residue)-rem+step)%step;
                    for(I u=start;u<=right;u+=step){
                        I numerator=u*u+I(dy);assert(numerator%(4*f.a)==0);
                        U value=U(numerator/(4*f.a));assert(lo<=value&&value<=hi);
                        ++geometric[fi];
                        if(value%2==0||blocked[(value-low)/2])continue;
                        I x=(u-I(f.b)*y)/I(step);
                        assert(I(f.a)*x*x+I(f.b)*x*y+I(f.c)*y*y==I(value));
                        assert(x!=0&&y!=0&&value>Y);
                        auto address=locate(value,D,A,K);assert(chi[address.rem]==1);
                        ++coordinate_checks;++prime_events[fi];
                        unsigned ch=value%4==3;U j=(value-low)/2;
                        mask[j]|=std::uint32_t(1)<<fi;
                        y_used[fi][y]=1;max_y[fi]=std::max(max_y[fi],y);
                        if(!witness[fi][ch].prime)witness[fi][ch]={value,y,std::int64_t(x)};
                        if(y>=2){mask_deep[j]|=std::uint32_t(1)<<fi;
                            if(!deep_witness[fi][ch].prime)deep_witness[fi][ch]={value,y,std::int64_t(x)};}
                    }
                };
                scan(-I(umax),-I(umin));
                scan(I(std::max(U(1),umin)),I(umax));
            }
        }
        for(U j=0;j<length;++j)if(!blocked[j]){
            U p=low+2*j;unsigned ch=p%4==3;++physical_primes;U tick=UNIT/p;
            auto add=[&](Sum& s){++s.count;s.ticks+=tick;};
            if(chi[p%D]==1){add(all_split[ch]);if(!mask[j])++missing_split;}
            if(mask[j])add(combined[ch]);if(mask_deep[j])add(combined_deep[ch]);
            for(U fi=0;fi<nf;++fi){
                if(mask[j]&(std::uint32_t(1)<<fi))add(values[fi][ch]);
                if(mask_deep[j]&(std::uint32_t(1)<<fi))add(deep[fi][ch]);
            }
        }
        ++tiles;lo=hi+1;
    }
    assert(physical_primes>0&&coordinate_checks>0&&missing_split==0);
    std::cout<<"H "<<D<<" "<<Y<<" "<<top<<" "<<prime_bank_max<<" "<<physical_primes<<" "<<tiles<<" "<<coordinate_checks<<" "<<missing_split<<"\n";
    for(U fi=0;fi<nf;++fi){
        U ys=0;for(auto b:y_used[fi])ys+=b;
        std::cout<<"F "<<fi<<" "<<geometric[fi]<<" "<<prime_events[fi]<<" "<<ys<<" "<<max_y[fi];
        for(unsigned ch=0;ch<2;++ch)std::cout<<" "<<values[fi][ch].count<<" "<<values[fi][ch].ticks<<" "<<deep[fi][ch].count<<" "<<deep[fi][ch].ticks;
        std::cout<<"\n";
        for(unsigned ch=0;ch<2;++ch){auto w=witness[fi][ch],v=deep_witness[fi][ch];assert(w.prime&&v.prime);
            std::cout<<"W "<<fi<<" "<<ch<<" "<<w.prime<<" "<<w.x<<" "<<w.y<<" "<<v.prime<<" "<<v.x<<" "<<v.y<<"\n";}
    }
    for(unsigned ch=0;ch<2;++ch)std::cout<<"S "<<ch<<" "<<combined[ch].count<<" "<<combined[ch].ticks<<" "<<combined_deep[ch].count<<" "<<combined_deep[ch].ticks<<" "<<all_split[ch].count<<" "<<all_split[ch].ticks<<"\n";
}
