// One byte per complete mod-30 period; count pair populations by their physical endpoints.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <string>
#include <vector>
using Count=std::int64_t;
int main(int argc,char**argv){
    const int limit=1000000000;
    const int residues[8]={1,7,11,13,17,19,23,29};
    const int checkpoints[]={10000,100000,1000000,2000000,10000000,100000000,limit};
    int bit[30]={};for(int i=0;i<8;i++)bit[residues[i]]=i;
    std::vector<unsigned char> wheel(limit/30+1,255);
    wheel[0]&=254;
    for(int p=7;p<=limit/p;p+=2){
        if(p%3==0 || p%5==0 || !(wheel[p/30]&(1<<bit[p%30])))continue;
        for(int r:residues){
            int q=p+(r-p%30+30)%30;
            int offset=int(Count(p)*q/30);int keep=255^(1<<bit[(p%30)*r%30]);
            for(int i=offset;i<(int)wheel.size();i+=p)wheel[i]&=keep;
        }
    }
    auto prime=[&](int n){
        if(n%2==0 || n%3==0 || n%5==0)return n==2||n==3||n==5;
        return bool(wheel[n/30]&(1<<bit[n%30]));
    };
    std::vector<int> ps{2,3,5};
    ps.reserve(51000000);
    for(int i=0;i<(int)wheel.size();i++){
        unsigned int flags=wheel[i];
        while(flags){int b=__builtin_ctz(flags);flags&=flags-1;int p=30*i+residues[b];if(p<=limit)ps.push_back(p);}
    }
    int where[211];std::fill_n(where,211,-1);
    const int selected[]={2,4,6,12,30,42,60,90,210};
    for(int i=0;i<9;i++)where[selected[i]]=i;
    std::array<std::ofstream,9> event;
    if(argc==2)for(int j=3;j<9;j++){
        event[j].open(std::string(argv[1])+"/"+std::to_string(selected[j])+".bin",std::ios::binary);
        assert(event[j]);
    }
    int end=2;Count pairs[106]={},hist[9][106]={},trips[2]={},masks[8]={};
    std::vector<Count> gaps(1000,0);
    for(int X:checkpoints){
        while(end<(int)ps.size()&&ps[end]<=X){
            int p=ps[end];
            if(end>2){int delta=p-ps[end-1];if(delta>=(int)gaps.size())gaps.resize(delta+1);gaps[delta]++;}
            for(int i=end-1;i>=2 && p-ps[i]<=210;i--){
                int d=p-ps[i];pairs[d/2]++;
                int pos=where[d];
                if(pos>=0)hist[pos][end-i-1]++;
                if(argc==2 && pos>=3 && p>1000000){
                    std::uint64_t record=std::uint64_t(p)*256+end-i-1;
                    event[pos].write(reinterpret_cast<const char*>(&record),sizeof(record));
                }
                if(d==6){trips[0]+=prime(ps[i]+2);trips[1]+=prime(ps[i]+4);}
                if(d==12){
                    int mask=0,j=0;
                    for(int off=2;off<12;off+=2)if((ps[i]+off)%3){
                        if(prime(ps[i]+off))mask|=(1<<j);
                        j++;
                    }
                    assert(j==3);masks[mask]++;
                }
            }
            end++;
        }
        std::cout<<"X "<<X<<' '<<end<<'\n';
        for(int d=2;d<=210;d+=2)std::cout<<"P "<<d<<' '<<pairs[d/2]<<' '<<gaps[d]<<'\n';
        for(int d=212;d<(int)gaps.size();d+=2)if(gaps[d])std::cout<<"G "<<d<<' '<<gaps[d]<<'\n';
        for(int j=0;j<9;j++){
            std::cout<<"H "<<selected[j];int r=105;while(r>0&&!hist[j][r])r--;
            for(int i=0;i<=r;i++)std::cout<<' '<<hist[j][i];
            std::cout<<'\n';
        }
        std::cout<<"T "<<trips[0]<<' '<<trips[1]<<"\nM";
        for(int k=0;k<8;k++)std::cout<<' '<<masks[k];
        std::cout<<'\n';
    }
}
