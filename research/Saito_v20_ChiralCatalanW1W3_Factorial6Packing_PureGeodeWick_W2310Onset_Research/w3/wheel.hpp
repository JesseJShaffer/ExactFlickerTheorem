// Pointwise minorants and majorants of the indicator of an empty wheel support.
// A bit in a formula includes the corresponding signed inclusion-exclusion monomial.
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <vector>
struct WheelFormula {
    int W, count;
    std::array<int,8> div{},sgn{};
    std::array<std::vector<int>,31> lower,upper;
    explicit WheelFormula(int w): W(w),count(1) {
        div[0]=1;sgn[0]=1;
        for(int p:{2,3,5}) if(w%p==0) {
            for(int j=0;j<count;j++){div[count+j]=p*div[j];sgn[count+j]=-sgn[j];}
            count*=2;
        }
        assert(div[count-1]==w);
        for(int budget=1; budget<=W; ++budget) {
            if(budget==W){lower[budget]=upper[budget]={(1<<count)-1};continue;}
            for(int f=0;f<(1<<count);f++) {
                bool fits=true,lo=true,hi=true;
                for(int j=0;j<count;j++)if((f>>j&1)&&div[j]>budget)fits=false;
                if(!fits)continue;
                for(int a=0;a<count;a++){
                    int v=0;for(int j=0;j<count;j++)if((f>>j&1)&&(a&j)==j)v+=sgn[j];
                    if(v>(a==0))lo=false;if(v<(a==0))hi=false;
                }
                if(lo)lower[budget].push_back(f);
                if(hi)upper[budget].push_back(f);
            }
            // Remove pointwise-dominated formulas. Keep zero among tied best witnesses.
            for(auto ptr:{&lower[budget],&upper[budget]}){
                bool islow=ptr==&lower[budget];std::vector<int> keep;
                for(int f:*ptr){bool dominated=false;
                    for(int g:*ptr){if(f==g)continue;bool better=true,strict=false;
                        for(int a=0;a<count;a++){int x=0;for(int j=0;j<count;j++)if((a&j)==j)x+=sgn[j]*((g>>j&1)-(f>>j&1));
                            if(!islow)x=-x;if(x<0)better=false;if(x>0)strict=true;}
                        if(better&&strict){dominated=true;break;}}
                    if(!dominated)keep.push_back(f);
                }*ptr=keep;
            }
        }
    }
    template<class Num,class Source>
    std::array<Num,3> price(int d,long long q,int sign,Source source,std::array<unsigned,3>* formulas=nullptr)const {
        assert(d>0&&d<=q);int budget=std::min<long long>(W,q/d);
        const auto &fs=sign>0?lower[budget]:upper[budget];
        std::array<std::array<Num,3>,8> rows;
        if(fs.size()==1){auto result=std::array<Num,3>{};
            for(int j=0;j<count;j++)if(fs[0]>>j&1){int h=d*div[j];assert(h<=q);auto x=source(h);
                for(int k=0;k<3;k++)result[k]+=sgn[j]*x[k];}
            if(formulas)formulas->fill(fs.front());return result;
        }
        for(int j=0;j<count;j++)if(div[j]<=budget)rows[j]=source(d*div[j]);
        std::array<Num,3> best{};bool started=false;
        for(int f:fs){std::array<Num,3> b{};
            for(int j=0;j<count;j++)if(f>>j&1)for(int k=0;k<3;k++)b[k]+=sgn[j]*rows[j][k];
            for(int k=0;k<3;k++)if(!started||(sign>0?b[k]>best[k]:b[k]<best[k])){best[k]=b[k];if(formulas)(*formulas)[k]=f;}
            started=true;
        }return best;
    }
};
