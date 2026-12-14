// Rebuild #171 by quotient shear. No evaluator headers, owner arrays or row ranks.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using I=int64_t;

struct Result {
    I sq=0,both=0,cube=0,repeats=0;
};

int main(int argc,char* argv[]){
    assert(argc==5);
    const I W=stoll(argv[1]),h=stoll(argv[2]),T=stoll(argv[3]),z=stoll(argv[4]);
    const I U=(T+h)*W-1;
    vector<I> bank,heads;
    for(I d=2; d*d<=U || d<98*98; ++d){
        bool fresh=true;
        for(I p:bank){
            if(p*p>d)break;
            if(d==p*(d/p)){fresh=false;break;}
        }
        if(fresh)bank.push_back(d);
    }
    I anchor=1,base=0;
    for(I p:bank){
        if(anchor<W){anchor*=p;base=p;}
        if(anchor==W && p<=97 && p<z)heads.push_back(p);
    }
    assert(anchor==W);
    heads.push_back(z);
    vector<I> cubes;
    for(I y:heads)cubes.push_back((y+1)*(y+1)*(y+1));
    int n=int(heads.size());
    vector<Result> res(n+1);
    I lo,hi,late=0,wide=0;
    // First possible t at row threshold R is floor(R/W)+1-h.
    while(cin>>lo>>hi){
        const I right=(hi+h)*W-1;
        auto starts=[&](I R){return max<I>(0,hi+1-max(lo,R/W+1-h));};
        for(I p:bank){
            if(p<=z) continue;
            if(p*p>right)break;
            late+=starts(p*p); wide+=starts(2*p*p);
            for(int j=0;j<n;++j){
                I y=heads[j],k=(y+1)*(y+1);
                res[j].sq+=starts(p*max(p,k));
                res[j].both+=starts(p*max(2*p,k));
            }
        }
        // a <= b, a > y, a*b <= U/p < (y+1)^3. At y=z no
        // leak is possible. Otherwise b < 98^2 and u < min(a,98)^3.
        for(I a:bank){
            if(a<=base)continue;
            if(a*a>right/(z+1) || a*a>=98*98*98)break;
            I lim=min<I>(98,a);
            int k=int(lower_bound(heads.begin(),heads.end(),a)-heads.begin());
            assert(k>=1 && k<n);
            for(auto it=lower_bound(bank.begin(),bank.end(),a);it!=bank.end();++it){
                I b=*it,u=a*b;
                if(u>=lim*lim*lim || u>right/(z+1))break;
                I pLo=max(z+1,(lo*W-1)/u+1),pHi=min(u/2,right/u);
                if(pHi<pLo)continue;
                for(auto p=lower_bound(bank.begin(),bank.end(),pLo);p!=bank.end() && *p<=pHi;++p){
                    I x=*p*u;
                    for(I t=max(lo,x/W+1-h);t<=min(hi,x/W);++t){
                        // Strict upper cut is (t+h)*W <= p*(y+1)^3.
                        I threshold=((t+h)*W-1)/(*p)+1;
                        int m=int(lower_bound(cubes.begin(),cubes.begin()+k,threshold)-cubes.begin());
                        if(m<k){
                            ++res[m].cube;--res[k].cube;
                            if(a==b){++res[m].repeats;--res[k].repeats;}
                        }
                    }
                }
            }
        }
    }
    cout<<late<<" "<<wide<<"\n";
    for(int j=0;j<n;++j){
        if(j){res[j].cube+=res[j-1].cube;res[j].repeats+=res[j-1].repeats;}
        cout<<heads[j]<<" "<<res[j].sq<<" "<<res[j].both<<" "
            <<res[j].cube<<" "<<res[j].repeats<<"\n";
    }
}
