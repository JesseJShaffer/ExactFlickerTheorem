// Independent head-by-head physical rank and signed-debit verification.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <gmpxx.h>
#include <limits>
using std::vector;
using std::string;
using i64=int64_t;
using i128=__int128_t;
using cpp_int=mpz_class;
string digits(i128 v){
    if(v<0)return "-"+digits(-v);
    if(v==0)return "0";
    string s;while(v){s.push_back(char('0'+v%10));v/=10;}
    std::reverse(s.begin(),s.end());return s;
}
i128 shape(int k,int r,int form){
    auto cubic=[](i128 t,int R){return t*t*(3*R-2*t);};
    if(form==1){
        i128 t=r+1-k;
        return t*t*t*(10*i128(r)*r-15*r*t+6*t*t);
    }
    if(form==2)return (k<=r ? 32*cubic(r+1-k,r) : 0)-cubic(2*r+1-k,2*r);
    return 0;
}
struct Physical {
    int n,m,Q,cap,R,form,head,peak_dummy;
    i64 L,E,begin,end,len;
    int width;
    i128 peak;
    vector<int> small,prime_list,side;
    vector<int> gwin,uwin,owner;
    vector<i128> w;
    i64 changes=0,tree_slots=0;
    void setup(){
        L=i64(n)*n;E=i64(n+m)*(n+m);
        width=form==1?R:form==2?2*R:0;
        begin=L+1-width;end=E-1+width;len=end-begin+1;
        peak=form==0?1:form==3?n*n:form==1?i128(R)*R*R*R*R:24*i128(R)*R*R;
        small.assign(Q+1,0);
        for(int i=2;i<=Q;i++)if(!small[i]){
            for(int k=i;k<=Q;k+=i)small[k]=i;
            if(i<=cap)prime_list.push_back(i);
        }
        auto first=[&](int d){return (d-begin%d)%d;};
        owner.assign(len,cap+1);
        for(int p:prime_list)for(i64 i=first(p);i<len;i+=p)if(owner[i]>p)owner[i]=p;
        w.resize(len);side.resize(len);
        for(i64 i=0;i<len;i++){
            i64 addr=begin+i;
            if(addr<=L||addr>=E){
                int k=addr<=L?L+1-addr:addr-E+1;
                w[i]=shape(k,R,form);side[i]=w[i]>0?1:w[i]<0?-1:0;
            }else{
                side[i]=2;w[i]=form==3?i128(addr-L)*(2*n-(addr-L)):peak;
            }
        }
        for(int i=1;i<m;i++){auto j=i64(n+i)*(n+i)-begin;side[j]=0;w[j]=0;}
    }
    void tree(bool upper,bool best,const vector<int>& ds){
        vector<vector<int>> byprime(cap+1);vector<int> score(len,1);
        bool unit=false;
        for(int v:ds){
            assert(v>=1&&v<=Q);
            if(v==1){unit=true;continue;}
            int h=small[v];assert(h<=cap);
            int sign=1;
            for(int k=v;k>1;){int q=small[k];k/=q;assert(k%q);sign=-sign;}
            byprime[h].push_back(sign*v);
        }
        assert(unit);
        for(int p:prime_list){
            for(int key:byprime[p]){
                int v=std::abs(key),sign=key<0?-1:1;
                for(i64 i=(v-begin%v)%v;i<len;i+=v)score[i]+=sign;
            }
            for(i64 i=(p-begin%p)%p;i<len;i+=p){
                assert(upper?score[i]>=0:score[i]<=0);changes++;
            }
            if(best&&p==head){if(upper)uwin=score;else gwin=score;}
        }
        for(i64 i=0;i<len;i++)assert(upper?score[i]>=int(owner[i]>cap):score[i]<=int(owner[i]>cap));
        tree_slots+=len;
    }
    void verify(){
        setup();
        int lower,upper;std::cin>>lower>>upper;
        for(int k=0;k<lower+upper;k++){
            int best,count;std::cin>>best>>count;vector<int> terms(count);
            for(auto& d:terms)std::cin>>d;
            tree(k>=lower,best,terms);
        }
        int wheel;std::cin>>wheel;
        if(wheel>=0){
            vector<int> ps(wheel);for(auto& p:ps){std::cin>>p;assert(p<=head);}
            uwin.assign(len,1);
            for(auto p:ps)for(i64 i=(p-begin%p)%p;i<len;i+=p)uwin[i]=0;
        }
        assert(gwin.size()==size_t(len)&&uwin.size()==size_t(len));
        int nroot;cpp_int den;std::cin>>nroot>>den;
        vector<cpp_int> roots(2*width);
        for(int k=0;k<nroot;k++){
            int d;cpp_int v;std::cin>>d>>v;assert(d*d<=Q);
            for(i64 i=(d-begin%d)%d;i<width;i+=d)roots[i]+=v;
            for(i64 i=(d-E%d)%d;i<width;i+=d)roots[width+i]+=v;
        }
        i128 ext=0,core=0,credit=0,fee=0;cpp_int sosfee=0; i64 tally=0,neighbors=0;
        // Wheel or subtree was selected for every experiment in the released grid.
        for(i64 i=0;i<len;i++){
            i64 addr=begin+i;
            int g=gwin[i],u=uwin[i],clear=int(owner[i]>head);
            assert(g<=clear&&u>=clear);
            i128 value=w[i]*g;ext+=value;
            if(side[i]==2){core+=value;tally++;}
            if(side[i]==-1)credit-=value;
            if(side[i]==1)fee+=w[i]*u;
            if(addr<=L||addr>=E){
                int j=addr<=L?int(i):width+int(addr-E);
                cpp_int sq=roots[j]*roots[j];assert(sq>=clear*den*den);
                if(clear)assert(roots[j]==den);
                if(side[i]==1){assert(w[i]<=std::numeric_limits<long>::max());sosfee+=static_cast<long>(w[i])*sq;}
                assert(value+(side[i]==-1?-value:0)-(side[i]==1?w[i]*u:0)<=0);
                neighbors++;
            }
        }
        assert(tally==2LL*n*m+i64(m)*(m-1));
        assert(ext+credit-fee<=core);
        std::cout<<changes<<" "<<tree_slots<<" "<<len<<" "<<tally<<" "<<neighbors<<" "
                 <<digits(ext)<<" "<<digits(core)<<" "<<digits(credit)<<" "<<digits(fee)<<" "
                 <<sosfee<<" "<<den*den<<"\n";
    }
};

int main(){
    std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
    int rows;std::cin>>rows;
    while(rows--){
        Physical s;std::cin>>s.n>>s.m>>s.Q>>s.cap>>s.R>>s.form>>s.head;s.verify();
    }
}
