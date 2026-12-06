// Enumerate the two prime factors on opposite sides of N. Cofactor ranks are
// stored modulo 256; no queried increment has as many as 256 candidate odd slots.
#define main reference_scan_main
#include "scan.cpp"
#undef main
struct PrimeRank{
 std::vector<unsigned char> ranks;
 explicit PrimeRank(int limit){
    int count=(limit+1)/2;
    std::vector<bool> flags(count,true);flags[0]=false;
    for(int p=3;p<=limit/p;p+=2)if(flags[p/2])
       for(int i=p*p/2;i<count;i+=p)flags[i]=false;
    ranks.resize(count);unsigned char sum=0;
    for(int i=0;i<count;i++){sum+=flags[i];ranks[i]=sum;}
 }
 unsigned char at(u64 v)const{return ranks[(v-1)/2];}
};
int chosen_cut=0;
void rough_stripe(int a,int b,std::vector<int>& R,int start){
 i64 L=i64(a)*a,U=i64(b+1)*(b+1)-1,base=L/30,limit=U/30+1;
 int y=chosen_cut?chosen_cut:root3(U);
 std::vector<Next> steps;
 // Square onset omits primes themselves and captures every composite owner.
 const bool preset=L>small*small && root3(L)>small;
 for(int p:ps){
    if(p>y)break;if(p<7||(preset&&p<=small))continue;
    i64 f=std::max(i64(p),(30*base+p-1)/p);
    Next st{p,{},{}};
    for(int j=0;j<8;j++){int r=rems[j];i64 k=f+(r-f%30+30)%30;st.off[j]=p*k/30-base;st.mask[j]=~(1u<<bitof[p%30*r%30]);}
    steps.push_back(st);
 }
 std::vector<unsigned char> buf(chunk);int n=a;
 for(i64 k=base;k<limit;k+=chunk){
    int len=std::min<i64>(chunk,limit-k);std::memset(buf.data(),255,len);
    if(preset)for(const auto& pat:patterns){
       const auto src=&pat.mask[k%pat.period];for(int i=0;i<len;i++)buf[i]&=src[i];
    }
    for(auto& e:steps)strike(e,buf.data(),len);
    i64 first=8*k,last=first+len*8;
    for(;n<=b;n++){
        i64 l=rank30(i64(n)*n),h=rank30(i64(n+1)*(n+1)-1);
        int low=std::max(l,first)-first,high=std::min(h,last)-first;
        if(high>low)R[n-start]+=pop(buf.data(),low,high);
        if(h>last)break;
    }
 }
}
int main(int argc,char**argv){
 if(argc!=5)return 2;
 int lo=std::atoi(argv[1]),hi=std::atoi(argv[2]);
 if(lo<8||lo>hi||hi>3500000)return 2;
 init(std::max(hi+1,small));std::string mode=argv[4];
 std::vector<u64>squares(hi-lo+2);
 for(int n=lo;n<=hi+1;n++)squares[n-lo]=u64(n)*n-1;
 std::vector<int>R(squares.size()),S(R.size());
 if(mode=="floor18500")chosen_cut=18499;
 if(mode!="rough" && !chosen_cut){
    i64 end=squares.back();
    PrimeRank ranks(end/std::max(i64(1),root3(end))+4);
    // For p<=hi the maximum qualifying cofactor occurs at the upper end or
    // just below p^3; its global maximum is bounded by end / floor(cuberoot(end)).
    std::vector<u64> inv;std::vector<int> last;
    for(int p:ps){
       inv.push_back(~u64(0)/p+1);i64 v=p<=root3(end)?i64(p)*p*p:end+1;
       int i=std::lower_bound(squares.begin()+1,squares.end(),u64(v))-squares.begin();
       last.push_back(std::min(hi,lo+i-2));
    }
    #pragma omp parallel for schedule(dynamic,1)
    for(int a=lo;a<=hi;a+=2048){
       int b=std::min(a+2047,hi);
       for(size_t j=3;j<ps.size()&&ps[j]<=b;j++){
          int p=ps[j],s=std::max(a,p),t=std::min(b,last[j]);
          if(s>t)continue;
          assert((2ULL*t+p)/p<510);
          auto iv=inv[j];
          // For x below 2^64/p, ceil(2^64/p) gives exact floor(x/p).
          // The last few large p require a one-unit correction.
          auto quo=[&](u64 x){u64 q=(__uint128_t(x)*iv)>>64;return q-(q*p>x);};
          unsigned char old=ranks.at(quo(u64(s)*s));
          if(squares[t-lo+1]<=~u64(0)/p){
             for(int n=s;n<=t;n++){
               u64 q=(__uint128_t(squares[n-lo+1])*iv)>>64;auto v=ranks.at(q);
               S[n-lo]+=static_cast<unsigned char>(v-old);old=v;
             }
          }else for(int n=s;n<=t;n++){
               auto v=ranks.at(quo(squares[n-lo+1]));
               S[n-lo]+=static_cast<unsigned char>(v-old);old=v;
          }
       }
    }
 }
 if(mode!="semi"){
    std::vector<std::pair<int,int>>tiles;
    for(int n=lo;n<=hi;){
       int b=std::min(n+127,hi);
       while(!chosen_cut&&b>n&&rankp[root3(squares[b-lo+1])]!=rankp[root3(squares[n-lo+1])])--b;
       tiles.emplace_back(n,b);n=b+1;
    }
    #pragma omp parallel for schedule(dynamic,1)
    for(size_t j=0;j<tiles.size();j++)rough_stripe(tiles[j].first,tiles[j].second,R,lo);
 }
 std::ofstream out(argv[3],std::ios::binary);
 for(int n=lo;n<=hi;n++){int i=n-lo;int t[3]={n,int(rank30(squares[i+1])-rank30(u64(n)*n))-R[i]+S[i],S[i]};out.write((char*)t,12);}
}
