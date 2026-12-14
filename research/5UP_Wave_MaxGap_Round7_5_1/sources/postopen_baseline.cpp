// Reference only. This executable is invoked AFTER forecast bytes are frozen.
// Independent odd-slot square-frontier bank and direct proper-owner strike unions.
#include <cstdint>
#include <vector>
#include <array>
#include <algorithm>
#include <iostream>
#include <cassert>
#include <string>
using U=uint64_t;using W=unsigned __int128;
static U root(U n){U l=0,h=1;while(W(h)*h<=n)h*=2;while(h-l>1){U m=l+(h-l)/2;if(W(m)*m<=n)l=m;else h=m;}return l;}
static U ceildiv(U a,U b){return a/b+(a%b!=0);}
static U odd(U x){return x+(x%2==0);}
struct Bank{std::vector<U> p{2};U visits=0,strikes=0,extensions=0;explicit Bank(U B){std::vector<uint8_t> comp(B/2+1,0);comp[0]=1;U m=2;while(m<B){U t=std::min(B,(m+1)*(m+1)-1);extensions++;for(U q:p){if(q*q>t)break;if(q==2)continue;U s=std::max(q*q,ceildiv(m+1,q)*q);if(s%2==0)s+=q;for(U x=s;x<=t;x+=2*q){comp[x/2]=1;strikes++;}}for(U x=odd(m+1);x<=t;x+=2){visits++;if(!comp[x/2])p.push_back(x);}m=t;}}};
struct Mask{U L,H,first;std::vector<uint8_t> c;U strikes=0;Mask(const Bank&b,U l,U h,U z):L(l),H(h),first(odd(l)),c(first>h?0:(h-first)/2+1,0){if(first==1&&!c.empty())c[0]=1;for(U q:b.p){if(q>z||q*q>H)break;if(q==2)continue;U s=std::max(q*q,ceildiv(first,q)*q);if(s%2==0)s+=q;for(U x=s;x<=H;x+=2*q){c[(x-first)/2]=1;strikes++;}}}bool clear(U x)const{assert(x>=L&&x<=H&&x%2);return !c[(x-first)/2];}};
int main(){std::vector<U> Ns{100000,1000000,2000000,5000000,10000000};std::vector<U> As{210,420,840,1680};std::vector<U> Es{518400,10000000};U count=6720;Bank b(root(Ns.back()*(Ns.back()+1)+2*root(Ns.back())));std::cout<<"{\"reference_bank\":{\"source_primes\":"<<b.p.size()<<",\"source_odd_visits\":"<<b.visits<<",\"source_strike_attempts\":"<<b.strikes<<",\"square_extensions\":"<<b.extensions<<"},\"centered\":[";bool first=true;
 for(U N:Ns){U T=N*(N+1),h=2*root(N),L=T-h,H=T+h,z=2*h+1;Mask head(b,L,H,z),full(b,L,H,root(H));U R=0,C=0,PA=0;for(U x=odd(L);x<=H;x+=2){if(head.clear(x)){R++;if(full.clear(x))PA++;else C++;}else assert(!full.clear(x));}assert(R==C+PA);if(!first)std::cout<<",";first=false;std::cout<<"{\"N\":"<<N<<",\"R\":"<<R<<",\"C\":"<<C<<",\"PA\":"<<PA<<",\"head_strikes\":"<<head.strikes<<",\"full_strikes\":"<<full.strikes<<",\"odd_positions\":"<<head.c.size()<<"}";}
 U max=As.back()*count-1;Mask all(b,1,max,root(max));std::cout<<"],\"wave_reference_strikes\":"<<all.strikes<<",\"waves\":[";first=true;for(U A:As){if(!first)std::cout<<",";first=false;std::cout<<"{\"A\":"<<A<<",\"PA\":[";for(U j=0;j<count;j++){U n=0;for(U x=odd(j*A);x<(j+1)*A;x+=2)n+=all.clear(x);if(j==0)n++; // 2 is in initial frame, odd reference excludes it
 if(j){std::cout<<",";}std::cout<<n;}std::cout<<"]}";}
 std::cout<<"],\"goldbach\":[";first=true;for(U E:Es){U fullpairs=0;for(U p=3;p<E/2;p+=2)fullpairs+=all.clear(p)&&all.clear(E-p);for(U z:{127ULL,251ULL}){Mask head(b,1,E,z);U R=0,cm=0,cp=0,cc=0,G=0,fringe=0;for(U p=3;p<E/2;p+=2){bool a=all.clear(p),c=all.clear(E-p);if(p<=z){fringe+=a&&c;continue;}if(!head.clear(p)||!head.clear(E-p)){assert(!(a&&c));continue;}R++;cm+=!a;cp+=!c;cc+=!a&&!c;G+=a&&c;}assert(G+cm+cp==R+cc&&G+fringe==fullpairs);if(!first)std::cout<<",";first=false;std::cout<<"{\"E\":"<<E<<",\"z\":"<<z<<",\"V\":"<<R<<",\"C_minus\":"<<cm<<",\"C_plus\":"<<cp<<",\"C_intersection\":"<<cc<<",\"G\":"<<G<<",\"fringe_pairs\":"<<fringe<<",\"full_unordered_pairs\":"<<fullpairs<<",\"head_strike_attempts\":"<<head.strikes<<"}";}}
 std::cout<<"]}\n";return 0;}
