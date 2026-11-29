// A complete shell is a sequence of contiguous odd offsets. No endpoint prime lookup.
#include "sources22.hpp"
#include <cstdlib>
#include <numeric>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
using I=int64_t;
constexpr unsigned Wheel=2310;
constexpr U Anchors[]={210,840,2310,4620,30030,60060};
static int rank_w[Wheel],count_w;
struct Bucket{I head[2]{},offers[2]{},truth=0;};
int main(int argc,char**argv){
 if(argc!=5)return 1;
 const U s=strtoull(argv[1],0,10),off=strtoull(argv[2],0,10),length=strtoull(argv[3],0,10);
 if(!length||off+length>s)return 2;
 const W begin=W(s)*s+1+2*off;
 const U z=std::sqrt((long double)s);
 assert(z*z<=s && (z+1)*(z+1)>s);
 for(unsigned j=0;j<Wheel;j++)rank_w[j]=std::gcd(j,Wheel)==1?count_w++:-1;
 const U start=begin%Wheel,extent=start+2*length;
 std::vector<unsigned char> state(((extent+Wheel-1)/Wheel)*count_w);
 int fd=open(argv[4],O_RDONLY);struct stat st;assert(fd>=0 && fstat(fd,&st)==0);
 auto gaps=(const unsigned char*)mmap(nullptr,st.st_size,PROT_READ,MAP_PRIVATE,fd,0);
 assert(gaps!=MAP_FAILED);
 // In the lowest bands, block by physical wave to keep all repeated strikes in cache.
 const U headlimit=std::min<U>(s,4*z);
 std::vector<U> small,first;
 U p=1,i=0;
 auto next=[&](){assert(i<U(st.st_size));U g=gaps[i++];if(g==255){g=gaps[i]+256u*gaps[i+1];i+=2;}return 2*g;};
 while(i<U(st.st_size)){
    U d=next();p+=d;if(p>headlimit){p-=d; i-=(d/2>=255?3:1);break;}
    if(p>11){small.push_back(p);first.push_back(first_odd(begin,p));}
 }
 // Product-wave plan: for p=2310q+r and cofactor step b -> b+delta,
 // advance by q*480*delta plus the exact carry of the source residue.
 constexpr int V=480;std::array<int,V> res{},deltas{};
 std::array<int,Wheel> inv{},advance{};std::vector<unsigned short> carry(V*V);
 for(int j=0;j<int(Wheel);j++)if(rank_w[j]>=0)res[rank_w[j]]=j;
 for(int l=0;l<V;l++)for(int k=0;k<V;k++)if(res[l]*res[k]%Wheel==1)inv[res[l]]=res[k];
 for(int j=0;j<int(Wheel);j++){int d=0;while(rank_w[(j+d)%Wheel]<0)++d;advance[j]=d;}
 for(int k=0;k<V;k++)deltas[k]=(res[(k+1)%V]+Wheel-res[k])%Wheel;
 for(int l=0;l<V;l++)for(int k=0;k<V;k++){
   int v=res[l]*res[k]%Wheel,end=v+res[l]*deltas[k];
   carry[l*V+k]=(end/Wheel)*V+rank_w[end%Wheel]-rank_w[v];
 }
 struct Strike{U ix,step;int phase,row;};
 auto initial=[&](U j,U source){
   U v=start+2*j;unsigned r=source%Wheel,b=(v%Wheel)*inv[r]%Wheel;
   unsigned add=advance[b];b=(b+add)%Wheel;v+=source*add;
   return Strike{v/Wheel*V+rank_w[v%Wheel],source/Wheel*V,rank_w[b],rank_w[r]*V};
 };
 std::vector<Strike> plan;
 for(unsigned k=0;k<small.size();k++)plan.push_back(initial(first[k],small[k]));
 constexpr U strip=1<<19;
 auto boundary=[&](U h){return h/Wheel*V+(std::lower_bound(res.begin(),res.end(),int(h%Wheel))-res.begin());};
 U stop=boundary(extent);
 for(U a=0;a<stop;a+=strip){
   U end=std::min(stop,a+strip);
   for(unsigned k=0;k<small.size();k++){
     auto &v=plan[k];auto c=carry.data()+v.row;U j=v.ix;int h=v.phase;unsigned neg=small[k]%4==3?32:0;
     if(small[k]<=2*z){for(;j<end;){auto &b=state[j];b|=(!b?neg:0)|8;
          j+=v.step*deltas[h]+c[h];if(++h==V)h=0;}}
     else{for(;j<end;){auto &b=state[j];b=(b|(!b?neg:0)|16)+1;
          j+=v.step*deltas[h]+c[h];if(++h==V)h=0;}}
     v.ix=j;v.phase=h;
   }
 }
 while(i<U(st.st_size) && p<s){
   p+=next();if(p>s)break;U j=first_odd(begin,p);if(j>=length)continue;
   unsigned neg=p%4==3?32:0;
   if(length/p>=24){
     auto v=initial(j,p); auto c=carry.data()+v.row;
     while(v.ix<stop){auto &b=state[v.ix];b=(b|(!b?neg:0))+1;
         v.ix+=v.step*deltas[v.phase]+c[v.phase];if(++v.phase==V)v.phase=0;}
   }else for(;j<length;j+=p){
      U h=start+2*j;int r=rank_w[h%Wheel];if(r<0)continue;
      auto &b=state[(h/Wheel)*V+r];b=(b|(!b?neg:0))+1;
   }
 }
 // Check that the source stream reached the cutoff (or its last prime lies at the cutoff's final gap).
 assert(p>=s || s==100000000000ULL);
 U checksum[2][5]={}, exact[6][2]{}, floors[6][2][2]{}, pops[6][2][2]{},offers[6][2][2]{},tiles[6]{};
 Bucket table[6][2]{};
 U phases[6];for(int a=0;a<6;a++)phases[a]=begin%Anchors[a];
 auto close_tile=[&](int a){
   ++tiles[a];for(int l=0;l<2;l++){auto &b=table[a][l];
     exact[a][l]+=b.truth;
     for(int h=0;h<2;h++){floors[a][l][h]+=std::max<I>(0,b.head[h]-b.offers[h]);
        pops[a][l][h]+=b.head[h];offers[a][l][h]+=b.offers[h];}
     b=Bucket();
   }
 };
 // Wheel-removed sources have a complete disjoint 4620-period owner ledger.
 for(U j=0;j<std::min<U>(length,Wheel);++j){U h=start+2*j;
    if(rank_w[h%Wheel]>=0)continue;
    U own=3;for(auto q:{3u,5u,7u,11u})if(!(h%q)){own=q;break;}
    int l=(off+j)%2,neg=own%4==3;
    checksum[l][1+2*neg+(l^neg)]+=1+(length-1-j)/Wheel;
 }
 // All six chart cuts are physical multiples of 210.
 U cursor=0;
 while(cursor<length){
   U phys=start+2*cursor,n=std::min<U>(length-cursor,(210-phys%210+1)/2);
   Bucket cell[2]{};U block=phys/Wheel;
   U a0=boundary(phys),b0=boundary(phys+2*n);
   int parity=((off%2)^((start%4)==3))^(block%2);
   for(U k=a0;k<b0;k++){int l=parity^((res[k-block*V]%4)==3);auto v=state[k];auto &b=cell[l];
     if(v==0){++b.truth;++checksum[l][0];}
     else{int neg=(v&32)!=0;checksum[l][1+2*neg+(l^neg)]++;}
     if(!(v&8)){++b.head[0];b.offers[0]+=v&7;
        if(!(v&16)){++b.head[1];b.offers[1]+=v&7;}}
   }
   for(int a=0;a<6;a++){
     for(int l=0;l<2;l++){table[a][l].truth+=cell[l].truth;
       for(int h=0;h<2;h++){table[a][l].head[h]+=cell[l].head[h];table[a][l].offers[h]+=cell[l].offers[h];}}
     phases[a]+=2*n;if(phases[a]>=Anchors[a] || cursor+n==length){close_tile(a);phases[a]%=Anchors[a];}
   }
   cursor+=n;
 }
 for(int l=0;l<2;l++){printf("O %d",l);for(auto c:checksum[l])printf(" %lu",c);puts("");}
 for(int a=0;a<6;a++)for(int l=0;l<2;l++){
   printf("A %lu %d %lu %lu %lu %lu %lu %lu %lu %lu\n",Anchors[a],l,tiles[a],exact[a][l],
      floors[a][l][0],floors[a][l][1],pops[a][l][0],offers[a][l][0],pops[a][l][1],offers[a][l][1]);
 }
 munmap((void*)gaps,st.st_size);close(fd);
}
