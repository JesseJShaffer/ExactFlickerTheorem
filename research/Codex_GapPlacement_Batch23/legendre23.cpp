// A complete shell is a sequence of contiguous odd offsets. No endpoint prime lookup.
#include "sources.hpp"
#include <cstdlib>
#include <numeric>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
using I=int64_t;
constexpr unsigned Wheel=2310;
constexpr U Anchors[]={30,60,210,420,840,2310};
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
 const U headlimit=std::min<U>(s,8*z);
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
     else{unsigned mask=small[k]<=4*z?16:64;for(;j<end;){auto &b=state[j];b=(b|(!b?neg:0)|mask)+1;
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
 // The first owner is recorded separately from the number of distinct tail offers.
 // If a head survivor has m hits, its contribution to Q-T is m-1 (prime: -1).
 U owners[2][5]{},heads[2][3]{},offers[2][3]{};
 for(U j=0;j<std::min<U>(length,Wheel);++j){
   U v=start+2*j;if(rank_w[v%Wheel]>=0)continue;
   U owner=3;for(auto q:{3u,5u,7u,11u})if(!(v%q)){owner=q;break;}
   int lane=(off+j)%2, neg=owner%4==3;
   owners[lane][1+2*neg+(lane^neg)]+=1+(length-1-j)/Wheel;
 }
 // Internal segment boundaries are common wave edges. Keep both clipped outer cells.
 constexpr int Frame=9240, Cells=Frame/30;
 const U frame_phase=begin%Frame;
 U total_tiles[6]{}, hist[6][2][3][2311]{};
 struct Addrs{unsigned short cell;unsigned char lane;};
 std::array<Addrs,Cells*30*480/2310> coords{};
 int ncoord=0;
 for(int r=1;r<Frame;r+=2)if(rank_w[r%Wheel]>=0)coords[ncoord++]={static_cast<unsigned short>(r/30),static_cast<unsigned char>(r%4==3)};
 assert(unsigned(ncoord)==coords.size());
 U cursor=boundary(start);
 for(U f=0;f<frame_phase+2*length;f+=Frame){
    const U l=f<frame_phase?frame_phase-f:0, end=std::min<U>(Frame,frame_phase+2*length-f);
    if((l|1UL)>=end)continue;
    int16_t delta[Cells][2][3]{};
    unsigned left=boundary(l),right=boundary(end);
    for(unsigned ix=left;ix<right;++ix){
       unsigned v=state[cursor++];int lane=coords[ix].lane;
       if(v){int neg=(v&32)!=0;++owners[lane][1+2*neg+(lane^neg)];}
       else ++owners[lane][0];
       if(v&8)continue;
       unsigned m=v&7; auto c=coords[ix].cell;
       ++heads[lane][0];offers[lane][0]+=m;delta[c][lane][0]+=int(m)-1;
       if(v&16)continue;
       ++heads[lane][1];offers[lane][1]+=m;delta[c][lane][1]+=int(m)-1;
       if(v&64)continue;
       ++heads[lane][2];offers[lane][2]+=m;delta[c][lane][2]+=int(m)-1;
    }
    // Sum the 30-cells before clipping the positive part on each chart.
    for(int a=0;a<6;++a){
      int step=Anchors[a]/30, c0=l/30, c1=(end-1-(end%2))/30+1;
      for(int j=c0;j<c1;){
        int until=std::min(c1,(j/step+1)*step);
        int d[2][3]{};
        for(;j<until;++j)for(int lane=0;lane<2;++lane)for(int h=0;h<3;++h)d[lane][h]+=delta[j][lane][h];
        ++total_tiles[a];
        for(int lane=0;lane<2;++lane)for(int h=0;h<3;++h){
          int excess=std::max(0,d[lane][h]);assert(excess<=2310);
          ++hist[a][lane][h][excess];
        }
      }
    }
 }
 assert(cursor==stop);
 for(int l=0;l<2;++l){
    printf("O %d",l);for(auto v:owners[l])printf(" %lu",v);puts("");
    for(int h=0;h<3;++h)printf("B %d %d %lu %lu\n",l,h,heads[l][h],offers[l][h]);
 }
 for(int a=0;a<6;++a)for(int l=0;l<2;++l)for(int h=0;h<3;++h){
   printf("H %lu %d %d %lu",Anchors[a],l,h,total_tiles[a]);
   for(int e=0;e<=2310;++e)if(hist[a][l][h][e])printf(" %d:%lu",e,hist[a][l][h][e]);
   puts("");
 }
 munmap((void*)gaps,st.st_size);close(fd);
}
