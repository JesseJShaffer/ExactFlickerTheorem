// Full physical address factor strikes on the sealed deep subset.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>
#include <omp.h>
using U=uint64_t;using I=uint32_t;using S=int64_t;
constexpr I T[8]={1,2,6,30,210,2310,30030,510510},P[8]={1,2,3,5,7,11,13,17};
I root(U x){I a=0,b=2000000;while(b-a>1){I k=(a+b)/2;if(U(k)*k<=x)a=k;else b=k;}return a;}
struct Row{std::array<I,12> count,rough,wave;};
struct Adr{I fa[10];uint8_t len=0;};
struct Loc {I w=1;U cur=0;S f5=0,f7=0;I l5=0,l7=0;
 void flush(){if(f5>0)l5+=(f5+14)/15;if(f7>0)l7+=(f7+27)/28;f5=f7=0;}
 void add(U m,S a,S b){if(m/w!=cur){flush();cur=m/w;}f5+=a;f7+=b;}
};
struct Counts{
 I n,id,x0,x1,head,P,phi,R,D1,single,extra,coprime_phi,rank[9],L5[6],L7[6],masked64,maskedW,fib64,fibW;
};
struct Zone{U l,h;I w,head;};
std::array<Zone,12> zones(I n,const Row&r,I H){
 U l=U(n)*n+1,h=U(n+1)*(n+1),c=U(n)*(n+1);
 I ix=std::upper_bound(T,T+8,n)-T-1,w=T[ix],s=T[ix-1],t=root(n);
 std::array<Zone,12> z;
 auto make=[&](I f,U x,U y,I wm,I qh){z[f]={std::max(l,x),std::min(h,y),wm,qh};};
 auto a=[&](I f,U x,U y){make(f,x,y,w,P[ix]);};
 a(0,l,h);a(1,c-2*t,c+2*t+1);a(2,c>4*t?c-4*t:0,c+4*t+1);
 a(3,l,l+4*t);a(4,l,l+z[1].h-z[1].l);
 for(I f=5;f<=8;f++){I wm=f<7?w:s;U k=(l+wm-1)/wm+r.wave[f];make(f,k*wm,(k+1)*wm,wm,P[ix-(f>=7)]);}
 U k=c/w*w;if(c-k>k+w-c)k+=w;
 I widths[]={2*t,H,w/2};for(int j=0;j<3;j++){I hh=widths[j];a(9+j,k>hh?k-hh:0,k+hh+1);}
 return z;
}
struct Deep {std::vector<I> ps;
 void calc(I n,const Row&ref,I H,Counts*out)const{
   auto z=zones(n,ref,H);U l=U(n)*n+1,h=U(n+1)*(n+1);
   std::vector<Adr> bank(2*n);
   // Readable physical wave/slot and quotient/remainder at every strike.
   for(I q:ps){if(q>n)break;for(U u=(l+q-1)/q;u<h/q+(h%q!=0);u++){
      U m=u*q,tw=m/z[0].w,slot=m%z[0].w;assert(tw*z[0].w+slot==u*q && m%q==0 && l<=m&&m<h);
      Adr &d=bank[m-l];assert(d.len<10);d.fa[d.len++]=q;
   }}
   for(I i=0;i<12;i++){
     Zone a=z[i];Counts &c=out[i];c={};c.n=n;c.id=i;c.x0=a.l-l;c.x1=a.h-l;c.head=a.head;
     I width=a.h-a.l;c.single=std::upper_bound(ps.begin(),ps.end(),n)-std::upper_bound(ps.begin(),ps.end(),std::min(n,std::max(a.head,width)));
     Loc ls[6];I ws[6]={width,24,64,210,2310,a.w};for(I j=0;j<6;j++)ls[j].w=ws[j];
     std::unordered_map<U,I> rem64,remw;
     S pool5=0,pool7=0;
     for(U x=a.l;x<a.h;x++){
       const Adr& d=bank[x-l];if(d.len && d.fa[0]<=a.head)continue;
       c.phi++;c.P+=(d.len==0);I r=0;while(r<d.len && d.fa[r]<=width)++r;assert(r<=8);
       ++c.rank[r];c.R+=(r==0);if(!r && d.len)c.extra+=d.len;
       if(d.len && !r)++c.D1;
       if(i==1||i==2)c.coprime_phi+=std::gcd(x,U(n)*(n+1))==1;
       if(r>=6){
         U q=d.fa[5];++rem64[(x/64)*1000001+q];++remw[(x/a.w)*1000001+q];
       }
       static const S g5[]={15,0,0,0,-1,0,0,-20,-105};
       static const S g7[]={28,0,0,0,0,0,-1,0,0};
       pool5+=g5[r];pool7+=g7[r];
       for(I j=1;j<6;j++)ls[j].add(x,g5[r],g7[r]);
     }
     for(I j=1;j<6;j++){ls[j].flush();c.L5[j]=ls[j].l5;c.L7[j]=ls[j].l7;}
     c.L5[0]=pool5>0?(pool5+14)/15:0;c.L7[0]=pool7>0?(pool7+27)/28:0;
     for(I j=0;j<6;j++)assert(c.L5[j]<=c.R && c.L7[j]<=c.R);
     c.masked64=c.maskedW=c.phi-c.R;c.fib64=rem64.size();c.fibW=remw.size();
     for(auto v:rem64)c.masked64+=v.second/21;for(auto v:remw)c.maskedW+=v.second/21;
     assert(c.P==ref.count[i] && c.R==ref.rough[i] && c.D1==c.R-c.P && c.D1<=c.single);
   }
 }
};
int main(int ac,char**av){assert(ac==5);I lim=std::stoul(av[1]);Deep d;std::vector<bool> sieve(lim+1);
 for(I i=2;i<=lim;i++)if(!sieve[i]){d.ps.push_back(i);if(i<=lim/i)for(I k=i*i;k<=lim;k+=i)sieve[k]=true;}
 std::vector<Row> r(lim+1);std::ifstream ff(av[2],std::ios::binary);ff.read((char*)&r[2],sizeof(Row)*(lim-1));assert(ff);
 std::vector<uint16_t> H(lim+1);std::ifstream hf(av[3],std::ios::binary);hf.read((char*)H.data(),2*(lim+1));assert(hf);
 std::vector<I> ns;for(I n=2;n<=lim;n++)if(n<=16384 || (n&(n-1))==0 || n==100000 || n==lim)ns.push_back(n);
 std::vector<Counts> cc(12*ns.size());
 #pragma omp parallel for num_threads(3) schedule(dynamic,8)
 for(size_t k=0;k<ns.size();k++)d.calc(ns[k],r[ns[k]],H[ns[k]],cc.data()+12*k);
 std::ofstream of(av[4],std::ios::binary);of.write((char*)cc.data(),cc.size()*sizeof(Counts));assert(of);
}
