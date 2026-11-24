#include <bits/stdc++.h>
using namespace std;
struct Agg{long long n=0,any25=0,any50=0,hit25=0,hit50=0,src25=0,src50=0,ad25=0,ad50=0,all25=0,all50=0;};
static Agg B[2][2][7][7];
int main(){
 string path="/mnt/data/5UP_Fraction_Proximity_5ths_7ths_2026-11-23/";
 vector<uint8_t> P(10000001,1);P[0]=P[1]=0;
 for(int p=2;1LL*p*p<=10000000;p++)if(P[p])for(int64_t x=1LL*p*p;x<=10000000;x+=p)P[x]=0;
 int R5[]={2,8,14,20,26},R7[]={2,8,14,20,26,32,38};
 long long rows=0;
 for(int E=1000002;E<=10000000;E+=2){int fam=(E%12==2)?0:(E%12==8)?1:-1;if(fam<0)continue;
  int M=E/2;
  for(int qi=0;qi<2;qi++){
   int q=qi?7:5,lane=E%(6*q),li=-1;
   for(int x=0;x<(qi?7:5);x++)if((qi?R7[x]:R5[x])==lane)li=x;
   if(li<0){cerr<<"bad lane";return 2;}
   for(int j=1;j<q;j++){
    Agg &a=B[qi][fam][li][j];a.n++;
    // Integer p in |q*p - j*M| <= 50*q, p >=7 and p<M, prime-compatible p%6=1.
    int lo=max(7,(j*M-50*q+q-1)/q),hi=min(M-1,(j*M+50*q)/q);
    int p=lo+(1-lo%6+6)%6;
    int hits25=0,hits50=0;
    for(;p<=hi;p+=6){
      int dd=abs(q*p-j*M);bool W25=dd<=25*q;
      bool goodMod=p%q!=0 && (E-p)%q!=0;
      bool pprime=P[p]; bool both=pprime&&P[E-p];
      a.all50++;a.ad50+=goodMod;a.src50+=pprime;a.hit50+=both;hits50+=both;
      if(W25){a.all25++;a.ad25+=goodMod;a.src25+=pprime;a.hit25+=both;hits25+=both;}
    }
    a.any25+=hits25>0;a.any50+=hits50>0;
   }
  }
  rows++;
 }
 ofstream o(path+"fraction_window25_50_exact_hit_masses.csv");
 o<<"q,modulus,family,E_residue,fraction,targets,mean_PA_PA_hits_within25,with_pair_within25_pct,mean_rail_positions_within25,mean_mod6q_admissible_positions_within25,mean_prime_sources_within25,PA_PA_per_prime_source_pct,PA_PA_per_mod6q_admissible_pct,mean_PA_PA_hits_within50,with_pair_within50_pct,mean_mod6q_admissible_positions_within50\n";
 o<<fixed<<setprecision(6);
 for(int qi=0;qi<2;qi++)for(int f=0;f<2;f++)for(int li=0;li<(qi?7:5);li++)for(int j=1;j<(qi?7:5);j++){
   int q=qi?7:5,lane=qi?R7[li]:R5[li];auto &a=B[qi][f][li][j];
   o<<q<<','<<6*q<<",E"<<(f?"08":"02")<<','<<lane<<','<<j<<'/'<<q<<','<<a.n<<','
    <<double(a.hit25)/a.n<<','<<100.0*a.any25/a.n<<','<<double(a.all25)/a.n<<','<<double(a.ad25)/a.n<<','<<double(a.src25)/a.n<<','
    <<100.0*a.hit25/a.src25<<','<<100.0*a.hit25/a.ad25<<','<<double(a.hit50)/a.n<<','<<100.0*a.any50/a.n<<','<<double(a.ad50)/a.n<<'\n';
 }
 cerr<<"FULL WINDOW AUDIT rows="<<rows<<"\n";
 if(rows!=1500000)return 4;
}
