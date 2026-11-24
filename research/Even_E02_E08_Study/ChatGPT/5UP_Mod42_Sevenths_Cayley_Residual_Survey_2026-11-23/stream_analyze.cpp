#include <bits/stdc++.h>
using namespace std;
struct Stat {
 long long n=0, sum[8]={}; // 0 midpoint, 1 extremis, 2..7 seventh j=1..6
 long long faster[6]={}, same[6]={}, within5[8]={};
 long long absDeltaSum[6]={}, minLatticeSum[6]={}, extraSum[6]={};
 long long p3Ext=0, p7Ext=0;
 void add(const long long* f){
   long long E=f[0],M=f[1], exP=f[8];
   n++;sum[0]+=f[7];sum[1]+=f[9];if(f[7]<=5)within5[0]++;if(f[9]<=5)within5[1]++;
   p3Ext+=exP==3;p7Ext+=exP==7;
   for(int j=1;j<=6;j++){
     int off=10+4*(j-1);long long pp=f[off],rank=f[off+1];
     sum[j+1]+=rank;within5[j+1]+=rank<=5;faster[j-1]+=rank<f[9];same[j-1]+=pp==exP;
     long long d=llabs(7*pp-j*M);absDeltaSum[j-1]+=d;
     // For large E, the j-th interior landmark is well inside the full physical domain.
     long long best=LLONG_MAX,tar=j*M;
     for(int a=1;a<42;a+=6){ // 1,7,13,19,25,31,37; omit p divisible by7
       if(a%7==0||(E-a)%7==0)continue;
       long long z=(tar-7LL*a), den=294;
       long long k=z/den;if(z<0&&z%den)k--;
       for(long long t=k;t<=k+1;t++){
        long long x=a+42*t;
        if(x>=7&&x<M)best=min(best,llabs(7*x-tar));
       }
     }
     if(best==LLONG_MAX||best>d){cerr<<"Invalid min lattice for E="<<E<<" j="<<j<<" best="<<best<<" d="<<d<<"\n";exit(5);}
     minLatticeSum[j-1]+=best; extraSum[j-1]+=d-best;
     if(pp>=7&&((7*pp-j*M-(7-j*M))%42!=0 || pp%6!=1)){
       cerr<<"Residue counterexample "<<E<<" p="<<pp<<" j="<<j<<"\n"; exit(6);
     }
   }
 }
};
int main(int argc,char**argv){
 if(argc!=2)return 2;string dir=argv[1];
 Stat fam[2][7],pool[7],cross[2][5][7],total;
 long long count=0,inRange=0;string line;
 getline(cin,line); // header
 while(getline(cin,line)){
   long long f[34];int ix=0;const char* s=line.c_str(); const char* z=s;
   while(*z&&ix<34){if(*z==','){f[ix++]=atoll(s);s=z+1;}z++;}
   if(ix==33)f[ix++]=atoll(s);if(ix!=34){cerr<<"bad fields:"<<ix<<"\n";return 3;}
   int E=f[0],M=f[1],e42=f[3],e30=f[4];int ff=(E%12==2?0:E%12==8?1:-1);
   if(ff<0||M*2!=E||E%42!=e42||E%30!=e30){cerr<<"bad row"<<E<<"\n";return 4;}
   count++;if(E<=1000000)continue;inRange++;
   int c=(e42-2)/6, c5=(e30-2)/6;
   if(c<0||c>=7||c5<0||c5>=5){cerr<<"bad lane"<<E<<"\n";return 4;}
   fam[ff][c].add(f);pool[c].add(f);cross[ff][c5][c].add(f);total.add(f);
 }
 ofstream a(dir+"/fourteen_family_mod42_summary.csv");a<<"family,E_mod42,E_mod84,M_mod42,E_mod7,targets,mean_mid,mean_ext,ext_first5_pct,best_mean_origin";
 for(int j=1;j<=6;j++)a<<",mean_s"<<j<<",s"<<j<<"_beats_ext_pct,s"<<j<<"_same_hit_ext_pct,s"<<j<<"_first5_pct,s"<<j<<"_mean_abs_delta,s"<<j<<"_min_lattice_delta,s"<<j<<"_excess_delta"; a<<"\n";
 auto bestOrigin=[](const Stat &s){int b=0;for(int i=1;i<8;i++)if(s.sum[i]<s.sum[b])b=i;return b==0?string("midpoint"):b==1?string("extremis"):string("s")+to_string(b-1);};
 for(int ff=0;ff<2;ff++)for(int c=0;c<7;c++){
   const Stat &s=fam[ff][c];int e42=2+6*c,e84=e42;
   if(e84%12!=(ff==0?2:8))e84+=42;
   int M42=e84/2; a<<(ff==0?"E02":"E08")<<','<<e42<<','<<e84<<','<<M42<<','<<(e42%7)<<','<<s.n;
   a<<fixed<<setprecision(5)<<','<<double(s.sum[0])/s.n<<','<<double(s.sum[1])/s.n<<','<<100.0*s.within5[1]/s.n<<','<<bestOrigin(s);
   for(int j=0;j<6;j++)a<<','<<double(s.sum[j+2])/s.n<<','<<100.0*s.faster[j]/s.n<<','<<100.0*s.same[j]/s.n<<','<<100.0*s.within5[j+2]/s.n<<','<<double(s.absDeltaSum[j])/s.n<<','<<double(s.minLatticeSum[j])/s.n<<','<<double(s.extraSum[j])/s.n;
   a<<'\n';
 }
 ofstream b(dir+"/seven_pooled_mod42_summary.csv");b<<"E_mod42,E_mod7,targets,mean_mid,mean_ext,ext_first5_pct,best_mean_origin";for(int j=1;j<=6;j++)b<<",mean_s"<<j<<",s"<<j<<"_beats_ext_pct";b<<"\n";
 for(int c=0;c<7;c++){
  const Stat&s=pool[c];int e42=2+6*c;b<<e42<<','<<e42%7<<','<<s.n<<fixed<<setprecision(5)<<','<<double(s.sum[0])/s.n<<','<<double(s.sum[1])/s.n<<','<<100.0*s.within5[1]/s.n<<','<<bestOrigin(s);
  for(int j=0;j<6;j++)b<<','<<double(s.sum[j+2])/s.n<<','<<100.0*s.faster[j]/s.n;b<<'\n';
 }
 ofstream cc(dir+"/mod30_x_mod42_control_summary.csv");cc<<"family,E_mod30,E_mod42,E_mod7,targets,mean_ext,mean_s1,mean_s6,ext_first5_pct"<<'\n';
 for(int ff=0;ff<2;ff++)for(int c5=0;c5<5;c5++)for(int c=0;c<7;c++){
  const Stat&s=cross[ff][c5][c];cc<<(ff==0?"E02":"E08")<<','<<(2+6*c5)<<','<<(2+6*c)<<','<<((2+6*c)%7)<<','<<s.n<<fixed<<setprecision(5)<<','<<double(s.sum[1])/s.n<<','<<double(s.sum[2])/s.n<<','<<double(s.sum[7])/s.n<<','<<100.0*s.within5[1]/s.n<<'\n';
 }
 ofstream ph(dir+"/mod42_mod84_residual_phase_map.csv");ph<<"family,E_mod42,E_mod84,M_mod42,E_mod7,coalescence_7,allowed_p_residues_mod42,allowed_count,p3_guaranteed_blocked_by7,p7_guaranteed_blocked_by7";
 for(int j=1;j<=6;j++)ph<<",s"<<j<<"_delta_mod42";ph<<"\n";
 for(int ff=0;ff<2;ff++)for(int c=0;c<7;c++){
  int e42=2+6*c,e84=e42;if(e84%12!=(ff==0?2:8))e84+=42;int M42=e84/2;
  vector<int> allow;for(int a=1;a<42;a+=6)if(a%7!=0&&(e84-a)%7!=0)allow.push_back(a);
  ph<<(ff==0?"E02":"E08")<<','<<e42<<','<<e84<<','<<M42<<','<<(e42%7)<<','<<(e42%7==0)<<','<<'"';for(size_t k=0;k<allow.size();k++)ph<<(k?";":"")<<allow[k];ph<<'"'<<','<<allow.size()<<','<<(e42%7==3)<<','<<(e42%7==0);
  for(int j=1;j<=6;j++)ph<<','<<((7-j*M42)%42+42)%42;ph<<'\n';
 }
 cerr<<"Validated rows="<<count<<" highrange="<<inRange<<" all stats sum="<<total.n<<"\n";
 cout<<"E_mod42|E_mod7|n|mid|ext|s1|s2|s3|s4|s5|s6|best\n";
 for(int c=0;c<7;c++){
  auto&s=pool[c];cout<<(2+6*c)<<'|'<<(2+6*c)%7<<'|'<<s.n<<fixed<<setprecision(3)<<'|'<<double(s.sum[0])/s.n<<'|'<<double(s.sum[1])/s.n;
  for(int j=1;j<=6;j++)cout<<'|'<<double(s.sum[j+1])/s.n;cout<<'|'<<bestOrigin(s)<<'\n';
 }
 cout<<"Overall same hit extremis: "; for(int j=0;j<6;j++)cout<<"s"<<j+1<<"="<<setprecision(3)<<100.0*total.same[j]/total.n<<"% ";cout<<'\n';
}
