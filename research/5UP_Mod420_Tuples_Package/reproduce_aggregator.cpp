#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#include <zlib.h>
using namespace std;
struct Obs { int E=0,M=0,p=0,r=0,off=0; };
struct S {
 vector<int> distances, ranks;
 int64_t sumDist=0,sumRanks=0;
 int minD=INT32_MAX,maxD=-1,minRank=INT32_MAX,maxRank=-1,minE=INT32_MAX,maxE=0;
 Obs mn,mx;
 void add(int E,int M,int p,int rank,int off) {
  int v=abs(off);distances.push_back(v);ranks.push_back(rank);sumDist+=v;sumRanks+=rank;
  if(v<minD||(v==minD&&E<mn.E)){minD=v;mn={E,M,p,rank,off};}
  if(v>maxD||(v==maxD&&E<mx.E)){maxD=v;mx={E,M,p,rank,off};}
  minRank=min(minRank,rank);maxRank=max(maxRank,rank);minE=min(minE,E);maxE=max(maxE,E);
 }
 double med(vector<int>& v) {sort(v.begin(),v.end());int n=(int)v.size();return n%2 ? v[n/2] : (v[n/2-1]+v[n/2])/2.;}
};
struct M { int idx=0,q=0,j=0,fam=0,lane=0; S s; };
S Stats[2][420][8][8];
void process(const char *fn,int q,bool compressed) {
 ifstream in;gzFile z=nullptr;
 if(compressed){ z=gzopen(fn,"rb"); if(!z)throw runtime_error("cannot open compressed source"); }
 else {in.open(fn);if(!in)throw runtime_error("cannot open source");}
 string line; char buf[2048];int64_t n=0;
 auto take=[&]()->bool {if(compressed){if(!gzgets(z,buf,sizeof(buf)))return false;line=buf;return true;}return (bool)getline(in,line);};
 take(); // skip header
 while(take()){
  const char* starts[48];int nf=1;starts[0]=line.c_str();
  for(const char*c=line.c_str();*c;c++)if(*c==','&&nf<48)starts[nf++]=c+1;
  int E=atoi(starts[0]), midpoint=atoi(starts[1]);
  if(E!=2*midpoint||!(E%12==2||E%12==8))throw runtime_error("bad target");
  int lane=E%420;int fam=E%12==2?0:1;
  for(int j=1;j<q;j++){
    int ix=10+4*(j-1);int p=atoi(starts[ix]);int rank=atoi(starts[ix+1]);int claimed=atoi(starts[ix+3]);int off=q*p-j*midpoint;
    if(abs(off)!=claimed||p<3||p>=midpoint||p%2!=1||rank<1){cerr<<"BAD q="<<q<<" j="<<j<<" E="<<E<<" off="<<off<<" claimed="<<claimed<<" p="<<p<<"\n";throw runtime_error("bad recorded first hit");}
    for(int scope=0;scope<(E>1'000'000?2:1);scope++)Stats[scope][lane][q][j].add(E,midpoint,p,rank,off);
  }
  n++;
 }
 if(compressed)gzclose(z);
 if(n!=1666665)throw runtime_error("wrong source rows: "+to_string(n));
 cerr<<"Input "<<q<<"ths verified source rows "<<n<<"\n";
}
string fmt(double x,int dp=3) {ostringstream o;o<<fixed<<setprecision(dp)<<x;return o.str();}
string tuple(S& s,int q) {double md=s.med(s.distances);return "("+fmt((double)s.minD/q)+", "+fmt((double)s.maxD/q)+", "+fmt((double)s.sumDist/s.distances.size()/q)+", "+fmt(md/q)+")";}
int main(){
 const string dest="/mnt/data/5UP_Mod420_PA_PA_FirstHit_Tuples_2026-11-23/";
 process("/mnt/data/5UP_Mod30_PA_PA_Fifths_10M.csv",5,false);
 process("/mnt/data/5UP_E02_E08_Mod42_Sevenths_2026-11-23/pa_pa_10M_mod42_sevenths_all_targets.csv.gz",7,true);
 ofstream f(dest+"mod420_fractional_firsthit_min_max_mean_median.csv");
 f<<"range,family,E_mod420,denominator_q,numerator_j,fraction_of_M,N_targets,distance_min,distance_max,distance_mean,distance_median,rank_min,rank_max,rank_mean,rank_median,max_witness_E,max_witness_M,max_witness_lower_prime,max_witness_upper_prime,max_witness_radius,max_witness_signed_qp_minus_jM,min_witness_E,min_witness_lower_prime,min_witness_upper_prime,min_witness_signed_qp_minus_jM,first_E,last_E\n";
 ofstream w(dest+"mod420_side_by_side_70_lane_tuples.csv");
 w<<"range,family,E_mod420,N_targets";
 for(int q:{5,7})for(int j=1;j<q;j++)w<<",q"<<q<<"_j"<<j<<"_min_max_mean_median,q"<<q<<"_j"<<j<<"_max_witness_E";
 w<<"\n";
 for(int scope=1;scope>=0;scope--){
  const char* scopeName=scope?"1M_to_10M":"14_to_10M";
  for(int fam=0;fam<2;fam++){
   for(int lane=(fam==0?2:8);lane<420;lane+=12){
    int N=Stats[scope][lane][5][1].distances.size();
    if(!N)throw runtime_error("empty lane");
    w<<scopeName<<",E0"<<(fam?8:2)<<','<<lane<<','<<N;
    for(int q:{5,7})for(int j=1;j<q;j++){
     S &s=Stats[scope][lane][q][j];
     if((int)s.distances.size()!=N)throw runtime_error("missing q/j data");
     double md=s.med(s.distances),mr=s.med(s.ranks);
     f<<scopeName<<",E0"<<(fam?8:2)<<','<<lane<<','<<q<<','<<j<<",\""<<j<<'/'<<q<<"\","<<N<<','
      <<fmt((double)s.minD/q,6)<<','<<fmt((double)s.maxD/q,6)<<','<<fmt((double)s.sumDist/N/q,6)<<','<<fmt(md/q,6)<<','
      <<s.minRank<<','<<s.maxRank<<','<<fmt((double)s.sumRanks/N,6)<<','<<fmt(mr,3)<<','
      <<s.mx.E<<','<<s.mx.M<<','<<s.mx.p<<','<<(s.mx.E-s.mx.p)<<','<<(s.mx.M-s.mx.p)<<','<<s.mx.off<<','
      <<s.mn.E<<','<<s.mn.p<<','<<(s.mn.E-s.mn.p)<<','<<s.mn.off<<','<<s.minE<<','<<s.maxE<<'\n';
     w<<",\"("<<fmt((double)s.minD/q)<<", "<<fmt((double)s.maxD/q)<<", "<<fmt((double)s.sumDist/N/q)<<", "<<fmt(md/q)<<")\","<<s.mx.E;
    }
    w<<'\n';
   }
  }
 }
 f.close();w.close();cerr<<"Wrote full and compact CSVs\n";
 return 0;
}
