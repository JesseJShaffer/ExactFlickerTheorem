#include <bits/stdc++.h>
#include <zlib.h>
using namespace std;
struct Stat {
 long long n=0,srank=0,sd=0,r1=0,near10=0,near25=0,near50=0,near100=0;
 vector<int> d;
 void add(int r,int nmr,int q){n++;srank+=r;sd+=nmr;r1+=r==1;near10+=nmr<=10*q;near25+=nmr<=25*q;near50+=nmr<=50*q;near100+=nmr<=100*q;d.push_back(nmr);}
 double pct(long long v)const{return 100.0*v/n;}
 double quantile(double f,int q){size_t i=(size_t)ceil(f*n)-1;nth_element(d.begin(),d.begin()+i,d.end());return double(d[i])/q;}
};
static Stat S[2][2][7][7];
static long long best_fraction[2][2][7][7]={};
static long long any_near25[2][2][7]={};
static inline vector<int> parse(const string& s, int& fam){
 vector<int> v;v.reserve(35);size_t beg=0;int col=0;fam=0;
 for(size_t i=0;i<=s.size();i++)if(i==s.size()||s[i]==','){
   if(col==2)fam=(i-beg==3 && s.substr(beg,3)=="E02")?0:1;
   else {int k=0;for(size_t j=beg;j<i;j++)if(s[j]>='0'&&s[j]<='9')k=k*10+(s[j]-'0');v.push_back(k);}
   col++;beg=i+1;
 }
 return v;
}
int main(){
 const string base="/mnt/data/5UP_Fraction_Proximity_5ths_7ths_2026-11-23/";
 ifstream a("/mnt/data/5UP_Mod30_PA_PA_Fifths_10M.csv");
 gzFile b=gzopen("/mnt/data/5UP_E02_E08_Mod42_Sevenths_2026-11-23/pa_pa_10M_mod42_sevenths_all_targets.csv.gz","rb");
 gzFile out=nullptr;
 if(!a||!b){cerr<<"open failed\n";return 2;}
 string la;vector<char> lb(8192);getline(a,la);gzgets(b,lb.data(),(int)lb.size());
 string header="E,M,family,E_mod30,E_mod42";
 for(int q:{5,7})for(int j=1;j<q;j++){
  header+=",q"+to_string(q)+"_j"+to_string(j)+"_p,q"+to_string(q)+"_j"+to_string(j)+"_rank,q"+to_string(q)+"_j"+to_string(j)+"_scaled_absdist";
 }
 header+=",best5_j_by_distance,best5_distance,best7_j_by_distance,best7_distance\n";
 
 vector<uint8_t> prime(10000001,1);prime[0]=prime[1]=0;
 for(int p=2;1LL*p*p<=10000000;p++)if(prime[p])for(int64_t m=1LL*p*p;m<=10000000;m+=p)prime[m]=0;
 long long rows=0,high=0;long long countE02=0,countE08=0;
 int residues5[]={2,8,14,20,26};int residues7[]={2,8,14,20,26,32,38};
 while(getline(a,la)){
   if(!gzgets(b,lb.data(),(int)lb.size())){cerr<<"short 7th file\n";return 3;}
   string strb(lb.data());if(!strb.empty()&&strb.back()=='\n')strb.pop_back();
   int fam5,fam7;auto aa=parse(la,fam5),bb=parse(strb,fam7);
   int E=aa[0],M=aa[1];
   if(E!=bb[0]||M!=bb[1]||fam5!=fam7||E%12!=(fam5?8:2)||E%30!=aa[2]||E%42!=bb[2]){cerr<<"source mismatch row "<<rows<<"\n";return 3;}
   int li5=-1,li7=-1;
   for(int i=0;i<5;i++)if(residues5[i]==E%30)li5=i;
   for(int i=0;i<7;i++)if(residues7[i]==E%42)li7=i;
   if(li5<0||li7<0){cerr<<"bad residue E="<<E<<"\n";return 4;}
   
   int best5_j=0,best7_j=0,best5_dn=INT_MAX,best7_dn=INT_MAX;
   for(int qidx=0;qidx<2;qidx++){
     int q=qidx?7:5, li=qidx?li7:li5;auto& x=qidx?bb:aa;
     for(int j=1;j<q;j++){
      // Omit the family token from numeric parser. Original p column=10+4*(j-1), numeric index=9+4*(j-1).
      int off=9+4*(j-1),p=x[off],rank=x[off+1],radius=x[off+2],dn=x[off+3];
      if(!(p>=3 && p<M && rank>=1 && radius==M-p && dn==abs(q*p-j*M) && prime[p] && prime[E-p])){
        cerr<<"invalid PA/PA or delta E="<<E<<" q="<<q<<" j="<<j<<" p="<<p<<"\n";return 5;
      }
      if(E>1000000){S[qidx][fam5][li][j].add(rank,dn,q);}
      
      if(q==5 && (dn<best5_dn||(dn==best5_dn&&j<best5_j))){best5_dn=dn;best5_j=j;}
      if(q==7 && (dn<best7_dn||(dn==best7_dn&&j<best7_j))){best7_dn=dn;best7_j=j;}
     }
   }
   
   
   if(E>1000000){
     best_fraction[0][fam5][li5][best5_j]++;
     best_fraction[1][fam5][li7][best7_j]++;
     any_near25[0][fam5][li5]+=(best5_dn<=125);
     any_near25[1][fam5][li7]+=(best7_dn<=175);
   }
   rows++;high+=E>1000000;countE02+=fam5==0;countE08+=fam5==1;
   if(rows%500000==0)cerr<<"completed rows="<<rows<<"\n";
 }
 if(gzgets(b,lb.data(),(int)lb.size())){cerr<<"extra seventh rows\n";return 6;}
 gzclose(b);a.close();
 cerr<<"rows="<<rows<<" >1m="<<high<<" E02="<<countE02<<" E08="<<countE08<<"\n";
 if(rows!=1666665||high!=1500000)return 8;
 ofstream f(base+"fraction_proximity_by_lane_1M_to_10M.csv");
 f<<"q,modulus,family,E_residue,fraction,targets,mean_prime_trials,first_prime_candidate_success_pct,median_distance,p90_distance,mean_distance,within_10_pct,within_25_pct,within_50_pct,within_100_pct\n";
 ofstream g(base+"preferred_fractions_by_lane_1M_to_10M.csv");
 g<<"q,modulus,family,E_residue,targets,min_mean_trial_fraction,min_mean_trial,nearest_median_fraction,nearest_median_distance,best_within25_fraction,best_within25_pct\n";
 f<<fixed<<setprecision(5);g<<fixed<<setprecision(5);
 for(int qi=0;qi<2;qi++)for(int fam=0;fam<2;fam++)for(int li=0;li<(qi?7:5);li++){
  int q=qi?7:5,lane=qi?residues7[li]:residues5[li];
  int bestR=1,bestD=1,bestN=1;double lowrank=1e10,lowmed=1e10,high25=-1;
  for(int j=1;j<q;j++){
    Stat &x=S[qi][fam][li][j];if(x.n==0){cerr<<"empty group";return 7;}
    double median=x.quantile(.5,q),p90=x.quantile(.9,q);
    double meanrank=double(x.srank)/x.n,near25=x.pct(x.near25);
    if(meanrank<lowrank){bestR=j;lowrank=meanrank;}
    if(median<lowmed){bestD=j;lowmed=median;}
    if(near25>high25){bestN=j;high25=near25;}
    f<<q<<','<<6*q<<",E"<<(fam?"08":"02")<<','<<lane<<','<<j<<'/'<<q<<','<<x.n<<','
      <<meanrank<<','<<x.pct(x.r1)<<','<<median<<','<<p90<<','<<double(x.sd)/(q*x.n)<<','
      <<x.pct(x.near10)<<','<<near25<<','<<x.pct(x.near50)<<','<<x.pct(x.near100)<<'\n';
  }
  g<<q<<','<<6*q<<",E"<<(fam?"08":"02")<<','<<lane<<','<<S[qi][fam][li][1].n<<','<<bestR<<'/'<<q<<','<<lowrank<<','<<bestD<<'/'<<q<<','<<lowmed<<','<<bestN<<'/'<<q<<','<<high25<<'\n';
 }
 ofstream h(base+"per_target_closest_fraction_frequency_by_lane.csv");
 h<<"q,modulus,family,E_residue,targets,nearest_any_fraction_within25_pct,fraction,closest_fraction_count,closest_fraction_pct\n";
 h<<fixed<<setprecision(4);
 for(int qi=0;qi<2;qi++)for(int fam=0;fam<2;fam++)for(int li=0;li<(qi?7:5);li++){
  int q=qi?7:5,lane=qi?residues7[li]:residues5[li];
  long long n=0;for(int j=1;j<q;j++)n+=best_fraction[qi][fam][li][j];
  for(int j=1;j<q;j++)h<<q<<','<<6*q<<",E"<<(fam?"08":"02")<<','<<lane<<','<<n<<','
    <<100.0*any_near25[qi][fam][li]/n<<','<<j<<'/'<<q<<','<<best_fraction[qi][fam][li][j]<<','<<100.0*best_fraction[qi][fam][li][j]/n<<'\n';
 }
 cerr<<"DONE summaries\n";
}
