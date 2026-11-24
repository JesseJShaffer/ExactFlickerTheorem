#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
 if(argc!=2){cerr<<"input phase CSV expected";return 2;}
 ifstream f(argv[1]);string s;getline(f,s);
 cout<<"q,fraction_j,extra_upper_frozen_prime,family,E_mod420,ray_subphase,E_mod2940,targets,original_mean_eligible_pm25,mean_eligible_no_upper_extra_prime,mean_eligible_no_both_extra_prime,original_mean_hits_pm25,original_PA_PA_per_eligible_pct,corrected_upper_PA_PA_per_eligible_pct,corrected_bilateral_PA_PA_per_eligible_pct,mean_extra_prime_upper_obstructions,mean_extra_prime_lower_obstructions_after_upper\n";
 cout<<fixed<<setprecision(8);
 long long entries=0,checks=0;
 while(getline(f,s)){
  vector<string>x;stringstream ss(s);string a;while(getline(ss,a,','))x.push_back(a);
  int q=stoi(x[0]),j=stoi(x[1]);if(q!=7||(j!=1&&j!=3))continue;
  int ell=(j==1?13:11),E420=stoi(x[5]),phase=stoi(x[6]),res=stoi(x[8]),N=stoi(x[9]);
  double oldEligible=stod(x[22]), oldHits=stod(x[21]);
  int start=1000001+(res-1000001%2940+2940)%2940;
  long long n=0,base=0,up=0,both=0,lossup=0,losslower=0;
  for(int E=start;E<=10000000;E+=2940){
   int M=E/2,R=E%210;long long t=1LL*j*M;int lo=max(7,int((t-25LL*q+q-1)/q)),hi=min(M-1,int((t+25LL*q)/q));
   int p=lo+(1-lo%6+6)%6;
   for(;p<=hi;p+=6){
     bool ok=p%5 && (E-p)%5 && p%7 && (E-p)%7;
     if(!ok)continue;
     base++;
     if((E-p)%ell==0){lossup++;continue;}
     up++;
     if(p%ell==0){losslower++;continue;}
     both++;
   }
   n++;
  }
  if(n!=N || abs(double(base)/N-oldEligible)>1e-5){cerr<<"baseline mismatch "<<res<<","<<N<<","<<n<<" base="<<double(base)/N<<" ref="<<oldEligible<<"\n";return 4;}
  double h=oldHits*N;
  auto pct=[&](double y,double z){return z?100.*y/z:0.;};
  cout<<q<<','<<j<<','<<ell<<','<<x[3]<<','<<E420<<','<<phase<<','<<res<<','<<N<<','<<oldEligible<<','<<double(up)/N<<','<<double(both)/N<<','<<oldHits<<','<<pct(h,base)<<','<<pct(h,up)<<','<<pct(h,both)<<','<<double(lossup)/N<<','<<double(losslower)/N<<'\n';
  entries++;checks+=n;
 }
 cerr<<"verified phase entries "<<entries<<" total target-rows="<<checks<<"\n";
}
