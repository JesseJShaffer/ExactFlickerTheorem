#include <bits/stdc++.h>
using namespace std;
struct A {
 long long n=0, rankSum[6]={},rank1[6]={},rank5[6]={},rank10[6]={},tiedBest[6]={},fracBetterExt[4]={},fracTieExt[4]={},fracWorseExt[4]={},exBeatsMid=0,midBeatsExt=0,tieMidExt=0;
 double radiusMeanSum[6]={};
 void add(int E,int M,const int p[6],const int ranks[6]){
  n++;int best=*min_element(ranks,ranks+6);
  for(int k=0;k<6;k++){rankSum[k]+=ranks[k];rank1[k]+=(ranks[k]==1);rank5[k]+=(ranks[k]<=5);rank10[k]+=(ranks[k]<=10);tiedBest[k]+=(ranks[k]==best);radiusMeanSum[k]+=(double)(M-p[k])/M;}
  for(int k=0;k<4;k++){int v=ranks[1+k]-ranks[5];fracBetterExt[k]+=v<0;fracTieExt[k]+=v==0;fracWorseExt[k]+=v>0;}
  exBeatsMid+=ranks[5]<ranks[0];midBeatsExt+=ranks[0]<ranks[5];tieMidExt+=ranks[0]==ranks[5];
 }
};
vector<string> split(const string&s){vector<string>a;size_t old=0;while(true){auto p=s.find(',',old);if(p==string::npos){a.push_back(s.substr(old));break;}a.push_back(s.substr(old,p-old));old=p+1;}return a;}
int main(int argc,char**argv){if(argc!=3)return 2;ifstream f(argv[1]);if(!f)return 2;ofstream o(argv[2]);if(!o)return 2;
 A group[10],family[2],bandGroup[4][10],bandFamily[4][2];long long rows=0;string s;getline(f,s);
 const int rem[5]={2,8,14,20,26};
 while(getline(f,s)){
  auto a=split(s);if(a.size()!=26){cerr<<"bad columns "<<a.size()<<" row "<<rows<<"\n";return 2;}
  int E=stoi(a[0]),M=stoi(a[1]),ff=a[2]=="E02"?0:1,r=stoi(a[3]);int rr=-1;for(int k=0;k<5;k++)if(r==rem[k])rr=k;if(rr<0)return 3;
  int bi= E<=10000?0:E<=100000?1:E<=1000000?2:3;
  int p[6]={stoi(a[6]),stoi(a[10]),stoi(a[14]),stoi(a[18]),stoi(a[22]),stoi(a[8])};
  int rank[6]={stoi(a[7]),stoi(a[11]),stoi(a[15]),stoi(a[19]),stoi(a[23]),stoi(a[9])};
  group[ff*5+rr].add(E,M,p,rank);family[ff].add(E,M,p,rank);
  bandGroup[bi][ff*5+rr].add(E,M,p,rank);bandFamily[bi][ff].add(E,M,p,rank);
  rows++;
 }
 cerr<<"Aggregated "<<rows<<" verified prime-bitmap search records\n";
 o<<"family,mod30,size_band,targets,5_divides_E";
 const char* names[]={"mid","f1","f2","f3","f4","ext"};
 for(int j=0;j<6;j++)o<<','<<names[j]<<"_mean_prime_trials,"<<names[j]<<"_first_source_pct,"<<names[j]<<"_within5_pct,"<<names[j]<<"_within10_pct,"<<names[j]<<"_tied_fastest_pct,"<<names[j]<<"_mean_r_over_M";
 for(int j=1;j<=4;j++)o<<",f"<<j<<"_faster_than_ext_pct,f"<<j<<"_tie_ext_pct,f"<<j<<"_slower_than_ext_pct";
 o<<",ext_beats_mid_pct,mid_beats_ext_pct,tie_mid_ext_pct\n";
 auto emit=[&](int fam,int md,int band,const A &a){if(!a.n)return;
  o<<"E0"<<(fam==0?"2":"8")<<','<<(md==-1?"ALL":to_string(md))<<','<<(band==-1?"ALL":to_string(band))<<','<<a.n<<','<<(md==20?"1":md==-1?"NA":"0");
  o<<fixed<<setprecision(6);
  for(int j=0;j<6;j++)o<<','<<double(a.rankSum[j])/a.n<<','<<100.*a.rank1[j]/a.n<<','<<100.*a.rank5[j]/a.n<<','<<100.*a.rank10[j]/a.n<<','<<100.*a.tiedBest[j]/a.n<<','<<a.radiusMeanSum[j]/a.n;
  for(int j=0;j<4;j++)o<<','<<100.*a.fracBetterExt[j]/a.n<<','<<100.*a.fracTieExt[j]/a.n<<','<<100.*a.fracWorseExt[j]/a.n;
  o<<','<<100.*a.exBeatsMid/a.n<<','<<100.*a.midBeatsExt/a.n<<','<<100.*a.tieMidExt/a.n<<'\n';
 };
 for(int ff=0;ff<2;ff++){emit(ff,-1,-1,family[ff]);for(int k=0;k<5;k++)emit(ff,rem[k],-1,group[ff*5+k]);}
 for(int b=0;b<4;b++)for(int ff=0;ff<2;ff++){emit(ff,-1,b,bandFamily[b][ff]);for(int k=0;k<5;k++)emit(ff,rem[k],b,bandGroup[b][ff*5+k]);}
 return 0;
}
