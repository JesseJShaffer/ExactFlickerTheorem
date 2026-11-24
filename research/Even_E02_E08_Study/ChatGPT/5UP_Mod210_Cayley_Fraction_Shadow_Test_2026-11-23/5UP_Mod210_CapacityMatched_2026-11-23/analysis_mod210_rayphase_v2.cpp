#include <bits/stdc++.h>
#include <zlib.h>
using namespace std;
// Matched full E02/E08 5ths and 7ths: exact PA-PA prime bitmap, full mod210/420 phase,
// physical windows and 8/16 equal-capacity CRT-admissible slots around each jM/q.
static constexpr int MAXE=10000000, MIN_E_EXCL=1000000;
static constexpr int QS[]={5,7};
struct Acc {
 uint64_t n=0, sumSrank=0, sumArank=0, sumDscaled=0;
 uint64_t win8=0,win16=0,srcwin8=0,srcwin16=0;
 uint64_t hitK8=0,hitK16=0,sourceK8=0,sourceK16=0;
 uint64_t hit25=0,hit50=0,eligible25=0,eligible50=0,source25=0,source50=0;
 uint64_t any25=0,any50=0;
 uint64_t e25pos=0,e25neg=0,e25zero=0,h25pos=0,h25neg=0,h25zero=0;
 uint64_t bestDpos=0,bestDneg=0,bestDzero=0;
};
static Acc A[2][35][2][7][7];
static bool AD[210][210]; static int prefix[210][211], periodCt[210];
int parseNumbers(const char *line, long long *a) {
 int n=0; const char *p=line;
 while(*p && *p!='\n'){
  if (*p=='E' && p[1]=='0') {a[n++]=(p[2]-'0');p+=3;}
  else {char *e=nullptr; a[n++]=strtoll(p,&e,10); if(e==p){cerr<<"PARSE ERR: "<<p<<"\n";exit(3);} p=e;}
  if(*p==',')p++; else if(*p!='\n' && *p!='\0'){cerr<<"BAD sep: "<<*p<<"\n";exit(3);}
 }
 return n;
}
int cntPref(int R,int64_t n){if(n<=0)return 0;return int(n/210*periodCt[R]+prefix[R][n%210]);}
int cntRange(int R,int64_t lo,int64_t hi){if(lo>hi)return 0;return cntPref(R,hi+1)-cntPref(R,lo);}
int admissibleRank(int R,int M,int q,int j,int p) {
 int64_t t=1LL*j*M;int64_t D=llabs(1LL*q*p-t);
 int64_t l=(t-D)/q+1, h=(t+D-1)/q;
 l=max<int64_t>(l,7); h=min<int64_t>(h,M-1);
 int rank=1+cntRange(R,l,h);
 if(2*t%q==0){int64_t twin=2*t/q-p;if(twin<p && twin>=7 && twin<M && AD[R][twin%210])rank++;}
 return rank;
}
int main(int argc,char**argv){
 if(argc!=3){cerr<<"Usage: PROGRAM input_5ths_csv input_7ths_gzip [output via stdout]\n";return 2;}
 vector<uint8_t> P(MAXE+1,1); P[0]=P[1]=0;
 for(int i=2;1LL*i*i<=MAXE;i++)if(P[i])for(int64_t v=1LL*i*i;v<=MAXE;v+=i)P[v]=0;
 for(int R=0;R<210;R++)for(int p=0;p<210;p++){
  bool ok=p%6==1 && p%5 && (R-p+210)%5 && p%7 && (R-p+210)%7;
  AD[R][p]=ok;prefix[R][p+1]=prefix[R][p]+ok;
 }
 for(int R=0;R<210;R++)periodCt[R]=prefix[R][210];
 ifstream f5(argv[1]);gzFile f7=gzopen(argv[2],"rb");
 if(!f5 || !f7){cerr<<"cannot open sources\n";return 2;}
 string l5; vector<char> line7(8192);
 if(!getline(f5,l5) || !gzgets(f7,line7.data(),line7.size()))return 2;
 long long total=0, filtered=0,verified=0;
 long long a5[40],a7[40];
 while(getline(f5,l5)){
  if(!gzgets(f7,line7.data(),line7.size())){cerr<<"q7 early end\n";return 4;}
  int n5=parseNumbers(l5.c_str(),a5),n7=parseNumbers(line7.data(),a7);
  if(n5!=26 || n7!=34){cerr<<"bad fields "<<n5<<","<<n7<<"\n";return 4;}
  if(a5[0]!=a7[0]||a5[1]!=a7[1]||a5[2]!=a7[2]){cerr<<"join misalign E="<<a5[0]<<"\n";return 4;}
  total++;
  int E=a5[0];if(E<=MIN_E_EXCL)continue;
  filtered++;
  int M=E/2, F=(E%12==2)?0:1;
  if((F==0 && E%12!=2) || (F==1 && E%12!=8) || E%6!=2){cerr<<"bad family\n";return 4;}
  int R=E%210, lane=R/6; if(R%6!=2||lane<0||lane>=35){cerr<<"bad lane E="<<E<<"\n";return 4;}
  for(int qi=0;qi<2;qi++){
   int q=QS[qi];long long *a=qi?a7:a5;
   for(int j=1;j<q;j++){
    int col=10+4*(j-1), p=a[col],sr=a[col+1],radius=a[col+2];
    int64_t t=1LL*j*M, dd=llabs(1LL*q*p-t);
    if (p<7||p>=M||radius!=M-p||a[col+3]!=dd||!P[p]||!P[E-p]||!AD[R][p%210]){
      cerr<<"bad source q="<<q<<" j="<<j<<" E="<<E<<" p="<<p<<"\n";return 4;
    }
    int er420=(R%12==(F?8:2))?R:R+210;
    int rayphase=((E-er420)/420)%q;
    Acc &z=A[F][lane][qi][j][rayphase];z.n++;z.sumSrank+=sr;z.sumDscaled+=dd;
    int ar=admissibleRank(R,M,q,j,p);z.sumArank+=ar;
    z.win8+=ar<=8;z.win16+=ar<=16;
    z.srcwin8+=sr<=8;z.srcwin16+=sr<=16;
    int64_t delta=1LL*q*p-t;
    z.bestDpos+=delta>0;z.bestDneg+=delta<0;z.bestDzero+=delta==0;
    // Fixed-radius windows, direct exact prime pair enumeration, not first-hit proxies.
    int lo=max(7,int((t-50LL*q+q-1)/q)),hi=min(M-1,int((t+50LL*q)/q));
    int pp=lo+(1-lo%6+6)%6;int hit25=0,hit50=0;
    for(;pp<=hi;pp+=6){
       if(!AD[R][pp%210])continue;
       bool src=P[pp],hit=src&&P[E-pp];int64_t d=llabs(1LL*q*pp-t);
       z.eligible50++;z.source50+=src;z.hit50+=hit;hit50+=hit;
       if(d<=25LL*q){
          z.eligible25++;z.source25+=src;z.hit25+=hit;hit25+=hit;
          z.e25pos+=1LL*q*pp>t;z.e25neg+=1LL*q*pp<t;z.e25zero+=1LL*q*pp==t;
          if(hit){z.h25pos+=1LL*q*pp>t;z.h25neg+=1LL*q*pp<t;z.h25zero+=1LL*q*pp==t;}
       }
    }
    z.any25+=hit25>0;z.any50+=hit50>0;
    if((hit25>0)!=(dd<=25LL*q) || (hit50>0)!=(dd<=50LL*q)){
       cerr<<"disagree hit proximity vs source E="<<E<<" q="<<q<<" j="<<j<<"\n";return 4;
    }
    // Exactly K=8 and K=16 mod-210-admissible slot controls.
    // Take slots by exact distance |q*p-j*M|; equal-distance tie favors lower p.
    int64_t kl=(t-q)/(6LL*q);int L=int(6*kl+1),U=L+6;
    int slots=0,h8=0,h16=0,s8=0,s16=0;
    while(slots<16){
      bool left=L>=7 && (U>=M || llabs(1LL*q*L-t)<=llabs(1LL*q*U-t));
      int u=left?L:U; if(left)L-=6;else U+=6;
      if(u<7||u>=M){cerr<<"clip impossible E="<<E<<"\n";return 4;}
      if(!AD[R][u%210])continue;
      slots++;
      bool src=P[u],hit=src&&P[E-u];
      if(slots<=8){h8+=hit;s8+=src;}
      h16+=hit;s16+=src;
    }
    z.hitK8+=h8;z.hitK16+=h16;z.sourceK8+=s8;z.sourceK16+=s16;
    if ((h8>0)!=(ar<=8) ||(h16>0)!=(ar<=16)){
       cerr<<"ERROR rank/cap mismatch E="<<E<<" q="<<q<<" j="<<j<<" ar="<<ar<<" h8="<<h8<<" h16="<<h16<<"\n";return 4;
    }
    verified++;
   }
  }
 }
 if(gzgets(f7,line7.data(),line7.size())){cerr<<"q7 has extra rows\n";return 4;}
 gzclose(f7);
 if(filtered!=1500000 || total!=1666665){cerr<<"unexpected totals: "<<total<<","<<filtered<<"\n";return 4;}
 cout<<"q,fraction_j,source_modulus,E_family,E_mod210,E_mod420,ray_subphase,ray_modulus,E_ray_residue,targets,mean_min_dist,mean_prime_source_rank,mean_eligible_slot_rank,first8_eligible_success_pct,first16_eligible_success_pct,first8_source_success_pct,first16_source_success_pct,mean_pairs_first8_slots,mean_pairs_first16_slots,mean_prime_sources_first8_slots,mean_prime_sources_first16_slots,mean_hits_pm25,mean_mod210_eligible_pm25,mean_prime_sources_pm25,success_pm25_pct,PA_PA_per_eligible_pm25_pct,PA_PA_per_prime_source_pm25_pct,mean_hits_pm50,mean_mod210_eligible_pm50,mean_prime_sources_pm50,success_pm50_pct,eligible_positive_pm25,eligible_negative_pm25,pairs_positive_pm25,pairs_negative_pm25,closest_residual_positive_pct,closest_residual_negative_pct\n";
 cout<<fixed<<setprecision(8);
 for(int F=0;F<2;F++)for(int lane=0;lane<35;lane++)for(int qi=0;qi<2;qi++)for(int j=1;j<QS[qi];j++)for(int phase=0;phase<QS[qi];phase++){
  Acc &z=A[F][lane][qi][j][phase];int q=QS[qi],R=2+6*lane;
  if(!z.n){cerr<<"missing bin\n";return 5;}
  auto per=[&](uint64_t a){return (double)a/z.n;};
  auto pct=[&](uint64_t a,uint64_t b){return b?100.*a/b:0.;};
  int E420=R+(F?210:0); // NOTE this is *not* always E mod420; see corrected below.
  // E mod420 has two residues with same mod210; identify the correct one by E mod12.
  // Because 210=6 mod12, adding 210 swaps E02 and E08. Base R mod12 determines F.
  E420= (R%12 == (F?8:2)) ? R : R+210;
  cout<<q<<','<<j<<','<<6*q<<",E"<<(F?"08":"02")<<','<<R<<','<<E420<<','<<phase<<','<<420*q<<','<<(E420+420*phase)<<','<<z.n<<','
   <<per(z.sumDscaled)/q<<','<<per(z.sumSrank)<<','<<per(z.sumArank)<<','
   <<pct(z.win8,z.n)<<','<<pct(z.win16,z.n)<<','<<pct(z.srcwin8,z.n)<<','<<pct(z.srcwin16,z.n)<<','
   <<per(z.hitK8)<<','<<per(z.hitK16)<<','<<per(z.sourceK8)<<','<<per(z.sourceK16)<<','
   <<per(z.hit25)<<','<<per(z.eligible25)<<','<<per(z.source25)<<','<<pct(z.any25,z.n)<<','
   <<pct(z.hit25,z.eligible25)<<','<<pct(z.hit25,z.source25)<<','
   <<per(z.hit50)<<','<<per(z.eligible50)<<','<<per(z.source50)<<','<<pct(z.any50,z.n)<<','
   <<z.e25pos<<','<<z.e25neg<<','<<z.h25pos<<','<<z.h25neg<<','
   <<pct(z.bestDpos,z.n)<<','<<pct(z.bestDneg,z.n)<<'\n';
 }
 cerr<<"OK total_rows="<<total<<" high_range="<<filtered<<" frac_checks="<<verified<<" output_rows=4340\n";
}
