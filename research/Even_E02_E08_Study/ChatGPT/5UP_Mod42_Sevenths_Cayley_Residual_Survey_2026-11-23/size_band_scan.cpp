#include <bits/stdc++.h>
using namespace std; struct Stats {long long n=0, m=0, x=0, s1=0, s6=0;};
int main(int argc,char**argv){if(argc!=2)return 2;string str;getline(cin,str);Stats S[4][7];int rows=0;
while(getline(cin,str)){long long v[34];int i=0;const char *a=str.c_str(),*p=a;while(*p){if(*p==','){v[i++]=atoll(a);a=p+1;}p++;}v[i++]=atoll(a);if(i!=34)return 3;int E=v[0],c=(v[3]-2)/6;int b=E<=10000?0:E<=100000?1:E<=1000000?2:3;auto&t=S[b][c];t.n++;t.m+=v[7];t.x+=v[9];t.s1+=v[11];t.s6+=v[31];rows++;}
ofstream f(string(argv[1])+"/mod42_size_band_summary.csv");f<<"band,E_mod42,E_mod7,targets,mean_mid,mean_ext,mean_s1,mean_s6\n";const string B[]={"14_to_10000","10000_to_100000","100000_to_1000000","1000000_to_10000000"};
for(int b=0;b<4;b++)for(int c=0;c<7;c++){auto&t=S[b][c];int mod42=2+6*c;f<<B[b]<<','<<mod42<<','<<mod42%7<<','<<t.n<<fixed<<setprecision(5)<<','<<double(t.m)/t.n<<','<<double(t.x)/t.n<<','<<double(t.s1)/t.n<<','<<double(t.s6)/t.n<<'\n';}
cerr<<"size band total rows: "<<rows<<"\n";
}
