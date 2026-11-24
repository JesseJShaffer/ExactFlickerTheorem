#include <bits/stdc++.h>
using namespace std;
int main(int argc,char **argv){if(argc!=3)return 2;int maxE=atoi(argv[1]);vector<uint8_t> prime(maxE+1,1);prime[0]=prime[1]=0;for(int q=2;q*q<=maxE;q++)if(prime[q])for(int x=q*q;x<=maxE;x+=q)prime[x]=0;vector<int> rail;for(int p=7;p<=maxE/2;p++)if(prime[p]&&p%6==1)rail.push_back(p);
 ofstream f(argv[2]);f<<"E,family,extK3_hits,sqrtK3_hits,extK5_hits,sqrtK5_hits,extK10_hits,sqrtK10_hits,extK20_hits,sqrtK20_hits,number_candidates_checked_K20,windows_overlap_K5,windows_overlap_K10,windows_overlap_K20\n";
 for(int E=98;E<=maxE;E+=6){int c=E%12;if(c!=2&&c!=8)continue;int M=E/2;double R=sqrt(double(E));auto end=lower_bound(rail.begin(),rail.end(),M);int N=(int)(end-rail.begin());auto x=lower_bound(rail.begin(),end,(int)floor(R));int up=(int)(x-rail.begin()),dn=up-1;vector<int> sqrtCand;int K=min(20,N);while((int)sqrtCand.size()<K){double ud=up<N?abs(rail[up]-R):1e20;double dd=dn>=0?abs(rail[dn]-R):1e20;if(dd<=ud)sqrtCand.push_back(rail[dn--]);else sqrtCand.push_back(rail[up++]);}
 int Ehits[4]={},Shits[4]={};int ks[4]={3,5,10,20};bool overlaps[4]={};for(int t=0;t<4;t++){int z=min(ks[t],K);unordered_set<int> ex;for(int j=0;j<z;j++){int p=rail[j];ex.insert(p);Ehits[t]+=prime[E-p];Shits[t]+=prime[E-sqrtCand[j]];}
 for(int j=0;j<z;j++)overlaps[t]|=ex.count(sqrtCand[j]);}
 f<<E<<",E"<<(c==2?"02":"08");for(int t=0;t<4;t++)f<<","<<Ehits[t]<<","<<Shits[t];f<<","<<K<<","<<overlaps[1]<<","<<overlaps[2]<<","<<overlaps[3]<<"\n";
 }
}
