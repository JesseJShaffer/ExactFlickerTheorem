#include <bits/stdc++.h>
using namespace std;
vector<string> s(const string &l){vector<string>a;size_t old=0;while(1){auto p=l.find(',',old);if(p==string::npos){a.push_back(l.substr(old));return a;}a.push_back(l.substr(old,p-old));old=p+1;}}
int main(int argc,char**argv){if(argc!=3)return 2;ifstream a(argv[1]),b(argv[2]);if(!a||!b)return 2;string s1,s2;getline(a,s1);getline(b,s2);long long n=0;while(getline(a,s1)){if(!getline(b,s2)){cerr<<"reference short\n";return 3;}auto x=s(s1),y=s(s2);if(x[0]!=y[0]||x[6]!=y[4]||x[7]!=y[5]||x[8]!=y[10]||x[9]!=y[11]){cerr<<"mismatch row "<<n<<" E "<<x[0]<<" ref "<<y[0]<<"\n";return 4;}n++;}if(getline(b,s2)){cerr<<"ref long\n";return 5;}cerr<<"Independent previously computed Midpoint/Extremis comparisons: "<<n<<" / "<<n<<" matched exact\n";return 0;}
