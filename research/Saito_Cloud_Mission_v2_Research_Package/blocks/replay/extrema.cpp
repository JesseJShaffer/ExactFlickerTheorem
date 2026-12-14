#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using Z = __int128;
Z number(std::string s) {
    bool neg = s[0] == '-'; Z v=0;
    for(char c: s) if(c!='-') v=10*v+(c-'0');
    return neg ? -v:v;
}
std::string decimal(Z v) {
    if(v<0) return "-" + decimal(-v);
    std::string s; do {s.push_back('0'+static_cast<int>(v%10)); v/=10;}while(v);
    std::reverse(s.begin(),s.end()); return s;
}
int main() {
    int w,last,groups;
    if(!(std::cin>>w>>last>>groups)) return 1;
    int base=w/last;
    std::vector<int> index(base+1);
    std::vector<Z> without(groups),with(groups);
    for(int i=0;i<groups;i++) {
        int d;std::string a,b;std::cin>>d>>a>>b;index[d]=i;
        without[i]=number(a);with[i]=number(b);
    }
    // The small gcd register only stores an index; each full tick is a single addition.
    std::vector<uint16_t> select(base);
    for(int j=0;j<base;j++) select[j]=index[std::gcd(base,j+1)];
    Z h=0,mn=0,mx=0;
    int phase=0;
    for(int rep=0;rep<last;rep++) for(uint16_t i:select) {
        if(++phase==last){h+=with[i];phase=0;} else h+=without[i];
        mn=std::min(mn,h);mx=std::max(mx,h);
    }
    if(h!=0) return 2;
    std::cout<<decimal(mn)<<" "<<decimal(mx)<<"\n";
}
