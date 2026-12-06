// Exhaustive shells in [32,4096], including the off-grid prime cubes.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
int main() {
    const int max_n=4096,limit=(max_n+1)*(max_n+1)-1;
    std::vector<unsigned short> smallest(limit+1,0);
    for (int p=2;p*p<=limit;p++) {
        if (smallest[p]) continue;
        for (int k=p*p;k<=limit;k+=p) if (smallest[k]==0) smallest[k]=p;
    }
    std::cout<<"N,W,q90,strict_bad,inclusive_bad,first_strict_bad,first_cube,cube_bad,strict_total,strict_cube_bad\n";
    for (int w : {2,6}) for (int n=32;n<=max_n;n++) {
        int L=n*n,U=n*(n+2);
        std::vector<int> rank;
        for(int m=L+1;m<=U;m++) if (m%2 && (w==2 || m%3) && smallest[m]) rank.push_back(smallest[m]);
        if(rank.empty()) return 2;
        std::sort(rank.begin(),rank.end());
        int q=rank[(9*rank.size()+9)/10-1],bad=0,inc=0,first=0,cube=0,ncube=0,total=0,strictcube=0;
        for(int m=L+1;m<=U;m++) {
            if(m%2==0||(w==6&&m%3==0)||smallest[m]==0)continue;
            int p=smallest[m];bool ge3=smallest[m/p]!=0;
            if(p>q)total++;
            if(p>=q&&ge3)inc++;
            if(p>q&&ge3){bad++;if(!first)first=m;}
            int64_t p3=int64_t(p)*p*p;
            if(p3>L&&ge3){if(p3!=m)return 3;ncube++;if(!cube)cube=m;}
            if(p3>U&&ge3)strictcube++;
            if(p3==m && p3>L && !ge3) return 4;
        }
        std::cout<<n<<','<<w<<','<<q<<','<<bad<<','<<inc<<','<<first<<','<<cube<<','<<ncube<<','<<total<<','<<strictcube<<'\n';
    }
}
