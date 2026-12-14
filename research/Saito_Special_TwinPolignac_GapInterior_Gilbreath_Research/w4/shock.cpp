// First two characteristic fronts of one perturbed gap, with full-triangle controls.
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
static bool direct(const vector<int>& g,int n,int injected){
    vector<int> row(g.begin(),g.begin()+n+2);row[n]=injected;
    while(row.size()>1){
        for(size_t i=0;i+1<row.size();++i)row[i]=abs(row[i]-row[i+1]);
        row.pop_back();if(row.front()!=1)return true;
    }
    return false;
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    ifstream is(argv[1]);ofstream os(argv[2]);vector<int> ps;int x;
    while(is>>x)ps.push_back(x);assert(ps.size()>=10003);
    vector<int> g;for(size_t i=1;i<ps.size();++i)g.push_back(ps[i]-ps[i-1]);
    for(int n:{50,100,200,500,1000,2000,5000,10000}){
        // At difference step t the two altered boundary cells have values A,B;
        // the cell to the left of A is inherited unchanged from the base triangle.
        vector<int> base(g.begin(),g.begin()+n),left;
        for(int t=0;t<n;++t){
            assert(base.front()==1);
            left.push_back(base.back());
            for(size_t i=0;i+1<base.size();++i)base[i]=abs(base[i]-base[i+1]);
            base.pop_back();
        }
        int best=0,head=0,next=0,checked=0;
        for(int shock=2;shock<=4*n+256;shock+=2){
            int A=shock,B=g[n+1];
            for(int v:left){int tmp=abs(A-v);B=abs(B-A);A=tmp;}
            bool fails=A!=1||abs(A-B)!=1;
            if(n<=200){assert(fails==direct(g,n,shock));++checked;}
            if(fails){best=shock;head=A;next=abs(A-B);break;}
        }
        assert(best>0);
        os<<n<<' '<<ps[n]<<' '<<g[n]<<' '<<best<<' '<<head<<' '<<next<<' '<<checked<<'\n';
    }
}
