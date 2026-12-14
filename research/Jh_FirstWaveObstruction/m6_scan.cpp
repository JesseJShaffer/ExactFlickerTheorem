#include "m6_grid.hpp"
#include <string>

struct Profile {
    int live=0,withoutX=0,withoutBirth=0,jointOff=0,firstFail=0,troughs=0;
    int low=100000000,start=0;
    I sum=0,B=0,near=0;
    array<int,11> witness{};
    int prior=0,last=0,nearExact=100000000,atExact=0,wideExact=100000000;
    int splitLow=0,splitPrior=0;
    bool splitCandidate=false,possible=false;
    void close(){ splitLow+=splitCandidate; splitCandidate=false; troughs+=possible; possible=false; last=0; }
    void add(int t,const Row& b,int spill,int curved,int rawSpill,int priorSpill){
        int m=b.P-spill;
        if(t!=last+1) close();
        troughs+=possible && prior<=m;
        splitLow+=splitCandidate && splitPrior<=m+curved;
        splitCandidate=!last || m+curved<splitPrior;
        splitPrior=m+curved;
        possible=!last || m<prior;
        prior=m; last=t;
        if(m+curved<nearExact){ nearExact=m+curved; atExact=t; }
        wideExact=min(wideExact,b.P-curved);
        live+=m>0; withoutX+=m>b.X; withoutBirth+=m>(t>1 ? b.born : 0);
        jointOff+=b.P>rawSpill+b.X;
        if(m<=0 && !firstFail) firstFail=t;
        B+=b.B+spill; near+=b.nearB+curved; sum+=m;
        if(m<low){
            low=m; start=t;
            witness={b.S,b.H,b.X,b.P,b.B,spill,b.nearB,curved,t>1 ? b.born : 0,t>1 ? b.lost : 0,priorSpill};
        }
    }
};
struct Scope6 {
    int n=0;
    I S=0,H=0,X=0,P=0;
    vector<Profile> a;
    explicit Scope6(int size):a(size){}
    void add(int t,const Row& b,const vector<int>& previous){
        ++n; S+=b.S; H+=b.H; X+=b.X; P+=b.P;
        int spill=0,curved=0,raw=0;
        for(int u:b.leak) raw+=u;
        for(int i=int(a.size())-1;i>=0;--i){
            a[i].add(t,b,spill,curved,raw,previous[i]);
            spill+=b.leak[i]; curved+=b.curved[i];
        }
    }
    void emit(int group,const vector<int>& heads){
        cout<<"g "<<group<<" "<<n<<" "<<S<<" "<<H<<" "<<X<<" "<<P<<"\n";
        for(int i=0;i<int(a.size());++i){
            Profile& d=a[i]; d.close();
            cout<<"y "<<group<<" "<<heads[i]<<" "<<d.live<<" "<<d.low<<" "<<d.start<<" "
                <<d.firstFail<<" "<<d.sum<<" "<<d.withoutX<<" "<<d.withoutBirth<<" "<<d.jointOff
                <<" "<<d.B<<" "<<d.near<<" "<<d.troughs;
            cout<<" "<<d.nearExact<<" "<<d.atExact<<" "<<d.wideExact<<" "<<d.splitLow;
            for(int v:d.witness) cout<<" "<<v;
            cout<<"\n";
        }
    }
};
int main(int argc,char* argv[]){
    assert(argc==7);
    int W=stoi(argv[1]),h=stoi(argv[2]),T=stoi(argv[3]),z=stoi(argv[4]);
    int fresh=stoi(argv[5]),tile=stoi(argv[6]);
    Board6 g(W,z,I(T+h)*W-1);
    int C=g.C,n=int(g.heads.size()),first,last;
    assert(tile>0 && h>0 && h<=3);
    vector<Scope6> group(5,Scope6(n));
    while(cin>>first>>last){
        assert(first>0 && first<=last && last<=T);
        int start=max(1,first-1),finish=last+h;
        Turnover f(C);
        vector<Cell> cells;
        vector<Row> ring(h,Row(n));
        vector<int> prev(n);
        Row b(n);
        int prior=0,root=0;
        while(I(root+1)*(root+1)<I(first)*W) ++root;
        for(int lo=start;lo<finish;lo+=tile){
            int end=min(finish,lo+tile);
            vector<Row> waves(end-lo,Row(n));
            g.tile(lo,end,waves,cells);
            for(int j=lo;j<end;++j){
                Row& w=waves[j-lo];
                f.push(j-start+1,w,cells.data()+(j-lo)*C);
                b.shift(w,ring[j%h]); ring[j%h]=w;
                int t=j-h+1;
                if(t<start) continue;
                if(t>start) assert(prior+b.born==b.P+b.lost);
                if(t>=first){
                    I L=I(t)*W,U=L+I(h)*W-1;
                    while(I(root+1)*(root+1)<L) ++root;
                    bool gap=I(root+1)*(root+1)>U;
                    group[0].add(t,b,prev);
                    if(t>=fresh) group[1].add(t,b,prev);
                    if(gap) group[2].add(t,b,prev);
                    if(gap && t>=fresh) group[3].add(t,b,prev);
                    if(gap && I(root)*root/W+1==t && (h+1)*W<=2*root && 2*root<(h+1)*g.q*W)
                        group[4].add(t,b,prev);
                }
                prior=b.P;
                int spill=0;
                for(int i=n-1;i>=0;--i){ prev[i]=spill; spill+=b.leak[i]; }
            }
        }
        f.emit();
    }
    for(int i=0;i<int(group.size());++i) group[i].emit(i,g.heads);
}
