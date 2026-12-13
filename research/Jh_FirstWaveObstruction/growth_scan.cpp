// Accelerates the exact wave loop. Read the tables with probe_growth.py.
#include "growth_grid.hpp"
struct Metric {
    int live=0,minimum=100000000,start=0,firstFail=0;
    I total=0;
    void add(int v,int t){
        live+=(v>0); total+=v;
        if(v<minimum){ minimum=v; start=t; }
        if(v<=0 && !firstFail) firstFail=t;
    }
};
struct Scope {
    int count=0,first=0;
    vector<Metric> profile;
    explicit Scope(int n):profile(n+2){}
    void push(const Wave& b,int off,int t){
        ++count;
        if(!first) first=t;
        int m=b.S+b.X-b.H-b.B;
        assert(m==b.P);
        for(int i=int(b.leak.size())-1;i>=0;i--){
            profile[i].add(m,t);
            m-=b.leak[i];
        }
        profile[b.leak.size()].add(off,t);
        profile[b.leak.size()+1].add(m-b.X,t);
    }
    void emit(int kind,const vector<int>& y) const {
        cout<<"s "<<kind<<" "<<count<<" "<<first<<"\n";
        for(int i=0;i<int(profile.size());i++){
            auto a=profile[i];
            int head=i<int(y.size())?y[i]:int(y.size())-1-i;
            cout<<"y "<<kind<<" "<<head<<" "<<a.live<<" "<<a.minimum<<" "
                <<a.start<<" "<<a.firstFail<<" "<<a.total<<"\n";
        }
    }
};
// Independent control on every wave. For W=2310 stop at first prime,
// otherwise compare the exact number from direct division on the unit slots.
int check_wave(const Grid& g,int t,int P){
    int count=0;
    for(int r:g.unit){
        I x=I(t)*g.W+r;
        bool ok=true;
        for(int p:g.prime){
            if(I(p)*p>x) break;
            if(x%p==0){ ok=false; break; }
        }
        if(ok){ ++count; if(g.W==2310) break; }
    }
    assert(g.W==2310 ? (count>0)==(P>0) : count==P);
    return count>0;
}
int main(int argc,char* argv[]){
    assert(argc==6);
    int W=stoi(argv[1]),h=stoi(argv[2]),T=stoi(argv[3]),z=stoi(argv[4]),tile=stoi(argv[5]);
    Grid g(W,h,T,z);
    int n=int(g.y.size()), C=int(g.unit.size()), last=T+h-1;
    assert(tile>0 && tile<=4096);
    Turnover f(C);
    vector<Cell> rows;
    vector<Wave> ring(h,Wave(n));
    Wave b(n);
    Scope all(n),gap(n),relay(n);
    auto next=upper_bound(g.prime.begin(),g.prime.end(),z);
    int cap=0,root=0,live=0;
    I checks=0,raw=0,extra=0,terminal=0;
    for(int lo=1;lo<=last;lo+=tile){
        int end=min(last+1,lo+tile);
        vector<Wave> waves(end-lo,Wave(n));
        g.tile(lo,end,waves,rows);
        for(int j=lo;j<end;++j){
            Wave& w=waves[j-lo];
            f.push(j,w,rows.data()+(j-lo)*C);
            live+=check_wave(g,j,w.P);
            raw+=w.H; extra+=w.X; terminal+=w.B;
            Wave& prev=ring[j%h];
            b.S+=w.S-prev.S; b.H+=w.H-prev.H; b.B+=w.B-prev.B; b.X+=w.X-prev.X;
            b.P+=w.P-prev.P;
            b.born+=w.born-prev.born; b.lost+=w.lost-prev.lost;
            for(int i=1;i<n;i++) b.leak[i]+=w.leak[i]-prev.leak[i];
            prev=w;
            if(j<h) continue;
            int t=j+1-h;
            I L=I(t)*W,U=I(t+h)*W-1;
            while(I(root+1)*(root+1)<L) ++root;
            while(next!=g.prime.end() && I(*next)*(*next)<=U) {
                cap+=min(C,1+(h*W-1)/(2*(*next)));
                ++next;
            }
            assert(b.B<=cap);
            int off=b.S-b.H-cap;
            all.push(b,off,t);
            if(I(root+1)*(root+1)>U){
                gap.push(b,off,t);
                // Earliest mark of an actual shell in this bypass stage.
                if(I(root)*root/W+1==t && (h+1)*W<=2*root && 2*root<(h+1)*g.q*W)
                    relay.push(b,off,t);
            }
            static int prior=0;
            if(t>1){ assert(prior+b.born==b.P+b.lost); ++checks; }
            prior=b.P;
        }
    }
    cout<<"c "<<C<<" "<<last<<" "<<live<<" "<<raw<<" "<<extra<<" "<<terminal<<" "<<checks<<"\n";
    all.emit(0,g.y); gap.emit(1,g.y); relay.emit(2,g.y);
    f.emit();
}
