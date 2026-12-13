// Integer tile evaluator for probe_growth.py. Index by physical wave and unit slot.
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using I = int64_t;
inline bool pulse(I p, I x) { return x/p != (x-1)/p; }

// Additive encoding of #026 (k,j,ell,s,B) with j0=j-s and c0=ell-s.
// All five digits fit since the maximum possible depth is <16 on this domain.
inline int rsc(int e) {
    int cb=min(e%2,e/2), sq=e/2-cb;
    return e%2-cb+16*(sq>0)+256*cb+4096*cb*(sq>0)+65536*sq;
}
struct Cell { I rem; int sig=0, proper=0, late=0; };
struct Wave {
    int S=0,H=0,X=0,B=0,P=0,born=0,lost=0;
    vector<int> leak;
    explicit Wave(int n):leak(n){}
};
struct Grid {
    int W,h,T,z,base=0,q=0;
    vector<int> prime,owner,unit,col,y,index,cof,inv;
    Grid(int W,int h,int T,int z):W(W),h(h),T(T),z(z),col(W,-1),index(z+1,-1) {
        I U=I(T+h)*W-1, V=U/(z+1);
        assert(W>=30 && W<=2310 && h>=1 && h<=3 && T>0 && U<=4000000000LL);
        assert(I(z)*z*z<=U && U<I(z+1)*(z+1)*(z+1) && V*V>=U);
        // #171. Generate in birth order, stopping at first proper hit.
        owner.resize(V+1);
        for(int x=2;x<=V;x++){
            owner[x]=x;
            for(int p:prime){
                if(I(p)*p>x) break;
                if(pulse(p,x)){ owner[x]=p; break; }
            }
            if(owner[x]==x) prime.push_back(x);
        }
        int w=1;
        for(int p:prime){
            if(w==W){ q=p; break; }
            base=p; w*=p; assert(w<=W);
        }
        assert(q>=7 && q<=z && h<=q);
        for(int r=1;r<W;r++){
            bool clear=true;
            for(int p:prime){ if(p>=q) break; if(pulse(p,r)) clear=false; }
            if(clear){ col[r]=int(unit.size()); unit.push_back(r); }
        }
        for(int u=z+1;u<=V;u++) if(col[u%W]>=0) cof.push_back(u);
        y.push_back(base); inv.push_back(0);
        for(int p:prime){
            if(p<q) continue;
            if(p>z) break;
            index[p]=int(y.size());
            int a=1;
            while((W*a)%p!=1) ++a;
            inv.push_back(a); y.push_back(p);
        }
    }

    // #163 / #166. A clock strikes a slot at one t-phase per p.
    // Remove every power, retaining only proper strikes for H and X.
    void tile(int lo, int end, vector<Wave>& waves, vector<Cell>& rows) const {
        int C=int(unit.size());
        rows.clear(); rows.reserve(C*(end-lo));
        for(int t=lo;t<end;t++) for(int r:unit) rows.push_back({I(t)*W+r});
        for(int i=1;i<int(y.size());i++){
            int p=y[i];
            for(int j=0;j<C;j++){
                int b=(p-(inv[i]*unit[j])%p)%p;
                for(int t=lo+(b+p-lo%p)%p;t<end;t+=p){
                    Cell& c=rows[(t-lo)*C+j];
                    I x=I(t)*W+unit[j];
                    assert(pulse(p,unit[j]+W*(t%p)) && pulse(p,c.rem));
                    c.proper+=I(p)*p<=x;
                    int e=0;
                    do { c.rem/=p; ++e; } while(pulse(p,c.rem));
                    c.sig+=rsc(e);
                }
            }
        }
        // #086 / #088. Transpose once on u. Partition the nested partial
        // caps by the first owner of u. Include square leaks in the cap.
        I L=I(lo)*W,U=I(end)*W-1;
        for(int p:prime){
            if(p<=z) continue;
            if(I(p)*p>U) break;
            auto it=lower_bound(cof.begin(),cof.end(),max<I>(p,(L-1)/p+1));
            for(;it!=cof.end() && *it<=U/p;++it){
                int u=*it;
                I x=I(p)*u;
                int w=int(x/W)-lo,j=col[x%W];
                assert(j>=0);
                Cell& c=rows[w*C+j];
                // The residual has at most two factors above the cube cutoff.
                if(I(p)*p<=c.rem){ assert(!c.late); c.late=p; }
                if(u==p) continue;
                assert(u>=p+2);
                if(owner[u]==u) ++waves[w].B;
                else {
                    int a=owner[u];
                    assert(a<=z && index[a]>0);
                    ++waves[w].leak[index[a]];
                }
            }
        }
    }
};
struct Turnover {
    vector<int> prev,ids=vector<int>(1<<20,-1),key;
    I flow[128][128]={},first[128]={},last[128]={};
    int previous=0;
    explicit Turnover(int C):prev(C,-1){}
    void push(int t,Wave& w,Cell* rows){
        for(int j=0;j<int(prev.size());j++){
            auto c=rows[j];
            if(c.late) c.sig+=c.rem==I(c.late)*c.late?rsc(2):2;
            else if(c.rem>1) ++c.sig;
            int s=c.sig;
            assert(s>0 && s<int(ids.size()));
            if(ids[s]<0){ ids[s]=int(key.size()); key.push_back(s); assert(key.size()<=128); }
            int a=prev[j],b=ids[s];
            if(a>=0){
                ++flow[a][b]; --last[a];
                w.born+=(key[a]!=1 && s==1);
                w.lost+=(key[a]==1 && s!=1);
            } else ++first[b];
            ++last[b]; prev[j]=b;
            if((s & 0xF0F)==0) continue; // all exponents even
            ++w.S; w.H+=c.proper; w.X+=max(0,c.proper-1);
            w.P+=s==1;
        }
        assert(w.P+w.H+w.B==w.S+w.X);
        if(t>1) assert(w.P+w.lost==previous+w.born);
        previous=w.P;
    }
    void emit() const {
        for(int i=0;i<int(key.size());i++){
            cout<<"m "<<key[i]<<" "<<first[i]<<" "<<last[i]<<"\n";
            for(int j=0;j<int(key.size());j++) if(flow[i][j])
                cout<<"f "<<key[i]<<" "<<key[j]<<" "<<flow[i][j]<<"\n";
        }
    }
};
