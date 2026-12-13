// Transpose on the unit cofactor. Use the sealed indexed RSC and F47 clocks.
#pragma once
#include "growth_grid.hpp"

struct Row : Wave {
    int nearB=0;
    vector<int> curved;
    explicit Row(int n):Wave(n),curved(n){}
    void shift(const Row& a,const Row& b){
        S+=a.S-b.S; H+=a.H-b.H; X+=a.X-b.X; P+=a.P-b.P; B+=a.B-b.B;
        born+=a.born-b.born; lost+=a.lost-b.lost; nearB+=a.nearB-b.nearB;
        for(size_t i=0;i<leak.size();++i){
            leak[i]+=a.leak[i]-b.leak[i]; curved[i]+=a.curved[i]-b.curved[i];
        }
        assert(P+H+B==S+X);
    }
};
struct Board6 {
    int W,z,base=0,q=0,C=0;
    vector<int> bank,unit,rank,heads,bucket;
    Board6(int W,int z,I U):W(W),z(z),rank(W+1),bucket(z+1){
        assert(I(z)*z*z<=U && U<I(z+1)*(z+1)*(z+1));
        // #171 prime-self protection. Stop at the first proper owner.
        for(int x=2;I(x-1)*(x-1)<=U;++x){
            bool clear=true;
            for(int p:bank){
                if(I(p)*p>x) break;
                if(pulse(p,x)){ clear=false; break; }
            }
            if(clear) bank.push_back(x);
        }
        int a=1;
        for(int p:bank){
            if(a==W){ q=p; break; }
            base=p; a*=p;
        }
        assert(a==W && q>=5 && z>=q);
        for(int r=1;r<W;++r){
            rank[r]=C;
            bool clear=true;
            for(int p:bank){
                if(p>=q) break;
                if(pulse(p,r)){ clear=false; break; }
            }
            if(clear){ unit.push_back(r); ++C; }
        }
        rank[W]=C;
        for(int p:bank) if(p>=base && p<=z && p<=97) heads.push_back(p);
        if(heads.back()<z) heads.push_back(z);
        for(int p:bank) if(q<=p && p<=z)
            bucket[p]=int(lower_bound(heads.begin(),heads.end(),p)-heads.begin());
    }
    I position(I u) const { return u/W*C+rank[u%W]; }
    void tile(int lo,int end,vector<Row>& waves,vector<Cell>& rows) const {
        I L=I(lo)*W,U=I(end)*W-1;
        rows.clear(); rows.reserve(C*(end-lo));
        for(int t=lo;t<end;++t) for(int r:unit) rows.push_back({I(t)*W+r});
        for(int p:bank){
            if(p<q) continue;
            if(I(p)*p>U) break;
            I first=position(max<I>(p,(L-1)/p+1)),last=position(U/p+1);
            I offset=(first/C)*W;
            int j=first%C;
            for(I i=first;i<last;++i){
                I u=offset+unit[j],x=p*u;
                if(++j==C){ j=0; offset+=W; }
                int w=int(x/W)-lo,r=x%W;
                assert(0<=w && w<end-lo && unit[rank[r]]==r);
                Cell& c=rows[w*C+rank[r]];
                // c.late temporarily stores the first early owner, also LPF(u)
                // when p > z and u composite. All proper powers are peeled.
                if(p<=z){
                    if(!c.proper) c.late=p;
                    ++c.proper;
                } else if(u>p){
                    bool curved=u<2*I(p);
                    assert(u>=p+2);
                    Row& a=waves[w];
                    if(!c.late){ ++a.B; a.nearB+=curved; }
                    else {
                        int b=bucket[c.late];
                        assert(b>0 && pulse(c.late,u));
                        if(curved) assert(I(c.late)*c.late<2*I(p));
                        ++a.leak[b]; a.curved[b]+=curved;
                    }
                }
                int e=0;
                assert(pulse(p,c.rem));
                do { c.rem/=p; ++e; } while(pulse(p,c.rem));
                c.sig+=rsc(e);
            }
        }
        for(auto& c:rows) c.late=0;
    }
};
