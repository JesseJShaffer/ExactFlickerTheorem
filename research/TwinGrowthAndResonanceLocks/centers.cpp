// Integer accelerator for the replay. All lifts are one-based, ending at the anchor.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using I = int64_t;
using Bits = uint64_t;
using Gaps = std::vector<uint8_t>;

inline bool pulse(I q, I n) {return n/q != (n-1)/q;}
inline bool struck(I q, I k) {return pulse(q,6*k-1) || pulse(q,6*k+1);}

// gap[i] enters center i. Starting at the anchor, retain the final return exactly.
Gaps lift(const Gaps& g, int p) {
    Gaps next;
    next.reserve((p-2)*g.size());
    I k=0,last=0;
    for(int j=0;j<p;++j) for(int d:g) {
        k+=d;
        if(!struck(p,k)) {
            assert(0<k-last && k-last<64);
            next.push_back(k-last);
            last=k;
        }
    }
    assert(last==k && next.size()==(p-2)*g.size());
    return next;
}

const int pad=160;
struct Stats {
    I tri[64][64][64]={};  // distances (left, right, next right)
    I both[128][128]={}, multi[128][128]={};
    I inner[128]={}, simple=0, minimum=128;
    void add(const Stats& s) {
        for(int i=0;i<64;i++) for(int j=0;j<64;j++) for(int k=0;k<64;k++)
            tri[i][j][k]+=s.tri[i][j][k];
        for(int i=0;i<128;i++) {
            inner[i]+=s.inner[i];
            for(int j=0;j<128;j++) {
                both[i][j]+=s.both[i][j];
                multi[i][j]+=s.multi[i][j];
            }
        }
        simple+=s.simple;
        minimum=std::min(minimum,s.minimum);
    }
    void print(int p) const {
        std::cout<<"S "<<p<<" "<<simple<<" "<<(minimum==128?0:minimum)<<"\n";
        for(int i=0;i<64;i++) for(int j=0;j<64;j++) for(int k=0;k<64;k++)
            if(tri[i][j][k]) std::cout<<"T "<<i<<" "<<j<<" "<<k<<" "<<tri[i][j][k]<<"\n";
        for(int i=0;i<128;i++) {
            if(inner[i]) std::cout<<"I "<<i<<" "<<inner[i]<<"\n";
            for(int j=0;j<128;j++) if(both[i][j] || multi[i][j])
                std::cout<<"M "<<i<<" "<<j<<" "<<both[i][j]<<" "<<multi[i][j]<<"\n";
        }
    }
};

// Recenter the lift on 160p. Adding k to the center permutes all p wave
// labels because W is a unit. Test both arms on every recentered wave.
struct LiftGrid {
    Bits bank[2*pad]={};
    int arc=0;
    LiftGrid(int p, I W) {
        int a=0;
        for(int k=1;k<p;k++) if(struck(p,k)) {
            if(a) arc=std::min(k-a,p-k+a);
            a=k;
        }
        bool seen[40]={};
        for(int j=0;j<p;j++) {
            assert(!seen[W*j%p]);
            seen[W*j%p]=true;
            for(int d=-pad+1;d<pad;d++)
                if(struck(p,pad*p+W*j+d)) bank[d+pad]|=Bits(1)<<j;
        }
        for(int d=1;d<2*pad;d++) assert(std::popcount(bank[d])==2);
    }
    void row(const uint8_t* g, Stats& t) const {
        const Bits* b=bank+pad;
        int x=g[0],y=g[1];
        ++t.tri[x][y][g[2]];
        Bits L=b[-x], R=b[y];
        Bits pair=L&R;
        // Both adjacent strikes, or two successive strikes on one side.
        Bits events=(pair | (L & b[-x-g[-1]]) | (R & b[y+g[2]])) & ~b[0];
        while(events) {
            Bits e=events & -events;
            events^=e;
            int l=x,r=y,i=0,j=1;
            while(b[-l]&e) {l+=g[--i]; assert(l<128);}
            while(b[r]&e) {r+=g[++j]; assert(r<128);}
            if(pair&e) {
                ++t.inner[x+y];
                t.simple+=(i==-1 && j==2);
                ++t.both[l][r];
            } else {
                assert((i<=-2 && j==1) || (i==0 && j>=3));
                const I width=(i==0?r:l);
                assert(arc>0 && width>=arc+2);
                t.minimum=std::min(t.minimum,width);
                ++t.multi[l][r];
            }
        }
    }
};

// Stream the 31 waves separately. Include padding from adjacent waves
// through the first and last seams, but count only centers of this wave.
void stream31(const Gaps& g, I W, int j, const LiftGrid& lift37, Stats& t) {
    I first=(31+j)*W, k=first;
    const int margin=400;
    for(int i=1;i<=margin;i++) k-=g[g.size()-i];
    I last=k;
    Gaps h;
    h.reserve(g.size()+2*margin);
    auto push=[&](int d) {
        k+=d;
        if(!struck(31,k)) {
            assert(k>last && k-last<64);
            h.push_back(k-last);
            last=k;
        }
    };
    for(int i=margin;i>0;i--) push(g[g.size()-i]);
    assert(k==first);
    size_t start=h.size();
    for(int d:g) push(d);
    assert(k==first+W);
    size_t stop=h.size();
    for(int i=0;i<margin;i++) push(g[i]);
    assert(start>pad && h.size()-stop>pad);
    for(size_t i=start;i<stop;i++) lift37.row(&h[i],t);
}

int main() {
    Gaps g=lift({1},5);
    I W=5;
    for(int p:{7,11,13,17,19,23,29,31,37}) {
        LiftGrid grid(p,W);
        Stats total;
        if(p<37) {
            Gaps h;
            for(int i=-pad;i<I(g.size())+pad;i++) h.push_back(g[(i+pad*I(g.size()))%g.size()]);
            for(size_t i=0;i<g.size();i++) grid.row(&h[pad+i],total);
        } else {
            #pragma omp parallel
            {
                Stats local;
                #pragma omp for schedule(dynamic)
                for(int j=0;j<31;j++) stream31(g,W/31,j,grid,local);
                #pragma omp critical
                total.add(local);
            }
        }
        total.print(p);
        if(p<31) g=lift(g,p);
        W*=p;
    }
}
