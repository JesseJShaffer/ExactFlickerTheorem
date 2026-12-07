// Integer Loewner enclosures and Sylvester/Bareiss tests. Compile with -lgmpxx -lgmp.
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <vector>
#include <string>
using Z = mpz_class;
struct Box { Z lo, hi; };
using Row = std::vector<Box>;
using Matrix = std::vector<std::vector<Z>>;
Box add(const Box &a, const Box &b) { return {a.lo+b.lo,a.hi+b.hi}; }
Box mul(const Box &a, long k) {
    if (k>=0) return {a.lo*k,a.hi*k};
    return {a.hi*k,a.lo*k};
}
Row combine(const Row &a, long s, const Row &b, long t) {
    Row out;
    for (size_t i=0;i<a.size();++i) out.push_back(add(mul(a[i],s),mul(b[i],t)));
    return out;
}
// A symmetric error matrix lies between plus/minus its absolute row sums on the diagonal.
Matrix bound(const Row &a, int n, int reversal, int side) {
    int size = reversal ? n/2 : n;
    Matrix m(size,std::vector<Z>(size));
    for(int i=0;i<size;++i) {
        Z radius = 0;
        for(int j=0;j<size;++j) {
            Box v = a[abs(i-j)];
            if (reversal) v=add(v,mul(a[n-1-i-j],reversal));
            // Work on twice the midpoint scale, keeping all integers exact.
            m[i][j]=v.lo+v.hi;
            radius+=v.hi-v.lo;
        }
        m[i][i]+=side*radius;
    }
    return m;
}
bool pd(Matrix a, std::vector<Z>* minors=nullptr) {
    Z previous=1, tmp;
    int n=a.size();
    for(int k=0;k<n;++k) {
        Z pivot=a[k][k];
        if(minors) minors->push_back(pivot);
        if(pivot<=0) return false;
        for(int i=k+1;i<n;++i)
            for(int j=i;j<n;++j) {
                tmp=pivot*a[i][j]-a[k][i]*a[k][j];
                mpz_divexact(a[i][j].get_mpz_t(),tmp.get_mpz_t(),previous.get_mpz_t());
            }
        previous=pivot;
    }
    return true;
}
bool test(const Row &a,int n,int side) {
    return pd(bound(a,n,1,side)) && pd(bound(a,n,-1,side));
}
const long GRID=1<<20;
std::pair<long,long> minimum(const Row &r, const Row &d, int n, int sign) {
    auto check=[&](long tick,int side) {return test(combine(r,sign*GRID,d,-tick),n,side);};
    long lo=-GRID,hi=GRID;
    while(!check(lo,-1)) {if(lo < -(1L<<47)) throw std::runtime_error("lower range"); lo*=2;}
    while(check(hi,1)) {if(hi > (1L<<47)) throw std::runtime_error("upper range"); hi*=2;}
    auto last=[&](int side) {
        long l=lo,u=hi;
        while(u-l>1){long m=l+(u-l)/2; if(check(m,side))l=m; else u=m;}
        return l;
    };
    return {last(-1), last(1)+1};
}
int main() {
    Row d(64),r(64),g(64),lift(64);
    for (Row *l:{&d,&r,&g,&lift}) for(auto &x:*l) std::cin>>x.lo>>x.hi;
    for(int n:{4,8,12,16,24,32,48,64}) {
        std::cout<<"{\"dim\":"<<n;
        Row w=combine(d,1,r,1),u=combine(d,1,r,-1);
        for(auto const &[name,row]:std::vector<std::pair<std::string,Row>>{{"D",d},{"W",w},{"D_minus_R",u},{"G",g}}) {
            std::vector<Z> minors;
            bool down=pd(bound(row,n,0,-1),&minors);
            bool up=down || pd(bound(row,n,0,1));
            std::cout<<",\""<<name<<"_status\":\""<<(down?"PD":(!up?"NON_PD":"UNRESOLVED"))<<"\"";
            if(n==64 || !down) {
                std::cout<<",\""<<name<<"_lower_minors\":[";
                for(size_t i=0;i<minors.size();++i) std::cout<<(i?",\"":"\"")<<minors[i]<<"\"";
                std::cout<<"]";
            }
        }
        auto min_u=minimum(u,g,n,1);
        std::cout<<",\"min_DminusR_over_G_grid20\":["<<min_u.first<<","<<min_u.second<<"]";
        Row D0=combine(d,1,lift,1), R0=combine(r,1,lift,-1);
        Row upper0=combine(D0,1,R0,-1);
        bool ok0=test(D0,n,-1), upper_positive=test(upper0,n,-1);
        bool upper_not_pd=!test(upper0,n,1);
        std::cout<<",\"historical_lift_D0_PD\":"<<(ok0?"true":"false")
                 <<",\"historical_lift_upper_status\":\""<<(upper_positive?"PD":(upper_not_pd?"NON_PD":"UNRESOLVED"))<<"\"";
        if(ok0 && (n==64 || n==16)) {
            auto l=minimum(R0,D0,n,1),t=minimum(R0,D0,n,-1);
            std::cout<<",\"historical_lift_rho_grid20\":["<<std::max(-l.second,-t.second)<<","<<std::max(-l.first,-t.first)<<"]";
        }
        if(n==64) {
            // Post-opening finite-grid witness. Both scaled pencils use the same W.
            Row D41=combine(d,10,g,41), R41=combine(r,10,g,-41);
            auto dyadic_margin=[&](int k) {
                long m=1L<<k;
                return test(combine(D41,m-1,R41,m),n,-1) &&
                       test(combine(D41,m-1,R41,-m),n,-1);
            };
            int lo=0,hi=55;
            bool good=dyadic_margin(hi);
            if(good) {
                while(hi-lo>1) {int m=(hi+lo)/2; if(dyadic_margin(m))hi=m; else lo=m;}
                std::cout<<",\"post_opening_41_over_10_verified_margin_dyadic_exponent\":"<<hi;
            }
        }
        if(test(d,n,-1)) {
            bool zero=true;for(int i=0;i<n;++i) zero &= r[i].lo==0 && r[i].hi==0;
            auto l=zero?std::make_pair(0L,0L):minimum(r,d,n,1);
            auto t=zero?std::make_pair(0L,0L):minimum(r,d,n,-1);
            std::cout<<",\"grid\":"<<GRID<<",\"min_signed_R\":["<<l.first<<","<<l.second
                     <<"],\"max_signed_R\":["<<-t.second<<","<<-t.first
                     <<"],\"rho\":["<<std::max(-l.second,-t.second)<<","<<std::max(-l.first,-t.first)
                     <<"],\"min_W\":["<<GRID+l.first<<","<<GRID+l.second<<"]";
        }
        std::cout<<"}\n";
    }
}
