#include <gmpxx.h>
#include <iostream>
#include <vector>

// Exact signed pivots of a symmetric integer matrix; strict positivity is sufficient.
int main() {
    unsigned n;
    while (std::cin >> n) {
        std::vector<std::vector<mpz_class>> a(n,std::vector<mpz_class>(n));
        for(unsigned i=0; i<n; ++i) for(unsigned j=0; j<=i; ++j) std::cin>>a[i][j];
        mpz_class previous=1;
        bool positive=true;
        for(unsigned k=0; k<n; ++k) {
            const mpz_class pivot=a[k][k];
            if(pivot<=0) {positive=false;break;}
            for(unsigned i=k+1;i<n;++i) for(unsigned j=k+1;j<=i;++j) {
                mpz_class val=a[i][j]*pivot-a[i][k]*a[j][k];
                mpz_divexact(a[i][j].get_mpz_t(),val.get_mpz_t(),previous.get_mpz_t());
            }
            previous=pivot;
        }
        std::cout<<(positive?1:0)<<std::endl;
    }
}
