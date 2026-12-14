// Check the prefix that JhSq actually quantifies over. Starting at the last
// complete wave lets one physical prime cover consecutive eligible starts.
#include "m6_grid.hpp"
#include <string>

int main(int argc, char* argv[]) {
    assert(argc==6);
    int W=stoi(argv[1]), H=stoi(argv[2]), T=stoi(argv[3]);
    int z=stoi(argv[4]), mode=stoi(argv[5]);
    const Board6 g(W,z,I(T+H)*W-1);
    I good=0, checked=0, end=0, x=0, target=0;
    if(!mode) {
        I n=0;
        for(I t=1;t<=T;++t) {
            I lo=t*W, hi=lo+I(H)*W;
            while((n+1)*(n+1)<=lo) ++n;
            if(n*n==lo || hi>(n+1)*(n+1)) continue;
            ++good;
            if(t>end) {
                x=0;
                for(I w=t+H-1; w>=t && !x; --w) {
                    for(int r:g.unit) {
                        I c=w*W+r;
                        bool clear=true;
                        for(int p:g.bank) {
                            if(I(p)*p>c) break;
                            if(p<g.q) continue;
                            if(pulse(p,c)){clear=false;break;}
                        }
                        if(clear){x=c;break;}
                    }
                }
                assert(x); end=x/W;
                cout<<t<<" "<<x<<"\n";
                ++checked;
            }
            assert(lo<=x && x<hi);
            if(t==T) target=x;
        }
    } else {
        // Transpose by shell n. Check exact quotient/remainder at every
        // source through the square horizon, including the anchor primes.
        for(I n=1;n*n<I(T)*W;++n) {
            I a=n*n/W+1,b=min<I>(T,(n+1)*(n+1)/W-H);
            for(I t=a;t<=b;++t) {
                ++good;
                if(end<t){
                    I s=0; cin>>s>>x;
                    assert(cin && s==t && x>=2 && x<I(T+H)*W);
                    for(int p:g.bank) {
                        if(I(p)*p>x) break;
                        const I u=x/p;
                        assert(p*u<x && x<p*(u+1));
                    }
                    end=x/W;
                    ++checked;
                }
                assert(t*W<=x && x<(t+H)*W);
                if(t==T) target=x;
            }
        }
        I extra;
        assert(!(cin>>extra));
    }
    assert(target && target<I(T+H)*W);
    cerr<<good<<" "<<checked<<" "<<target<<"\n";
}
