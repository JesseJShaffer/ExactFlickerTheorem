// Frozen physical origin sweep. Each event is the cofactor j of a single #088 owner.
// The segment tree retains the maximum prefix over *all* cofactor cuts after each move.
#include "native_bank.hpp"
struct Cell {int sum,top;};
struct Ledger{
    unsigned n=1;
    std::vector<Cell> cells;
    int off=0;
    explicit Ledger(unsigned N){
        while(n<=N)n*=2;
        cells.resize(2*n);
    }
    void update(int j,int delta){
        if(!j) return;
        unsigned i=unsigned(std::abs(j))+n;
        if(j>0)off+=delta;
        else delta=-delta;
        cells[i].sum+=delta;
        cells[i].top=std::max(0,cells[i].sum);
        for(i/=2;i;i/=2){
            const Cell &l=cells[2*i],&r=cells[2*i+1];
            cells[i]={l.sum+r.sum,std::max(l.top,l.sum+r.top)};
        }
    }
    int score()const {return cells[1].sum+cells[1].top;}
    int net()const {return cells[1].sum;}
};
static Big fourth(int v){ Big t=std::max(v,0);return t*t*t*t; }
static void scan(const unsigned N){
    assert(N>=30 && N<=100000);
    const U X=U(N)*N,H=2*N,Y=X+H;
    auto ps=promote(N);
    Ledger v(N);
    std::vector<int> last(H);
    Big on=0,off=0,terminal=0,net_only=0;
    U rises=0,positives=0,worst=0,processed=0,matched=0;
    std::int64_t net=0;
    int peak=0;
    const U span=65536;
    for(U L=0;L<Y;L+=span){
        U R=std::min(Y,L+span);
        std::vector<U> a(R-L);
        for(U m=L+1;m<=R;++m)a[m-L-1]=m;
        for(U p:ps){
            if(p>R)break;
            for(U u=L/p+1;u<=R/p;++u){
                U &r=a[p*u-L-1];
                assert(pulse(p,r));
                do{r/=p;}while(pulse(p,r));
            }
        }
        for(U x=L+1;x<=R;++x){
            const U p=a[x-L-1];
            int j=0;
            if(p>N && p<=Y/6){
                const U u=x/p;
                assert(p*u==x && u<=N);
                if(u>=6){
                    assert(sign(u)==sign(x));
                    j=int(u)*sign(u);
                    rises+=j>0;
                }
            }
            const U i=(x-1)%H;
            if(j!=last[i]){
                v.update(last[i],-1);
                v.update(j,1);
                last[i]=j;
            }
            if(x<H) continue;
            ++processed;
            int b=v.score(),d=v.net();
            on+=fourth(b);
            off+=fourth(2*v.off);
            terminal+=fourth(2*d);
            net_only+=fourth(d);
            if(b>peak){peak=b;worst=x-H;}
            net+=d;
            assert(net<=0 && b<=2*v.off);
            positives+=b>0;
            matched+=b==d;
        }
    }
    assert(processed==X+1);
    std::cout<<N<<" "<<processed<<" "<<positives<<" "<<matched<<" "<<peak<<" "<<worst<<" "
        <<v.score()<<" "<<v.net()<<" "<<rises<<" "<<digits(on)<<" "<<digits(off)<<" "
        <<digits(terminal)<<" "<<digits(net_only)<<" "<<net<<"\n"<<std::flush;
}
int main(int argc,char **argv){for(int i=1;i<argc;++i)scan(std::stoul(argv[i]));}
