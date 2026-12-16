// Same cut, support and cost as BilateralRotorProbe/readout.py.
// Gaps left by unscreened radii, and unpaired endpoints, are charged once.
struct Contacts {
    int raw=0, net=0, third=0;
};
struct Ledger {
    int B=0;
    std::vector<Contacts> label;
    explicit Ledger(int n) : label(n+1) {}
    void add(const FactorRead& r, int z) {
        int low=0;
        for (int i=0; i<r.count; ++i) low+=r.primes[i]<=z;
        int high=r.count-low;
        B+=1+(high ? 0 : std::max(0,low-1));
        for (int i=0; i<r.count; ++i) {
            int p=r.primes[i];
            auto& v=label[p];
            ++v.raw;
            v.net+=p<=z ? 1-high : 1;
            if (p<=z && high) {
                assert(r.depth==3 || r.depth==4);
                v.third+=(r.depth==3 ? high : 0);
            }
        }
    }
};
constexpr integer unit=integer(1)<<60;
struct Bill {
    integer B=0,D=0,F=0,Q=0,R=0,X3=0,X=0;
    bool pass(integer refund, integer omitted) const {
        integer room=B-omitted-D+refund-F;
        return room>0 && 10*room*room>3*Q;
    }
    void write() const {
        std::printf(" %ld %ld %ld %ld %ld %ld %ld",B,D,F,Q,R,X3,X);
    }
};

Bill cost(const Ledger& a,const std::vector<int>& bank,int n,int b,int z,int M,
          int deleted,int expected) {
    Bill r;
    r.B=a.B;
    int count=0;
    for (int p:bank) {
        if (p>n) break;
        auto v=a.label[p];
        count+=v.net;
        if (p<=2*M*(p<=z ? b : z)) {
            r.D+=v.raw;
            r.X3+=v.third;
            r.X+=v.raw-v.net;
        } else {
            r.F+=std::min(M,std::max(0,v.net));
            if (v.net>M) {
                integer w=(p>z ? 3 : 5)*p;
                r.Q+=w*(v.net-M)*(v.net-M);
                r.R+=(unit+w-1)/w;
            }
        }
    }
    assert(r.B-count==expected && r.X>=r.X3);
    assert(r.R<=3*unit/10);
    // Deleting P-1 keeps all strike clocks and all synchronized pairs.
    // On the even-depth control the inputs were filtered before matching.
    assert(!r.pass(r.X,deleted));
    return r;
}

void fold_sweep(const std::vector<FactorRead>& rows,const std::vector<int>& bank,
                int n,int b,int z,int primes) {
    Ledger total(n),sync(n),even(n),esync(n);
    for (int i=1; i<=2*n; ++i) {
        const auto& row=rows[i-1];
        if (!row.live) continue;
        total.add(row,z);
        bool is_even=row.depth%2==0;
        if (is_even) even.add(row,z);
        int j=2*n-i;
        bool common=false,both_even=false;
        if (j>0 && i!=j && rows[j-1].live) {
            for (int k=0; k<row.count; ++k) {
                int p=row.primes[k];
                if (pulse(p,integer(n)*(n+1)) && pulse(p,std::abs(n-i))) {
                    common=true;
                    break;
                }
            }
            both_even=is_even && rows[j-1].depth%2==0;
        }
        if (!common) sync.add(row,z);
        if (is_even && !(common && both_even)) esync.add(row,z);
    }
    for (int M:{2,4,8}) {
        cost(total,bank,n,b,z,M,primes,primes).write();
        cost(sync,bank,n,b,z,M,primes,primes).write();
        cost(even,bank,n,b,z,M,0,0);
        cost(esync,bank,n,b,z,M,0,0);
    }
}
