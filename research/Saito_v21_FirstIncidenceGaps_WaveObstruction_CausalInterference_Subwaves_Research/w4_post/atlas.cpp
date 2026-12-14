#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <unistd.h>

using U=uint64_t;
void require(bool yes) { if (!yes) { std::cerr<<"integer audit failure\n"; std::exit(2); } }
struct Stats {
    std::vector<U> aligned, any;
    U aligned_max=0, any_max=0, first=0, nrows=0, prime_total=0, dead=0;
    explicit Stats(U cells):aligned(cells+1),any(cells+1){}
    void count(U w,U a,U mode,U j,U n,U r,U s,U gamma) {
        require(r<=s && s<=gamma && (r==gamma)==(n==0) && (s==gamma)==(n==0));
        if (n==0 && !first) first=j;
        dead+=n==0;
        if (r>aligned_max || s>any_max) {
            aligned_max=std::max(r,aligned_max);any_max=std::max(s,any_max);
            std::cout<<"R "<<w<<" "<<a<<" "<<mode<<" "<<j<<" "<<aligned_max<<" "<<any_max<<"\n";
        }
        ++nrows; prime_total+=n; ++aligned[r]; ++any[s];
    }
    void flush(U w,U a,U mode,U last) {
        std::cout<<"T "<<w<<" "<<a<<" "<<mode<<" "<<last<<" "<<nrows<<" "<<prime_total<<" "<<dead<<" "<<first<<" "<<aligned_max<<" "<<any_max<<"\n";
        for(U r=0;r<aligned.size();++r) if (aligned[r]||any[r])
            std::cout<<"H "<<w<<" "<<a<<" "<<mode<<" "<<r<<" "<<aligned[r]<<" "<<any[r]<<"\n";
    }
};
constexpr U limit=1000000000;
const U* ps; const U* stop;
template<U W,U A> void fixed() {
    constexpr U cells=A/W;
    U last=limit/A-1,checkpoint=1000;
    require((limit+1)/A-1==last);
    const U *it=std::lower_bound(ps,stop,A), *initial=it;
    std::array<Stats,2> stats={Stats(cells),Stats(cells)};
    for(U j=1;j<=last;j++){
        U lo=j*A,hi=lo+A-1,leading=A,trailing=A;
        U aligned=0, longest_inside=0, next_cell=0, prev=0;
        const U*begin=it;
        while (it<stop && *it<=hi) {
            U p=*it++, off=p-lo, cell=off/W;
            require(p%2==1 && off>0 && off%W>0 && cell<cells);
            if(prev==0) leading=off;
            else longest_inside=std::max(longest_inside,p-prev-1);
            if(cell>=next_cell){aligned=std::max(aligned,cell-next_cell);next_cell=cell+1;}
            prev=p;
        }
        U num=it-begin;
        if(num) trailing=hi-prev;
        aligned=std::max(aligned,cells-next_cell);
        for(U mode=0;mode<2;mode++){
            U longest=num?std::max({longest_inside,leading-mode,trailing+mode}):A;
            U all=std::max(aligned,longest/W);
            stats[mode].count(W,A,mode,j,num,aligned,all,cells);
        }
        if(j==checkpoint/A-1) {
            for(U mode=0;mode<2;mode++)
                std::cout<<"C "<<W<<" "<<A<<" "<<mode<<" "<<checkpoint<<" "<<j<<" "<<stats[mode].aligned_max<<" "<<stats[mode].any_max<<"\n";
            checkpoint*=10;
        }
        // Small checkpoints can precede j=1 for this width.
        while(checkpoint<=limit && checkpoint/A<j+2) checkpoint*=10;
    }
    for(U mode=0;mode<2;mode++){
        require(stats[mode].prime_total==U(it-initial) && stats[mode].nrows==last);
        stats[mode].flush(W,A,mode,last);
    }
}
template<U W> void shell(const std::string& scratch) {
    std::ofstream out(scratch+"/shell_"+std::to_string(W)+".tsv");
    require(bool(out));
    const U*it=ps;
    U cumulative_aligned=0,cumulative_any=0;
    for(U n=1;n<=31622;n++) {
        U lo=n*n+1,hi=(n+1)*(n+1)-1, width=2*n, gamma=(width+W-1)/W;
        U aligned=0,longest=0, next_cell=0, prev=lo-1;
        while(it<stop && *it<lo)++it;
        const U*begin=it;
        while(it<stop && *it<=hi){
            U p=*it++,cell=(p-lo)/W;
            require(cell<gamma);
            longest=std::max(longest,p-prev-1);
            if(cell>=next_cell){aligned=std::max(aligned,cell-next_cell);next_cell=cell+1;}
            prev=p;
        }
        longest=std::max(longest,hi-prev);
        aligned=std::max(aligned,gamma-next_cell);
        U all=std::max(aligned,longest/W),count=it-begin;
        require((aligned==gamma)==(count==0) && (all==gamma)==(count==0));
        cumulative_aligned=std::max(cumulative_aligned,aligned);cumulative_any=std::max(cumulative_any,all);
        out<<n<<" "<<gamma<<" "<<count<<" "<<aligned<<" "<<all<<" "<<cumulative_aligned<<" "<<cumulative_any<<"\n";
    }
    require(bool(out));
}
int main(int argc,char**argv){
    require(argc==3);
    int fd=open(argv[1],O_RDONLY);require(fd>=0);
    struct stat st;require(fstat(fd,&st)==0 && st.st_size>0 && st.st_size%8==0);
    auto map=mmap(nullptr,st.st_size,PROT_READ,MAP_PRIVATE,fd,0);require(map!=MAP_FAILED);
    ps=(const U*)map;stop=ps+st.st_size/8;
    require(*ps==2 && stop[-1]>=1000000000 && stop[-1]<=1000014128);
    fixed<6,30>();fixed<6,210>();fixed<30,210>();fixed<30,720>();
    fixed<210,2310>();fixed<6,36>();fixed<30,900>();
    shell<6>(argv[2]);shell<30>(argv[2]);shell<210>(argv[2]);
    munmap(map,st.st_size);close(fd);
}
