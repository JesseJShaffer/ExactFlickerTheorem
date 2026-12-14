// One four-bit counter per admissible physical address, sixteen per uint64_t.
// Each distinct sieving prime dividing an address increments it once.
#pragma once
struct NibbleStats {
    I slots=0, zero=0, multiple=0, checks=0;
    void merge(const NibbleStats& b){
        slots+=b.slots;zero+=b.zero;multiple+=b.multiple;checks+=b.checks;
    }
};
std::vector<int> primeCountsNibble(int low,int high,NibbleStats& stats){
    const I left=I(low)*low,top=I(high+1)*(high+1)-1;
    const I base=left/30,blocks=top/30-base+1,count=8*blocks;
    std::vector<U> packed((count+15)/16);
    // Prove before marking that increments cannot carry into another field.
    I smallestProduct=1;int maxDistinct=0;
    for(int p:primes)if(p>=7){
        if(smallestProduct>(30*(base+blocks)-1)/p)break;
        smallestProduct*=p;++maxDistinct;
    }
    if(maxDistinct>15)throw std::range_error("nibble capacity");
    std::array<int,30> inverse{};
    for(int a:residues)for(int b:residues)if(a*b%30==1)inverse[a]=b;
    for(int p:primes){
        if(I(p)*p>top)break;
        if(p<7)continue;
        const I first=std::max(I(p),(30*base+p-1)/p);
        // Solve the congruence p*t == r (mod 30) for each output residue r.
        // Two interlaced progressions give a constant nibble lane in each word.
        for(int lane=0;lane<8;lane++){
            int r=residues[lane],tResidue=r*inverse[p%30]%30;
            I t=first+(30+tResidue-first%30)%30;
            I slot=8*(I(p)*t/30-base)+lane;
            for(int parity=0;parity<2;parity++){
                I start=slot+I(parity)*8*p;
                if(start>=count)continue;
                int field=start%16;U unit=U(1)<<(4*field);
                I lastWord=(count-1-field)/16;
                for(I j=start/16;j<=lastWord;j+=p)packed[j]+=unit;
            }
        }
    }
    constexpr U ones=0x1111111111111111ULL;
    const int checkedShells[]={32,64,128,2048,4096,8192,112707,145000,150000,200000,262144};
    std::vector<int> answer;
    for(int n=low;n<=high;n++){
        I a=rank30(I(n)*n)-8*base,b=rank30(I(n+1)*(n+1)-1)-8*base;
        if(std::binary_search(std::begin(checkedShells),std::end(checkedShells),n)){
            // Test spread-out fields against direct integer divisibility.
            I stride=std::max(I(1),(b-a)/11);
            for(I i=a;i<b;i+=stride){
                I m=(base+i/8)*30+residues[i%8];int actual=0;
                for(int p:primes){
                    if(I(p)*p>m)break;
                    if(p>=7&&m%p==0)++actual;
                }
                if(int((packed[i/16]>>(4*(i%16)))&15)!=actual)
                    throw std::logic_error("packed factor count");
                ++stats.checks;
            }
        }
        int zeros=0,more=0;stats.slots+=b-a;
        while(a<b){
            int offset=a%16,width=std::min(I(16-offset),b-a);
            U word=packed[a/16]>>(4*offset);
            U mask=width==16?ones:(ones&((U(1)<<(4*width))-1));
            U higher=(word>>1)|(word>>2)|(word>>3);
            zeros+=width-__builtin_popcountll((word|higher)&mask);
            more+=__builtin_popcountll(higher&mask);
            a+=width;
        }
        stats.zero+=zeros;stats.multiple+=more;answer.push_back(zeros);
    }
    return answer;
}
