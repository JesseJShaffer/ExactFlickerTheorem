// Dynamic native square-onset clock; emits a complete prime prefix.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <vector>
int main(int argc,char**argv){
 if(argc!=2)return 2;
 uint64_t U=std::stoull(argv[1]);
 if(U>std::numeric_limits<uint32_t>::max()-1ULL)return 3;
 // Storage follows the requested horizon. No fixed prime-bank ceiling.
 std::vector<bool> hit(U+1,false);
 for(uint64_t p=2;p<=U/p;++p)if(!hit[p]){
   for(uint64_t n=p*p;n<=U;n+=p)hit[n]=true;
 }
 for(uint64_t p=2;p<=U;++p)if(!hit[p]){
   uint32_t x=static_cast<uint32_t>(p);
   char b[4]={char(x&255U),char((x>>8)&255U),char((x>>16)&255U),char((x>>24)&255U)};
   std::cout.write(b,4);
 }
 return std::cout?0:4;
}
