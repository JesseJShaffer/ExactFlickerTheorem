#include "sources22.hpp"
#include <cstdlib>
// Gap stream has no limits on individual gaps (255 is an escape to two additional bytes).
int main(int argc,char**argv){
 if(argc!=2)return 1;
 U last=1,total=0;
 odd_sources(strtoull(argv[1],nullptr,10),[&](U p){unsigned gap=(p-last)/2;last=p;++total;
   if(gap>=255){putchar(255);putchar(gap%256);putchar(gap/256);assert(gap<65536);}
   else putchar(gap);
 });
 return ferror(stdout)?2:0;
}
