// Mark physical odd sheets in source order, stopping at each address's exact square root.
#include "sources.hpp"
#include <fstream>
#include <string>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
struct Sheet { W lo; U count,cut; std::vector<U> owner; };
static W parse(const std::string &str){W n=0;for(char c:str){assert(c>='0'&&c<='9');n=n*10+c-'0';}return n;}
int main(int argc,char**argv){
 if(argc!=4)return 1;
 std::ifstream input(argv[1]);std::vector<Sheet> sheets;std::string text;U count,cut,maxcut=0;
 while(input>>text>>count>>cut){
   W a=parse(text),last=a+2*(count-1);assert(a%2==1&&W(cut)*cut<=last&&W(cut+1)*(cut+1)>last);
   sheets.push_back({a,count,cut,std::vector<U>(count)});maxcut=std::max(maxcut,cut);
 }
 int fd=open(argv[2],O_RDONLY);struct stat st;assert(fd>=0&&fstat(fd,&st)==0);
 auto gaps=(const unsigned char*)mmap(nullptr,st.st_size,PROT_READ,MAP_PRIVATE,fd,0);assert(gaps!=MAP_FAILED);
 U p=1;
 for(U i=0;i<U(st.st_size);){
    unsigned gap=gaps[i++];if(gap==255){gap=gaps[i]+256u*gaps[i+1];i+=2;}
    p+=2*gap;if(p>maxcut)break;
    for(auto& s:sheets)if(p<=s.cut){
       U k=first_odd(s.lo,p);
       for(;k<s.count;k+=p)if(!s.owner[k] && W(p)*p<=s.lo+2*k)s.owner[k]=p;
    }
 }
 assert(p>maxcut);std::ofstream out(argv[3],std::ios::binary);
 for(const auto& s:sheets)out.write((const char*)s.owner.data(),s.count*sizeof(U));
 assert(out.good());munmap((void*)gaps,st.st_size);close(fd);
}
