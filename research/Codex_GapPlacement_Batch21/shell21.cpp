// Reuse the historical segmented prime-source generator; never call its destination census.
#include "../Codex_GapPlacement_Batch20/shell.cpp"
extern "C" void marginal(U s,U z,U c,U width,U* cells){
    sources(s);
    Wide origin=Wide(s)*s+1;
    std::vector<bool> head(width,true);
    U p=1;
    for(auto dg:steps){
        p+=2*dg;
        if(p>z)break;
        for(U i=first_hit(origin,p);i<width;i+=p)head[i]=false;
    }
    auto cell=[&](U i)->U*{
        return cells+(((U(origin%30)+2*i)/30)*2+i%2)*9;
    };
    for(U i=0;i<width;++i)if(head[i])cell(i)[0]++;
    p=1;
    for(auto dg:steps){
        p+=2*dg;
        if(p<=z)continue;
        for(U i=first_hit(origin,p);i<width;i+=p){
            if(!head[i])continue;
            Wide address=origin+2*i;
            Wide u=address/p;
            assert(u*p==address && u>=p);
            U ch=2*(p%4==3)+unsigned(u%4==3);
            cell(i)[1+4*(p>c)+ch]++;
        }
    }
}

