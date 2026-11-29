#include "../Codex_GapPlacement_Batch20/shell.cpp"
extern "C" void cap(U s,U z,U c,U* rows){
    sources(s);Wide x=Wide(s)*s+1;const U width=1155;
    std::vector<bool> head(width,true);std::vector<U> trial;
    U p=1;
    for(auto dg:steps){
        p+=2*dg;
        if(Wide(p)*p>(x+2*width)/(z+1))break;
        if(p<=z){for(U i=first_hit(x,p);i<width;i+=p)head[i]=false;}
        else trial.push_back(p);
    }
    p=1;
    for(auto dg:steps){
        p+=2*dg;if(p<=z)continue;
        for(U i=first_hit(x,p);i<width;i+=p)if(head[i]){
            Wide n=x+2*i;U u=n/p;assert(Wide(p)*u==n && p<=u);
            for(U A:{210,840,2310,4620,30030,60060})assert(A*(n/A)+n%A==Wide(p)*u);
            U ch=2*(p%4==3)+(u%4==3),cell=((U(x%30)+2*i)/30)*2+i%2;
            U* row=rows+cell*24;
            // Commit the partial offer before calculating the full cofactor factorization.
            bool eligible=true;
            for(U l:trial){
                if(l>=p || l>2*z || l>u/l)break;
                if(u%l==0){eligible=false;break;}
            }
            if(eligible)row[4*(p>c)+ch]++;
            U lpf=u;
            for(U l:trial){
                if(l>u/l)break;
                if(u%l==0){lpf=l;break;}
            }
            // z-clear and n<(z+1)^4 imply that u has at most two prime factors.
            U greatest=lpf==u?u:u/lpf;
            if(lpf<p)continue;
            assert(p<=greatest);
            row[8+4*(p>c)+ch]++;
            if(u%p==0 || (lpf!=u && lpf==greatest))row[16+ch]++;
            if(p==u)row[20+ch]++;
        }
    }
}

