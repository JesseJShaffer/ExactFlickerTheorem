#include <algorithm>
#include <cstdint>
#include <vector>
using I=int64_t;using U=uint32_t;using B=uint8_t;
static constexpr I widths[]={6,24,30,120,210,720};
extern "C" void native_segment(I low,I n,const U* p,I np,B* live){
    std::fill(live,live+n,1);
    if(low==1)live[0]=0;
    for(I j=1;j<np;++j){
        I q=p[j],v=q*q;if(v>low+2*(n-1))break;
        I t=(q-low%q)%q;if(t&1)t+=q;
        I i=std::max(t,v-low)/2;
        for(;i<n;i+=q)live[i]=0;
    }
}
// Blocks are multiples of lcm(widths). Keep the prefix and earliest hit in each chart.
// Values per width are first empty start, prefix minimum, first prefix minimizer,
// first unaligned gap endpoints, minimum after the prefix, and number of tested tiles.
extern "C" void solo(I at,I n,const B* live,I* out,I* previous){
    std::vector<U> pref(n/3+1);
    for(I j=0;j<n;j+=3){
        pref[j/3+1]=pref[j/3]+live[j]+live[j+1]+live[j+2];
        for(I t=j;t<j+3;++t)if(live[t]){
            I current=at+2*t+1;
            for(int w=0;w<6;++w)if(out[8*w+3]<0 && *previous>=2 && current-*previous>=widths[w]){
                out[8*w+3]=*previous;out[8*w+4]=current;
            }
            *previous=current;
        }
    }
    for(int w=0;w<6;++w){
        I W=widths[w],d=W/6;I* r=out+8*w;
        for(I j=0;j+d<=n/3;j+=d){
            I lo=at+6*j;if(lo<W)continue;I ct=pref[j+d]-pref[j];
            ++r[6];
            if(!ct && r[0]<0)r[0]=lo;
            if(lo<W*W && (r[1]<0 || ct<r[1])){r[1]=ct;r[2]=lo;}
            if(lo>=W*W && (r[5]<0 || ct<r[5]))r[5]=ct;
            if(lo>=30000000 && !ct && r[7]<0)r[7]=lo;
        }
    }
}
// Each target contributes exact head and pair counts on complete tiles inside
// both physical slivers. Reflected odd intervals have the same phase if E % W == 0.
extern "C" void bilateral(const B* odd,I lowE,I highE,I* summary,I* data){
    std::vector<U> accum(highE/2+1),lower(highE/2+1);
    for(I t=0;t<highE/2;++t)lower[t+1]=lower[t]+odd[t];
    for(I E=lowE;E<=highE;E+=2){
        // Previous completed reset H, with A.7 endpoint H+Delta included.
        const I delta=24,H=((E-2)/delta)*delta;
        const I ext=H>=14400?60:H>=576?12:0;
        I lowerE[]={std::max<I>((H+3)/4,E-(3*H)/4),delta};
        I upperE[]={std::min<I>((3*H)/4,E-(H+3)/4)+1,ext-delta};
        if(ext<=2*delta)upperE[1]=0;
        // In the Extremis strict overlap, b is in [H-ext+delta,H-delta).
        lowerE[1]=std::max(lowerE[1],E-(H-delta)+1);
        upperE[1]=std::min(upperE[1],E-(H-ext+delta)+1);
        if(upperE[0]>E-2)upperE[0]=E-2;
        I maxA=std::max(upperE[0],upperE[1]);
        accum[0]=0;
        for(I a=1,j=0;a<maxA;a+=2,++j)accum[j+1]=accum[j]+(odd[j]&odd[(E-a)/2]);
        for(int c=0;c<2;++c)for(int w=0;w<6;++w){
            const I W=widths[w],a0=((lowerE[c]+W-1)/W)*W,a1=(upperE[c]/W)*W;
            if(a1<=a0)continue;
            I *r=summary+32*(c*6+w);
            I *v=data+((E-lowE)/2*12+c*6+w)*4;
            for(I a=a0;a<a1;a+=W){
                const I ct=accum[(a+W)/2]-accum[a/2],pl=lower[(a+W)/2]-lower[a/2];
                const I pu=lower[(E-a)/2]-lower[(E-a-W)/2];
                if(r[0]<0)r[0]=E;
                ++r[1];v[0]++;if(!ct){++r[2];v[1]++;}
                if(r[3]<0 || ct<r[3])r[3]=ct;
                if(!ct && r[4]<0){r[4]=E;r[5]=a;r[6]=pl;r[7]=pu;}
                if(E%W==0){
                    ++r[8];v[2]++;
                    if(!ct){
                        ++r[9];v[3]++;
                        if(r[10]<0){r[10]=E;r[11]=a;r[12]=pl;r[13]=pu;}
                    }
                    if(r[14]<0 || ct<r[14])r[14]=ct;
                }
            }
            if(v[1]==0)r[15]=E;
            if(v[3]==0&&v[2])r[16]=E;
        }
    }
}


// Search both-aligned targets in increasing order, stopping at the first
// obstruction. Widths and clips are frozen independently of the prime mask.
extern "C" void strict_first(const B* odd,I from,I to,I width,I carrier,I* out){
    I w=width;
    for(I E=((from+w-1)/w)*w;E<=to;E+=w){
        const I H=(E-2)/24*24;
        I lo,hi;
        if(carrier==0){
            lo=std::max<I>((H+3)/4,E-(3*H)/4);
            hi=std::min<I>((3*H)/4,E-(H+3)/4)+1;
            hi=std::min(hi,E-2);
        }else{
            I A=1;for(I a=2;A*a<=H/(A*a);++a)A*=a;
            const I ext=A/2;
            if(ext<=48)continue;
            lo=E-H+25;hi=std::min(ext-24,E-H+ext-23);
        }
        for(I a=((lo+w-1)/w)*w;a+w<=hi;a+=w){
            ++out[2];
            bool present=false;
            for(I x=a+1;x<a+w&&!present;x+=2)present=odd[x/2]&&odd[(E-x)/2];
            if(!present){out[0]=E;out[1]=a;return;}
        }
    }
}
