#include <algorithm>
#include <cstdint>
#include <vector>
using I=int64_t;using B=uint8_t;using U=uint32_t;
static const I widths[]={720,840,2310,5040};
extern "C" void wave_solo(I start,I n,const B* live,I* out){
    std::vector<U> pref(n+1);
    for(I k=0;k<n;++k)pref[k+1]=pref[k]+live[k];
    for(int j=0;j<4;++j){
        I w=widths[j],*r=out+7*j;
        for(I t=0;t+w<=2*n;t+=w){
            I a=start+t;if(a<w)continue;
            I count=pref[(t+w)/2]-pref[t/2];
            if(a+w<=w*w){if(r[0]<0||count<r[0]){r[0]=count;r[1]=a;}++r[2];}
            if(r[3]<0||count<r[3]){r[3]=count;r[4]=a;}
            r[5]+=!count;++r[6];
        }
    }
}
extern "C" void wave_pairs(I left,I right,const B* l,const B* r,I width,const I* geometry,I n,I* out){
    for(I j=0;j<n;++j){
        const I E=geometry[2*j],lo=geometry[2*j+1],hi=lo+width;
        I a=lo|1,k=(a-left)/2,t=(E-a-right)/2;
        I* o=out+7*j;
        for(;a<hi;a+=2,++k,--t){
            I x=l[k],y=r[t];++o[0];o[1]+=x;o[2]+=y;o[5]+=x&y;
            if(x&y)o[6]+=(a%4==1)?1:-1;
        }
        o[3]=o[1]-o[5];o[4]=o[0]-o[1]-o[2]+o[5];
    }
}

