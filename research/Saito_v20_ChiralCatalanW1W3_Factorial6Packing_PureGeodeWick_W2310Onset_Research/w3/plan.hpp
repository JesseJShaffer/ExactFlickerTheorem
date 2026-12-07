// Adapted from the v19 prospective K=9 recursion.
struct SeedPlan {
    struct Step {int own_idx=0, offset=0, length=0, sign=0;};
    struct Pair {int left,right;};
    int K;bool wheel_one;
    std::vector<Step> steps{{}};
    std::vector<Pair> choices;
    std::vector<int> leaves; // sign encoded by plus or minus seed multiplier
    std::unordered_map<int,int> memo;
    std::vector<long long> mult;
    long long limit;
    int answer=0;
    SeedPlan(const std::vector<int>& source,long long y,int mask,int s,bool unit):K(9),wheel_one(unit),mult(1<<9,1),limit(y){
        for(int t=1;t<(1<<9);t++)mult[t]=mult[t&(t-1)]*source[__builtin_ctz(t)];
        answer=make(0,mask,s);
        memo.clear();memo.rehash(0);mult.clear();
    }
    int make(int used,int mask,int sign){
        while(mask && mult[used|(1<<(31-__builtin_clz(unsigned(mask))))]>limit){
            if(sign>0)return 0;
            mask^=1<<(31-__builtin_clz(unsigned(mask)));
        }
        int key=((used<<9)|mask)*2+(sign>0);
        auto old=memo.find(key);if(old!=memo.end())return old->second;
        Step step;step.sign=sign;
        if(!mask){step.own_idx=leaves.size();leaves.push_back(sign*int(mult[used]));}
        else {
            std::array<Pair,9> next;
            bool complete=wheel_one && mult[used|mask]<=limit;
            int alternatives=complete?(mask&-mask):mask;if(complete)step.sign=1;
            for(int t=alternatives;t;t&=t-1){int bit=t&-t,rem=mask^bit;
                int a=make(used,rem,sign),b=make(used|bit,rem,-sign);
                bool dup=false;for(int j=0;j<step.length;j++)if(next[j].left==a&&next[j].right==b)dup=true;
                if(!dup)next[step.length++]={a,b};
            }
            if(step.length==1 && next[0].right==0){memo[key]=next[0].left;return next[0].left;}
            step.offset=choices.size();for(int j=0;j<step.length;j++)choices.push_back(next[j]);
        }
        int id=steps.size();steps.push_back(step);memo[key]=id;return id;
    }
    template<class I,class Price> Row evaluate(int d,Price price){
        using Vec=std::array<I,3>;
        static std::vector<Vec> values;
        if(answer==0)return {};
        if(steps[answer].length==0)return price(d,steps[answer].sign);
        if(values.size()<steps.size())values.resize(steps.size());
        for(int i=1;i<(int)steps.size();i++){
            auto &t=steps[i];auto &v=values[i];
            if(t.length==0){
                int s=leaves[t.own_idx];auto a=price(d*std::abs(s),s<0?-1:1);
                for(int k=0;k<3;k++)v[k]=static_cast<I>(a[k]);
                continue;
            }
            // The first option initializes the max, eliminating synthetic infinities.
            int begin=t.offset,end=t.offset+t.length;
            if(t.sign>0){
                const auto &l=values[choices[begin].left],&r=values[choices[begin].right];
                for(int k=0;k<3;k++)v[k]=l[k]+r[k];
                for(int j=begin+1;j<end;j++){
                    const auto &a=values[choices[j].left],&b=values[choices[j].right];
                    for(int k=0;k<3;k++)v[k]=std::max(v[k],a[k]+b[k]);
                }
            }else{
                const auto &l=values[choices[begin].left],&r=values[choices[begin].right];
                for(int k=0;k<3;k++)v[k]=l[k]+std::max(I(0),r[k]);
                for(int j=begin+1;j<end;j++){
                    const auto &a=values[choices[j].left],&b=values[choices[j].right];
                    for(int k=0;k<3;k++)v[k]=std::max(v[k],a[k]+std::max(I(0),b[k]));
                }
            }
        }
        const auto &z=values[answer];return {z[0],z[1],z[2]};
    }
};

