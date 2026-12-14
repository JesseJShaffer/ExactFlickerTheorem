"""Recompile and replay the six-frame experiment and an independent small oracle."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
import json
from math import isqrt
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
A = 9699690
BASE = 42 * A
COLUMNS = ['carrier','lower_PA','upper_PA','PC','CC','PA_PA','head19','N_y','H','W','S_unbal','single_powered','S_bal','R_rep','T_tri']
NATIVE = [
 [7218114,3385138,174,102350,8417,383716,4757994,101836653,11269773,10436012,7931454,83469187,3338319],
 [1647205,770443,136,23504,1802,87837,1084702,101836654,11269774,10436013,10506291,80894350,763483],
 [1647166,770197,0,23398,1851,85597,1077486,101836654,11269774,10436012,10503651,80896991,766123],
 [3294692,1539713,87,47260,3676,166709,2141799,101836655,11269774,10436012,9732527,81668116,1537247],
 [1730851,811528,108,24597,1964,91915,1140503,101836655,11269774,10436012,10469035,80931608,800739],
 [2196202,1027899,4,31266,2545,114652,1439481,101836656,11269774,10436012,10249938,81150706,1019836]]
FKEYS = ['N_y','S_unbal','single_powered','S_bal','R_rep','T_tri','H']+COLUMNS[:6]
GROUP = {0:'E00/E06', 6:'E00/E06', 4:'E04/E10', 10:'E04/E10', 2:'E02/E08', 8:'E02/E08'}

def read_rows(raw):
    rows, joins, matrices, samples = {}, {}, {}, {}
    for line in raw.splitlines():
        kind, *nums = line.split()
        vals=list(map(int,nums))
        if kind=='B':
            base,anchor,z,y,last_prime=vals
            assert anchor==A and isqrt(base+10)<=z
            continue
        t,i,l,*v=vals
        key=(t,i,l)
        if kind=='F':
            row=dict(zip(COLUMNS,v,strict=True))
            assert sum(v[9:])==row['N_y'] and row['W']==row['PA_PA']
            assert row['H']==sum(v[10:12])+2*sum(v[12:14])+3*v[14]
            assert v[3]+v[5]==v[1] and v[5]+v[0]==v[1]+v[2]+v[4]
            rows[key]=row
        elif kind=='J':
            assert v[4]==0
            joins[key]=v
        elif kind=='M':
            u,g,n=v
            matrices.setdefault(key,Counter())[u,g]+=n
        elif kind=='S':
            a,u,p,t1,r1,k1,s1,t2,r2,k2=v
            assert a+u==base+2*i and a==t1*A+r1==p*k1+s1
            assert u==t2*A+r2==p*k2
            samples[key]=v+[0]
        else:
            raise ValueError(kind)
    for k,row in rows.items():
        assert row['S_unbal']==sum(matrices.get(k,{}).values())
    return (base,z,y,last_prime),rows,joins,matrices,samples

def ratio(n,d):
    return str(Q(n,d)) if d else None

def stats(j):
    cc,cp,pc,pp=j[:4]
    n=cc+cp+pc+pp
    out={'shared':n,'cross_CC_CP_PC_PP':[cc,cp,pc,pp], 'same_owner_hits':j[4],
         'old_pool_only':j[5],'new_pool_only':j[6],
         'both_composite_rate':ratio(cc,n),'at_least_one_PA_PA_rate':ratio(n-cc,n)}
    if n:
        x=Q(pc+pp,n); y=Q(cp+pp,n)
        vx=x*(1-x); vy=y*(1-y); cov=Q(pp,n)-x*y
        out.update({k:str(v) for k,v in {
            'old_PA_PA_rate':x,'new_PA_PA_rate':y,'covariance':cov,
            'iid_marginals_both_composite':(1-x)*(1-y),
            'var_difference':vx+vy-2*cov,
            'var_pair_average':(vx+vy+2*cov)/4,
            'variance_gain_pair_average_vs_mean_single_variance':Q(1,2)-cov/(vx+vy),
            'variance_gain_pair_average_vs_independent_pair_average':-2*cov/(vx+vy),
            'old_indicator_linear_prediction_R2_for_new':cov*cov/(vx*vy)}.items()})
    return out

def accumulate(vectors):
    return [sum(z) for z in zip(*vectors,strict=True)]

def matrix_rows(c):
    return [[u,g,n] for (u,g),n in sorted(c.items())]

def top3(c,y,z):
    return [{'LPF_lo_excl':y<<u,'LPF_hi_incl':y<<(u+1),
             'GPF_lo_excl':z<<g,'GPF_hi_incl':z<<(g+1),'count':n}
            for (u,g),n in sorted(c.items(),key=lambda e:(-e[1],e[0]))[:3]]

def build(parsed):
    (base,z,y,lastprime),rows,joins,matrices,samples=parsed
    output={'carrier':'odd prime a, floor(sqrt(E)) < a <= floor(E/2); all prime divisors of E-a > y',
            'base':base,'A':A,'z':z,'y':y,'prime_bank_max':z,'largest_generator':lastprime,
            'matrix_index':'(y*2^i,y*2^(i+1)] x (z*2^j,z*2^(j+1)], sparse [i,j,count], absent=0',
            'tile_axis':'t=floor(a/A), nominal [t*A,(t+1)*A); clipped to the native carrier',
            'chiral_signs':'keys +,- refer to a=1,3 mod4 respectively. Upper sign retained in chi4_upper for each frame.',
            'columns':COLUMNS,'frames':[],'transitions':[]}
    pooled=Counter()
    for i in range(6):
        E=base+2*i
        keys=sorted(k for k in rows if k[1]==i)
        totals=Counter()
        for k in keys:totals.update(rows[k])
        assert [totals[k] for k in FKEYS]==NATIVE[i]
        frame={'E':E,'mod12_pair':GROUP[E%12], 'chi4_upper':{'+':1 if (E-1)%4==1 else -1,'-':1 if (E-3)%4==1 else -1},
               'totals':totals,'S_unbal_over_Ny':ratio(totals['S_unbal'],totals['N_y']),
               'S_unbal_over_distinct_misses':ratio(totals['S_unbal'],totals['N_y']-totals['W']),
               'below_log2_via_two_thirds':3*totals['S_unbal']<2*totals['N_y'],'tiles':[]}
        m=Counter()
        for k in keys:m.update(matrices.get(k,{}))
        frame['matrix']=matrix_rows(m);frame['top3']=top3(m,y,z)
        pooled.update(m)
        for t in sorted(set(k[0] for k in keys)):
            lo=max(t*A,z+1);hi=min((t+1)*A-1,E//2)
            # The shared max-window scan may emit an empty terminal row for an earlier frame.
            if lo>hi:continue
            tile={'wave':t,'lo':lo,'hi':hi,'complete':lo==t*A and hi==(t+1)*A-1}
            for lane,name in enumerate(['+','-']):
                key=(t,i,lane)
                tile[name]={'counts':[rows[key][c] for c in COLUMNS],
                            'matrix':matrix_rows(matrices.get(key,{}))}
                if key in samples:tile[name]['first_S_address']=samples[key]
            frame['tiles'].append(tile)
        frame['chiral_W']=[sum(rows[k]['W'] for k in keys if k[2]==l) for l in range(2)]
        frame['chiral_S']=[sum(rows[k]['S_unbal'] for k in keys if k[2]==l) for l in range(2)]
        output['frames'].append(frame)
    output['pooled_matrix']=matrix_rows(pooled);output['pooled_top3']=top3(pooled,y,z)
    for i in range(5):
        keys=sorted(k for k in joins if k[1]==i)
        j=accumulate([joins[k][:7] for k in keys])
        entry={'E':base+2*i,**stats(j)}
        assert j[5]+entry['shared']==output['frames'][i]['totals']['N_y']
        assert j[6]+entry['shared']==output['frames'][i+1]['totals']['N_y']
        if entry['shared']==0:entry['reason']='opposite nonzero lower residues forced modulo 3'
        entry['tile_cross_CC_CP_PC_PP']=[[t,joins[t,i,0][:4],joins[t,i,1][:4]] for t in sorted(set(k[0] for k in keys))]
        entry['chiral']={name:stats(accumulate([joins[k][:7] for k in keys if k[2]==l])) for l,name in enumerate(['+','-'])}
        # This alternative observation unit is an aligned complete lower-arm tile.
        # It accounts for changes in marginal pools, including disjoint-rail steps.
        left={t['wave']:t for t in output['frames'][i]['tiles'] if t['complete']}
        right={t['wave']:t for t in output['frames'][i+1]['tiles'] if t['complete']}
        assert len(left)==20 and left.keys()==right.keys()
        def tile_prob(tab,t):
            w=sum(tab[t][lane]['counts'][9] for lane in ('+','-'))
            n=sum(tab[t][lane]['counts'][7] for lane in ('+','-'))
            return Q(w,n)
        x=[tile_prob(left,t) for t in left]; yv=[tile_prob(right,t) for t in left]
        q=len(x);mx=sum(x)/q;my=sum(yv)/q
        vx=sum((a-mx)**2 for a in x)/q;vy=sum((b-my)**2 for b in yv)/q
        c=sum((a-mx)*(b-my) for a,b in zip(x,yv))/q
        entry['complete_tile_PA_PA_over_Ny_rate_change']={
            'number_equal_weight_tiles':q,'old_mean':str(mx),'new_mean':str(my),
            'covariance':str(c),'variance_of_difference':str(vx+vy-2*c),
            'gain_vs_independent_difference':str(2*c/(vx+vy))}
        # Remove an affine spatial trend separately in each frame, using the same
        # physical tile coordinate and exact least squares; sensitivity only.
        center=Q(sum(left),q)
        offsets=[Q(t)-center for t in left]
        norm=sum(d*d for d in offsets)
        slope_x=sum((a-mx)*d for a,d in zip(x,offsets))/norm
        slope_y=sum((b-my)*d for b,d in zip(yv,offsets))/norm
        rx=[a-mx-slope_x*d for a,d in zip(x,offsets)]
        ry=[b-my-slope_y*d for b,d in zip(yv,offsets)]
        trend_gain=2*sum(a*b for a,b in zip(rx,ry))/(sum(a*a for a in rx)+sum(b*b for b in ry))
        entry['complete_tile_PA_PA_over_Ny_rate_change']['gain_after_per_frame_affine_detrending']=str(trend_gain)
        entry['example_CC_a_u0_p0_u1_p1']=next((joins[k][7:12] for k in keys if joins[k][7]),None)
        exit_w,entry_w=accumulate([joins[k][12:14] for k in keys])
        delta=output['frames'][i+1]['totals']['W']-output['frames'][i]['totals']['W']
        assert delta==j[1]-j[2]+entry_w-exit_w
        entry['ratchet']={'released':j[1],'blocked':j[2],'witness_entry':entry_w,
                          'witness_exit':exit_w,'delta_W':delta}
        output['transitions'].append(entry)
    return output

@lru_cache(None)
def trial(n):
    d=3; f=[]; rem=n
    while d*d<=rem:
        if rem%d==0:
            power=0
            while rem%d==0:
                rem//=d;power+=1
            f.append((d,power))
        d+=2
    if rem>1:f.append((rem,1))
    return f

def oracle(parsed):
    (base,z,y,_),rows,joins,matrices,_=parsed
    o={};md={};marg={}
    assert base==140000
    for a in range((z+1)|1,(base+10)//2+1,2):
        low=(trial(a)==[(a,1)])
        before=None
        for i in range(6):
            E=base+2*i; u=E-a; k=(0,i,int(a%4==3))
            f=trial(u);up=f==[(u,1)]; clear=f[0][0]>y
            v=low and clear and a<=E//2
            row=o.setdefault(k,[0]*len(COLUMNS))
            if a<=E//2:
                for x,val in enumerate([1,low,up,low and not up,not low and not up,low and up,low and f[0][0]>19,v]):row[x]+=val
                if v:
                    hits=[(p,e) for p,e in f if p<=z]
                    w=any(e>1 for p,e in hits)
                    cnt=len(hits);row[8]+=cnt
                    kind=0 if cnt==0 else 1+w if cnt==1 else 3+w if cnt==2 else 5
                    row[9+kind]+=1
                    if kind==1:
                        def idx(n,s):
                            j=0
                            while n>2*s:s+=s;j+=1
                            return j
                        md.setdefault(k,Counter())[idx(f[0][0],y),idx(f[-1][0],z)]+=1
            if before is not None:
                prev,prev_up=before
                c=marg.setdefault((0,i-1,k[2]),[0]*9)
                if prev and v:c[2*prev_up+up]+=1
                c[5]+=prev and not v;c[6]+=v and not prev
                c[7]+=prev and not v and prev_up;c[8]+=v and not prev and up
            before=v,up
    assert all(list(r.values())==o[k] and matrices.get(k,{})==md.get(k,{}) for k,r in rows.items())
    assert all(v[:7]+v[12:14]==marg[k] for k,v in joins.items())
    return 'all six OMC, rough species, dyadic matrices, five adjacent joins and both chiral lanes match independent trial factorization at E=140000+2i'

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output',type=Path,default=HERE/'receipt.json');args=ap.parse_args()
    with TemporaryDirectory() as td:
        exe=str(Path(td)/'wave')
        subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra','-Werror',str(HERE/'wave.cpp'),'-o',exe],check=True)
        def run(base):
            return read_rows(subprocess.check_output([exe,str(base)],text=True))
        test=oracle(run(140000))
        output=build(run(BASE))
    output['address_fields']=['a','u','owner','t_a','r_a','quot_a','rem_a','t_u','r_u','quot_u','rem_u']
    output['small_oracle']=test
    output['full_regression']='Every complete carrier six-count OMC, N_y, H, and all six native species totals match v6 independent implementation'
    args.output.write_text(json.dumps(output,separators=(',',':'))+'\n')
    for p in output['transitions']: print(p['E'],p['shared'],p['cross_CC_CP_PC_PP'],p.get('covariance'))

if __name__=='__main__':main()
