"""Full bilateral weighted census and conditional square-onset CRT discrepancies."""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import subprocess

HERE = Path(__file__).resolve().parent
WINDOWS = ['W0','W1'] + [f'{name}_{ratio}' for name in ('FT1','FT2') for ratio in ('1/4','1/3','1/2','2/3')]
CAPS = (128,512,2048,4096)

def coefficients(i,j):
    sign=(-1)**(i+j)
    return (
        9*sign*(i+j<=5)-int((i,j)==(2,2))+3*int((i,j) in ((2,3),(3,2))),
        16*sign*(i+j<=7)-int((i,j)==(3,3))+4*int((i,j) in ((3,4),(4,3))))

def omc(row):
    window,lower,upper,miss,both_comp,witness=row
    assert lower==miss+witness and witness==lower+upper-window+both_comp
    return row

def finish(frame):
    strict,seed=frame.pop('channels')
    totals=[]
    for k,name in enumerate(WINDOWS):
        channels={}
        for policy,with_seed in (('strict',False),('retained',True)):
            values=[strict[i][k]+(seed[i][k] if with_seed else 0) for i in range(4)]
            total,truth,p5,p7=values
            assert p5<=9*truth and p7<=16*truth
            channels[policy]={'mass':total,'witness_mass':truth,'P5_numerator':p5,'P7_numerator':p7}
        totals.append({'window':name,**channels})
    frame['windows']=totals
    frame['retained_OMC6']=omc([x+y for x,y in zip(frame['strict_OMC6'],frame['seed_OMC6'])])
    assert [sum(x[i] for x in frame['pronic_chiral_OMC6']) for i in range(6)]==frame['strict_OMC6']
    frame['cutoffs']=[]
    records=frame.pop('cells')
    for cutoff in CAPS:
        sums=[[[Fraction() for _ in (0,1)] for _ in WINDOWS] for _ in (5,7)]
        used=0
        for left,right,i,j,period,actual,base in records:
            if left*right>cutoff:continue
            used+=1
            for k in range(len(WINDOWS)):
                discrepancy=Fraction(actual[k]*period-base[k],period)
                for h,c in enumerate(coefficients(i,j)):
                    sums[h][k][0]+=c*discrepancy
                    sums[h][k][1]+=abs(c*discrepancy)
        rows=[]
        for h,degree in enumerate((5,7)):
            normal=(9,16)[h]
            ratios=[]
            for k,name in enumerate(WINDOWS):
                signed,magnitude=sums[h][k]
                divisor=normal*strict[0][k]
                ratios.append({'window':name,'signed_per_unit_mass':str(signed/divisor),
                               'l1_per_unit_mass':str(magnitude/divisor)})
            rows.append({'degree':degree,'windows':ratios})
        frame['cutoffs'].append({'Q':cutoff,'compatible_active_marked_pairs':used,'degree_rows':rows})
    onset=[]
    for degree,subset,normal in ((5,2,9),(7,3,16)):
        rows=[x for x in frame.pop('marks'+str(subset))]
        term_rows=[]
        assert len(rows)==(6 if subset==2 else 20)
        for k,name in enumerate(WINDOWS):
            errors=[Fraction(actual[k]*period-base[k],period) for _,_,period,actual,base in rows]
            term_rows.append({'window':name,'signed_delta_per_unit_mass':str(-sum(errors)/(normal*strict[0][k])),
                              'l1_delta_per_unit_mass':str(-sum(map(abs,errors))/(normal*strict[0][k]))})
        onset.append({'degree':degree,'product':rows[0][2],'assignments':len(rows),
                      'correction':'diagonal minus matching scaled Bonferroni at first nonzero marked degree',
                      'windows':term_rows})
    frame['first_diagonal_correction']=onset
    return frame

def generate():
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/'bilateral'
        subprocess.run(['c++','-std=c++17','-O3',str(HERE/'frame.cpp'),'-o',str(exe)],check=True)
        data=subprocess.check_output([str(exe)],text=True)
    frames=[]
    for line in data.splitlines():
        label,*nums=line.split();a=[int(x) for x in nums]
        if label=='F':
            if frames:finish(frames[-1])
            E,twin,lo,hi,hits,q,sliver,phase=a
            frame={'evidence_class':'CERTIFIED_FINITE','E':E,'twins':bool(twin),'physical':[lo,hi],
                   'anchored_head_period':[30030,phase,q,sliver,hits],'pronic_chiral_OMC6':[],
                   'channels':[],'cells':[],'marks2':[],'marks3':[]};frames.append(frame)
        elif label in ('N','S','H'):frame[{'N':'native_OMC6','S':'strict_OMC6','H':'seed_OMC6'}[label]]=omc(a)
        elif label=='M':frame['pronic_chiral_OMC6'].append(omc(a))
        elif label=='A':frame['E_to_E_plus_2_join']=a
        elif label=='T':frame['channels'].append([a[k:k+10] for k in range(0,40,10)])
        elif label=='X':frame['marks'+str(a[2])].append((*a[:2],a[3],a[4:14],a[14:24]))
        else:
            assert label=='D'
            frame['cells'].append((*a[:5],a[5:15],a[15:25]))
    finish(frames[-1])
    result={'evidence_class':'CERTIFIED_FINITE','head':13,'cutoffs':CAPS,'frames':frames,
            'raw_moment_stream_sha256':sha256(data.encode()).hexdigest(),
            'main':'Strict bilateral head-carrier weight on the simultaneous square-onset interval divided by the common-source corrected period. Retained seed terms can be added deterministically on both sides.',
            'activation':'Full proper-source square onset on both physical arms.',
            'reference_ramps':['FT1_1/3','FT2_1/4']}
    from independent import validate
    validate(frames)
    check(result)
    return result

def check(r):
    assert len(r['frames'])==4 and r['reference_ramps']==['FT1_1/3','FT2_1/4']
    assert [r['frames'][0][k][5] for k in ('strict_OMC6','retained_OMC6')]==[9719,9720]
    for row in r['frames']:
        assert row['native_OMC6'][5]==row['retained_OMC6'][5]
        assert [x['Q'] for x in row['cutoffs']]==list(CAPS)
        for a in row['cutoffs']:
            for d in a['degree_rows']:
                assert len(d['windows'])==10
                assert all(abs(Fraction(x['signed_per_unit_mass']))<=Fraction(x['l1_per_unit_mass']) for x in d['windows'])
    x=r['frames'][0]['windows'][0]['strict']
    assert -(-x['P5_numerator']//9)==9684 and -(-x['P7_numerator']//16)==9687

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');p.add_argument('--check',action='store_true');a=p.parse_args()
    dest=HERE/'receipt.json'
    if a.check:check(json.loads(dest.read_text()))
    else:
        payload=json.dumps(generate(),sort_keys=True,separators=(',',':'))+'\n'
        if a.write:dest.write_text(payload)
        else:assert dest.read_text()==payload
