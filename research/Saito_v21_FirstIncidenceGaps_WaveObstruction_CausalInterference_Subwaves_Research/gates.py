"""Release validators and eight adversarial substitutions, all after forecast commitment."""
from math import gcd, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import re
import subprocess

from seal import ROOT,check
from w3.forecast import interval,wave
from w4.forecast import PAIRS,validate_request
from w1_post.species import validate_bank as validated_bank

def reject_if(condition, reason):
    if condition:raise ValueError(reason)

def validated_min_slots(W,g,value):
    starts=(r for r in range(W) if gcd(r,W)==1)
    actual=min(sum(gcd(r+j,W)==1 for j in range(1,g)) for r in starts)
    reject_if(value!=actual,'open-interval unit count')
    return actual

def validated_cone(A,w,k,labels):
    first,last=interval(A,w,'1idx')
    actual={wave(k*n,A,'1idx') for n in range(first,last+1)}
    reject_if(set(labels)!=actual or any(t<k*w or t>k*w+k-1 for t in labels),'prefix numbering in product cone')
    return sorted(actual)

def validated_slot(A,W,n):
    # Exact prime support of W, including a factor beyond its square root.
    m=W;factors=[]
    for p in range(2,isqrt(W)+1):
        if m%p==0:
            factors.append(p)
            while m%p==0:m//=p
    if m>1:factors.append(m)
    reject_if(any(A%p for p in factors),'slot phase lacks complete anchor support')
    t,r=divmod(n,A)
    reject_if(t*A+r!=n or gcd(r,W)!=gcd(n,W),'wave-slot carry')
    return gcd(r,W)==1

def validated_floor(g,lower,first):
    reject_if(lower>first or min(g,lower,first)<1,'first-incidence floor exceeds physical start')
    return lower

def validated_frame(A,t,conv,observed):
    reject_if(conv not in ('0idx','1idx') or tuple(observed)!=interval(A,t,conv),'declared convention and endpoints disagree')
    left,right=observed
    reject_if(wave(left,A,conv)!=t or wave(right,A,conv)!=t,'endpoint carrier')
    return list(observed)

# Build search strings from fragments so a guard can scan its own source.
BANNED_CODE=('sel'+'berg','buch'+'stab',r'brun[\s_–-]*tit'+'chmarsh',r'rough[\s_–-]*si'+'eve')
BANNED_LEAN=('sor'+'ry','adm'+'it','om'+'ega','l'+'ia','de'+'cide','native_'+'de'+'cide','bv_'+'de'+'cide','ax'+'iom','maxRec'+'Depth','maxHeart'+'beats')
CPP_EXT={'.cpp','.cc','.cxx','.hpp','.h'}
CODE_EXT=CPP_EXT|{'.py','.lean','.sh','.rs','.c'}
ALLOWED_MODULES={'WaveCausalInterferenceAndOffsetSpectrumBridge','FirstIncidenceShortCellFloorAndHandoverBridge'}

def clean_source(name,source):
    reject_if(any(re.search(token,source,re.I) for token in BANNED_CODE),'prohibited source term')
    if name.suffix in CPP_EXT:
        reject_if(re.search(r'\b(?:fl'+'oat|dou'+'ble)\\b',source) is not None,'inexact arithmetic type')
    if name.suffix=='.lean':
        reject_if(len(source.splitlines())>=350 or any(t in source for t in BANNED_LEAN),'universal module static policy')
        reject_if(any(t in source for t in ('ℝ','ℂ','Mathlib.Analysis','Mathlib.Data.Real','Mathlib.Data.Complex')),'non-discrete import')
        imports=re.findall(r'^(?:public )?import\s+(\S+)',source,re.M)
        reject_if(not imports or any('.' not in m for m in imports),'broad or missing import')
        reject_if(not re.search(r'^theorem\s+\w+',source,re.M),'missing universal declaration')

def static_audit():
    files=sorted(p for p in ROOT.rglob('*') if p.is_file() and p.suffix in CODE_EXT and 'inputs' not in p.relative_to(ROOT).parts)
    for p in files:clean_source(p,p.read_text())
    blue=[p for p in files if p.suffix=='.lean']
    reject_if(len(blue)!=2 or {p.stem for p in blue}!=ALLOWED_MODULES,'module count or collision')
    return dict(scanned_files=[p.relative_to(ROOT).as_posix() for p in files],
           cpp_files=sum(p.suffix in CPP_EXT for p in files),prohibited_matches=0,
           blueprints=[dict(name=p.name,lines=len(p.read_text().splitlines()),
                            theorems=re.findall(r'^theorem\s+(\w+)',p.read_text(),re.M)) for p in blue],
           lean_status='STATIC_BLUEPRINT')

def native_bank_injection():
    """Feed an incomplete computed bank into the actual census comparator."""
    src=(ROOT/'census/scan.cpp').read_text()
    needle='if(primes!=independent)'
    reject_if(src.count(needle)!=1,'census comparator missing')
    src=src.replace(needle,'if(upper==49) primes.pop_back();\n    '+needle)
    src=src.replace('int main(int argc,char**argv)','int original_entry(int argc,char**argv)')
    src=src.rstrip()[:-1]+'return 0; }\n'
    src+='\nint main(){ try { source_bank(49); return 7; } catch(const std::runtime_error&){ return 0; } }\n'
    with TemporaryDirectory() as tmp:
        file=Path(tmp)/'bank.cpp';prog=Path(tmp)/'bank'
        file.write_text(src)
        subprocess.run(['g++','-std=c++20','-O1',str(file),'-o',str(prog)],check=True)
        failed=subprocess.run([str(prog)],check=False).returncode
        reject_if(failed!=0,'native bank guard failed to reject corruption')

def run():
    seal=check()
    f1=json.loads((ROOT/'forecasts/F1.json').read_bytes())
    f5=json.loads((ROOT/'forecasts/F5.json').read_bytes())
    census=json.loads((ROOT/'receipts/census.json').read_bytes())['first']
    frames=json.loads((ROOT/'receipts/w3_cross.json').read_bytes())
    mutations=[]
    def run_mutant(number,fn,reason):
        try:fn()
        except ValueError as err:
            reject_if(str(err)!=reason,'unexpected rejection path '+str(err))
            mutations.append(dict(trap=number,reason=reason,mutant_bounds_emitted=0))
        else:raise RuntimeError('mutant escaped '+str(number))
    slots={r['g']:r for r in f1['rows']}
    prod210=next(row['U'] for row in slots[210]['wheels'] if row['W']==210)
    validated_min_slots(210,210,prod210)
    run_mutant(1,lambda:validated_min_slots(210,210,48),'open-interval unit count')
    validated_cone(6,2,2,[4,5])
    misplaced=sorted({(2*x-1)//6+1 for x in range(7,13)})
    reject_if(3 not in misplaced,'corruption must reproduce requested leak')
    run_mutant(2,lambda:validated_cone(6,2,2,misplaced),'prefix numbering in product cone')
    validated_bank(49,[2,3,5,7])
    native_bank_injection()
    run_mutant(3,lambda:validated_bank(49,[2,3,5]),'incorrect local square-cutoff bank')
    for W,A in PAIRS:
        for x in range(A,A+W+1):validated_slot(A,W,x)
    run_mutant(4,lambda:validated_slot(120,210,133),'slot phase lacks complete anchor support')
    validate_request(f5['target_label_queries'],7,49)
    run_mutant(5,lambda:validate_request(1,7,49),'target data requested before seal')
    for g,start in census.items():
        lower=f1['odd_gap_one']['L_min_det'] if g=='1' else slots[int(g)]['L_min_det']
        validated_floor(int(g),lower,start)
    run_mutant(6,lambda:validated_floor(2,census['2']+1,census['2']),'first-incidence floor exceeds physical start')
    for entry in frames['wave_crossovers_exact']:
        for i,conv in enumerate(('1idx','0idx'),1):
            t=entry['t_crit_b'+str(i)]
            if isinstance(t,int):validated_frame(entry['A'],t,conv,entry[f'b{i}_first_dead_{conv}'])
    run_mutant(7,lambda:validated_frame(6,15,'1idx',interval(6,15,'0idx')),'declared convention and endpoints disagree')
    audit=static_audit()
    for tok in ('Sel'+'berg','rough-'+'sieve','Buch'+'stab','Brun-'+'Titchmarsh'):
        try:clean_source(Path('mutant.py'),'# '+tok)
        except ValueError:pass
        else:raise RuntimeError('source injection escaped')
    run_mutant(8,lambda:clean_source(Path('mutant.py'),'# '+'Sel'+'berg'),'prohibited source term')
    for t in ('fl'+'oat','dou'+'ble','long dou'+'ble'):
        try:clean_source(Path('bad.cpp'),t+' x;')
        except ValueError:pass
        else:raise RuntimeError('arithmetic type escaped')
    output=dict(commitment_sha256=seal,mutations=mutations,mutant_bounds_emitted=0,
        native_incomplete_bank_injection='production comparator rejected',static_scan=audit,
        evidence_class='POST_OPENING_ADVERSARIAL')
    (ROOT/'receipts/mutations_static.json').write_text(json.dumps(output,sort_keys=True,separators=(',',':'))+'\n')
    return output

if __name__=='__main__':run()
