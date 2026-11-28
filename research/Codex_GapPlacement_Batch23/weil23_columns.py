"""Directed physical compact Weil columns at exact anchor-logarithmic and rational widths."""
import os
import sys
import subprocess
from pathlib import Path
from fractions import Fraction
from concurrent.futures import ThreadPoolExecutor

HERE=Path(__file__).resolve().parent
B21=HERE.parent/'Codex_GapPlacement_Batch21'
B22=HERE.parent/'Codex_GapPlacement_Batch22'
WORK=HERE/'.work'/'weil23'
TABS=HERE/'weil23_columns'
for path in (B22,B21):
    sys.path.insert(0,str(path))
os.environ.update(TMPDIR=str(HERE),OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1')
import gmpy2 as gp
import mp_spectrum
os.environ.update(TMPDIR=str(HERE),OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1')
from balls16 import iv,I,ends
from math import ceil, floor
SHAPES=('Fejer','Hann','B3','Sonine')
STEPS={'a2310':(2310,258),'a27720':(27720,386),'a12252240':(12252240,514),'w008':(0,8),'w012':(0,12)}
# Physical columns shared by principal truncations at smaller dimensions.
MODELS={'a2310':512,'a27720':512,'a12252240':512,'w008':128,'w012':128}
DS=(1,-4,-163)
COLS=(1,2,4)

def width(key):
    val,den=STEPS[key]
    return iv.ln(I(val))/den if val else I(den)/100

def horizon(key,m):
    """The exact least integer >= H, so the physical support is 1 <= n < cap."""
    val,den=STEPS[key]
    if val and (m+2)%den==0:
        return val**((m+2)//den)
    x,y=ends(iv.exp(width(key)*(m+2)))
    assert ceil(x)==ceil(y)
    return ceil(y)

def bounds(key):
    x,y=ends(width(key))
    scale=10**44
    return floor(x*scale),ceil(y*scale),scale

def read_table(k,shape,m):
    f=TABS/f'{k}_{shape}.tab'
    return [list(map(int,row.split())) for row in f.read_bytes().splitlines()[:m]]

def build():
    WORK.mkdir(parents=True,exist_ok=True)
    code=(B21/'weil_mp.cpp').read_text()
    a='int main(int argc,char**argv){'
    b='    vector<std::array<I,4>> atom(M);'
    i,j=code.index(a),code.index(b)
    code=code[:i]+'''int main(int argc,char**argv){
    assert(argc==7);int H=atoi(argv[1]),M=atoi(argv[2]);
    int p0=atoi(argv[5]),den=atoi(argv[6]);
    mpfr_set_default_prec(atoi(argv[4]));Frame f(H,M,argv[3]);
    f.w=p0?logi(p0)/den:I(den)/100;
    I c=expi(f.w/2)+expi(-f.w/2);
    f.taps={I(1),-2*c,2+c*c,-2*c,I(1)};
'''+code[j:]
    # Bisection of the Batch 21 bulk and near-origin quadrature panels.
    for old,new in (('k=-192;k<192','k=-384;k<384'),('node.node/2)/64','node.node/2)/128'),
                    ('node.weight/128','node.weight/256'),('power(I(1)/8,16)','power(I(1)/16,16)'),
                    ('l/16,1./64','l/32,1./128'),('ldexp(1.,-42)','ldexp(1.,-48)'),
                    ('mpfr_cmp_d(v.h,1e-23)','mpfr_cmp_d(v.h,1e-30)')):
        assert code.count(old)==1
        code=code.replace(old,new)
    src=WORK/'weil_mp.cpp';src.write_text(code)
    exe=WORK/'weil_mp'
    subprocess.run(['g++','-O3','-std=c++17','-I'+str(Path(gp.__file__).parent),str(src),'-o',str(exe),'-l:libmpfr.so.6','-lgmp'],check=True,env=dict(os.environ,TMPDIR=str(WORK)))
    return exe

def put(path,payload,replay):
    if replay:
        assert path.read_bytes()==payload, str(path)
    else:
        path.write_bytes(payload)

def run(replay=False):
    TABS.mkdir(exist_ok=True)
    exe=build(); rule=mp_spectrum.gauss().encode()
    def generate(args):
        key,shape=args
        m=MODELS[key]
        if key=='a12252240':
            # Exact constant width inherited at the common endpoint. One interval
            # needs the already verified 128-bit Hann refinement from Batch 22.
            tag='_fine' if shape=='Hann' else ''
            data=(B22/'weil_columns'/f'12252240_512_{shape}{tag}.tab').read_bytes()
        else:
            a,b=STEPS[key]
            data=subprocess.check_output([exe,str(horizon(key,m)),str(m),shape,'128',str(a),str(b)],input=rule)
        assert len(data.splitlines())==m
        put(TABS/f'{key}_{shape}.tab',data,replay)
        print(key,shape,flush=True)
    with ThreadPoolExecutor(max_workers=int(os.environ.get('WEIL23_THREADS','2'))) as pool:
        list(pool.map(generate,[(k,s) for k in MODELS for s in SHAPES]))

if __name__=='__main__':
    run('--replay' in sys.argv)
