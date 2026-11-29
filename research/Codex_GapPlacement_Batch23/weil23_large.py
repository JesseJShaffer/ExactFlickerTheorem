"""Literal w=.08 at M=256 via physical integer log-cell moments and rigorous interpolation."""
from weil23_columns import *
import json
import tempfile
from hashlib import sha256

def bands(data):
    return [list(map(int,x.split())) for x in data.splitlines()]

def run(key,m,c,replay=False):
    WORK.mkdir(exist_ok=True,parents=True)
    code=(B21/'weil_mp.cpp').read_text()
    # Distinct copy for this binary so other Batch 23 producers can run concurrently.
    momentdir=WORK/('moment_'+key)
    momentdir.mkdir(exist_ok=True)
    (momentdir/'weil_mp.cpp').write_text(code[:code.index('int main(int argc')])
    exe=momentdir/'moment'
    cc=['g++','-O3','-std=c++17','-I'+str(Path(gp.__file__).parent),'-I'+str(momentdir)]
    def compile(src,target,extra=()):
        subprocess.run([*cc,str(src),'-o',str(target),*extra,'-l:libmpfr.so.6','-lgmp'],check=True,
                       env=dict(os.environ,TMPDIR=str(momentdir)))
    compile(HERE/'weil23_moments.cpp',exe,['-lgmpxx'])
    rule=mp_spectrum.gauss().encode()
    top=horizon(key,m)
    assert top<2**31
    stats=momentdir/'stats.txt'
    weight=bands(subprocess.check_output([exe,str(m),str(c),str(top),str(stats)],input=rule))
    assert len(weight)==4*m and all(len(z)==6 for z in weight)
    print(key,'full physical moment rows',len(weight),flush=True)
    # Use the same fixed width for archimedean columns, with finer quadrature
    # than Batch 22 and an empty arithmetic input. Combine only after enclosing.
    old=code
    for a,b in (('p=2;p<H;p++','p=2;p<2;p++'),
                ('w(logi(H)/(M+2))',f'w(I({c})/100)'),
                ('k=-192;k<192','k=-384;k<384'),('node.node/2)/64','node.node/2)/128'),
                ('node.weight/128','node.weight/256'),('power(I(1)/8,16)','power(I(1)/16,16)'),
                ('l/16,1./64','l/32,1./128'),('ldexp(1.,-42)','ldexp(1.,-48)'),
                ('mpfr_cmp_d(v.h,1e-23)','mpfr_cmp_d(v.h,1e-30)')):
        assert code.count(a)==1;code=code.replace(a,b)
    src=momentdir/'arch.cpp';src.write_text(code)
    arch=momentdir/'arch';compile(src,arch)
    for index,shape in enumerate(SHAPES):
        av=bands(subprocess.check_output([arch,'2',str(m),shape,'160'],input=rule))
        rows=[]
        for j,a in enumerate(av):
            w=weight[index*m+j]
            # Remove the legacy d=12 pair. Its blank fields are never used.
            row=a[:]
            row[6:8]=[0,0]
            for i,col in enumerate(COLS):
                row[2*col:2*col+2]=[a[2*col]-w[2*i+1],a[2*col+1]-w[2*i]]
            rows.append(row)
        direct=read_table(key,shape,128)
        for a,b in zip(direct,rows):
            assert all(max(a[2*j],b[2*j])<=min(a[2*j+1],b[2*j+1]) for j in (0,*COLS))
        path=TABS/f'{key}_{m}_{shape}.tab'
        data=('\n'.join(' '.join(map(str,r)) for r in rows)+'\n').encode()
        put(path,data,replay)
    census=bands(stats.read_bytes())
    assert len(census)==6 and sum(census[-1])==sum(census[-2])
    for i,row in enumerate(census[1:4]):
        assert len(row)==17 and sum(row[1::2])==sum(census[-1])
    inventory=dict(M=m,width=str(Fraction(c,100)),physical_cutoff_exclusive=top,shape_order=SHAPES,character_order=DS,
                   grid_order=['reflected_borrows','prefix_then_tail physical n mod 4 [0,1,2,3]: count,signed'],
                   log_nonempty_interpolated=census[0],character_census=census[1:4],
                   exponent_class_count=census[-2],owner_order=[2,3,5,7,11,13,'remaining odd owners'],
                   owner_count=census[-1],historical_d12_fields='not measured; unused zero padding',
                   direct_prefix_intersections=4*128*4,interpolation_degree=16,mpfr_precision=160)
    payload=(json.dumps(inventory,sort_keys=True,indent=2)+'\n').encode()
    name='weil23_moments.json' if key=='w008' else 'weil23_moments_w012.json'
    put(HERE/name,payload,replay)
    print(name,sha256(payload).hexdigest(),flush=True)

if __name__=='__main__':
    for k,m,c in [('w008',256,8),('w012',160,12)]:
        if '--only' not in sys.argv or k in sys.argv:run(k,m,c,'--replay' in sys.argv)
