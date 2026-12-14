"""Physical reciprocal strips, stepped pinned reservoirs, and deduplicated shears."""
import argparse
import json
from math import gcd,isqrt
from pathlib import Path
from density import constants
HERE=Path(__file__).resolve().parent

def primes_to(n):
    sieve=bytearray([1])*(n+1)
    sieve[0:2]=bytes(2)
    for p in range(2,isqrt(n)+1):
        if sieve[p]:
            k=p*p
            sieve[k::p]=bytes((n-k)//p+1)
    return [p for p in range(2,n+1) if sieve[p]]

def odd_flags(lo,hi,ps):
    """Proper strikes only, inclusive odd, odd endpoints. Primes below the horizon survive."""
    assert lo%2 and hi%2 and 3<=lo<=hi
    flags=bytearray([1])*((hi-lo)//2+1)
    for p in ps:
        if p==2:continue
        if p*p>hi:break
        first=max(p*p,((lo+p-1)//p)*p)
        if first%2==0:first+=p
        if first<=hi:
            i=(first-lo)//2
            flags[i::p]=bytes(1+(len(flags)-1-i)//p)
    return flags

def bits(flags,reverse=False):
    digits=flags.translate(bytes.maketrans(bytes([0,1]),b'01'))
    return int(digits if reverse else digits[::-1],2)

def lower_flags(a,b,ps):
    return odd_flags(a,b,ps)

def ladder(H,L):
    last=H+L-1
    lo_all=max(last+1,2*last-3*last//4,H)
    hi_all=min(2*H-3,2*H-H//4)
    lo_g=lo_all+int(lo_all%2==0);hi_g=hi_all-int(hi_all%2==0)
    assert lo_g<=hi_g
    xlo=2*H-hi_g;xhi=2*last-lo_g
    width=(hi_g-lo_g)//2+1
    mask=(1<<width)-1
    bound=H+L-2
    y=3*isqrt(bound)//4
    assert (y+1)**3>bound
    ps=primes_to(max(isqrt(hi_g),isqrt(xhi),xhi//(y+1)))
    fixed=bits(odd_flags(lo_g,hi_g,ps))
    # Only the anchor lower endpoints are tested for primality.
    initial_prime=bits(lower_flags(xlo,2*H-lo_g,ps),True)
    initial_small=bits(lower_flags(xlo,2*H-lo_g,[p for p in ps if p<=13]),True)
    reserve=fixed&(initial_prime|(~initial_small&mask))
    # Proper head clear on all target rows. It contains primes and semiprimes together.
    clear=bits(lower_flags(xlo,xhi,[p for p in ps if p<=y]),True)
    first_rough=next(p for p in ps if p>y)
    next_rough=next(p for p in ps if p>first_rough)
    semiprimes=[]
    for p in ps:
        if p<=y:continue
        if p*p>xhi:break
        for q in ps:
            if q<p or p*q<xlo:continue
            if p*q>xhi:break
            semiprimes.append(p*q)
    assert len(set(semiprimes))==len(semiprimes)
    # Reverse-coordinate owner set has its least significant bit at x=xhi.
    tagged=bytearray((xhi-xlo)//2+1)
    for x in semiprimes:tagged[(x-xlo)//2]=1
    composite=bits(tagged,True)
    assert composite&clear==composite
    # Compress each disjoint reciprocal strip further by the known upper wheel phases.
    # Proper upper arms exceed every factor of 210 throughout these test cases.
    assert lo_g>7
    phase_caches={}
    def wheel_counts(E,wheel):
        key=(wheel,E%wheel)
        if key not in phase_caches:
            flags=bytearray(len(tagged))
            for x in semiprimes:
                if gcd(E-x,wheel)==1: flags[(x-xlo)//2]=1
            phase_caches[key]=bits(flags,True)
        return phase_caches[key]
    rows=[]
    for i in range(L):
        E=2*(H+i);shift=L-1-i
        unmoved=(clear>>shift)&reserve
        actual=(composite>>shift)&reserve
        assert actual&unmoved==actual
        selected=unmoved.bit_count()
        c3=((wheel_counts(E,3)>>shift)&mask).bit_count()
        c30=((wheel_counts(E,30)>>shift)&mask).bit_count()
        c210=((wheel_counts(E,210)>>shift)&mask).bit_count()
        cexact=actual.bit_count()
        assert cexact<=c210<=c30<=c3
        rows.append([i,E%6,selected,c3,c30,c210,cexact])
    def minimum(column,phase=None):
        choices=[(v[2]-v[column],v[0]) for v in rows if phase is None or v[1]==phase]
        floor,i=min(choices)
        return [max(0,floor),i]
    return dict(H=H,L=L,y=y,upper_integer_interval=[lo_all,hi_all],anchor_prime_carriers=fixed.bit_count(),
                anchor_reservoir=reserve.bit_count(),semiprime_products_all_frames=len(semiprimes),
                prime_pronic=[first_rough,next_rough,first_rough**2,first_rough*next_rough],
                semiprime_squares_all_frames=sum(isqrt(x)**2==x for x in semiprimes),
                minimum_and_first_index={str(w):minimum(c) for w,c in [('3',3),('30',4),('210',5),('placed',6)]},
                by_phase_mod6={str(r):[minimum(k,r)[0] for k in (3,4,5,6)] for r in (0,2,4)},
                row_columns=['i','E%6','head_clear','cap_3','cap_30','cap_210','placed_debit'],rows=rows)

def shear(H):
    assert H%3==1
    E=2*H
    end=E+1
    ps=primes_to(isqrt(end))
    P=bits(odd_flags(3,end,ps))<<1
    def upper_reflected(m):
        # odd lower 2k+1 -> upper index m-1-k
        hi=2*m-5
        return bits(odd_flags(3,hi,ps),True)<<2
    def witnesses(m):
        return P&upper_reflected(m)&(((1<<(m//2))-1)^3)
    old,new=witnesses(H),witnesses(H+1)
    def move(bank,k):
        delta=3*k-1
        return bank<<delta if delta>=0 else bank>>(-delta)
    count=new.bit_count()
    results={}
    for radius in (0,2,5,10):
        ks=[0,1] if radius==0 else list(range(-radius,radius+1))
        # Exactly m child multiplicities with bitwise increments; no assumption of disjoint edges.
        seen=0;edges=0;binary=[];per=[]
        for k in ks:
            hits=move(old,k)&new
            n=hits.bit_count();edges+=n
            per.append([k,n,(hits&~seen).bit_count()])
            seen|=hits
            carry=hits
            j=0
            while carry:
                if j==len(binary):binary.append(carry);break
                binary[j],carry=binary[j]^carry,binary[j]&carry
                j+=1
        hist={}
        for m in range(min(len(ks)+1,1<<len(binary))):
            group=new
            for j,b in enumerate(binary):group&=(b if m>>j&1 else ~b)
            if group:hist[str(m)]=group.bit_count()
        assert sum(hist.values())==count
        assert sum(int(k)*v for k,v in hist.items())==edges
        assert seen.bit_count()==count-hist.get('0',0)
        results['legacy' if not radius else str(radius)]=dict(ordered_k_and_edge_new=per,
            children=seen.bit_count(),edges=edges,duplicate_edges=edges-seen.bit_count(),child_multiplicity=hist)
    # Find the actual first symmetric band reaching a majority. Cheaper than repeating full histograms.
    band=move(old,0)&new
    radius=0
    while 2*band.bit_count()<count:
        radius+=1
        if radius>H//3+2:raise AssertionError('Complete phase transport failed.')
        before=band.bit_count()
        band|=(move(old,radius)|move(old,-radius))&new
    assert 2*before<count<=2*band.bit_count()
    return dict(H=H,E=E,parents=old.bit_count(),eligible=count,bands=results,
                first_half_cover=dict(radius=radius,previous=before,children=band.bit_count()))

def small_independent_check():
    """Directly test tiny reference rails; large reservoir rows use the owner path."""
    def prime(n):
        return n>=2 and all(n%p for p in range(2,isqrt(n)+1))
    h,L=342,30
    reference=ladder(h,L)
    lo,hi=reference['upper_integer_interval']
    reservoir={g for g in range(lo,hi+1) if prime(g) and
               (prime(2*h-g) or any((2*h-g)%p==0 and p*p<=2*h-g for p in (3,5,7,11,13)))}
    assert len(reservoir)==reference['anchor_reservoir']
    for row in reference['rows']:
        i=row[0]
        assert sum(prime(2*(h+i)-g) for g in reservoir)==row[2]-row[6]
    h=343
    check=shear(h)
    old={x for x in range(5,h) if prime(x) and prime(2*h-x)}
    new={x for x in range(5,h+1) if prime(x) and prime(2*h+2-x)}
    for kmax in (2,5,10):
        parents={x:sum(x+2-6*k in old for k in range(-kmax,kmax+1)) for x in new}
        row=check['bands'][str(kmax)]
        assert row['children']==sum(v>0 for v in parents.values())
        assert row['edges']==sum(parents.values())
    return dict(direct_trial_division_frames=L,independent_shear_bands=3)


def main():
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    data=dict(reservoir=[ladder(h,l) for h in (2097153,37781386) for l in (30,120,480)],
              shears=[shear(h) for h in (343,2097154,37781386)],density=constants(),small_independent_check=small_independent_check())
    path=HERE/'receipt.json'
    if args.write:path.write_text(json.dumps(data,separators=(',',':'))+'\n')
    else:
        if data!=json.loads(path.read_text()): raise AssertionError('Renewal receipt differs.')
    print('Frozen reservoirs, reciprocal owner placement, shear multiplicities, and density constants verified.')
if __name__=='__main__':main()
