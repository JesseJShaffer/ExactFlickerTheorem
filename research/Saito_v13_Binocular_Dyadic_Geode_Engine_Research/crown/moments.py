"""Complete, untruncated marked-product discrepancies for the fixed 53 head."""
from fractions import Fraction
from math import comb
from geometry import FACES, HEAD, PAPER, SUBSETS, address, mass, pieces, score, upper


def upper_coefficients(e):
    t=e*(e+1)//2
    return tuple([(-1)**k*t for k in range(e-1)]+[-(t-1),e*(e-1)//2])


def physical_prices(n,R):
    """Evaluate both rank polynomials and Geode cardinality by moving prime marks."""
    L=2*n
    all_weights={k:pieces(n,k,R) for k in ('W0','W1','crown','wings')}
    rank=[0]*(L+2*R)
    for p in HEAD:
        for u in range(1-R+(-n*n-1+R)%p,L+R+1,p):
            assert address(n*n+u,p,n)==0
            rank[u+R-1]+=1
    values={}
    for name,blocks in all_weights.items():
        counts=[0]*(len(HEAD)+1)
        for b in blocks:
            for u in range(b.lo,b.hi+1):
                counts[rank[u+R-1]]+=b.value(u)
        assert sum(counts)==mass(n,blocks)
        values[name]={'clear':counts[0],**{f:sum(c*score(cc,r) for r,c in enumerate(counts))
            for f,cc in FACES.items()},**{f'U{e}':sum(c*upper(e,r) for r,c in enumerate(counts)) for e in (4,6)}}
    return values


def full_census(n,R):
    """A physical signed score and a total-variation price with canonical moments."""
    L=2*n
    names=('W0','W1','crown','wings')
    blocks={k:pieces(n,k,R) for k in names}
    masses={k:mass(n,blocks[k]) for k in names}
    assert masses['crown']==masses['W0']*R**3+masses['wings']
    assert masses['wings']==R**3*(R+1)
    phys=physical_prices(n,R)
    # Numerators of discrepancies at common denominator PAPER on each divisor.
    # Preserve the degree and divisor indices for both corrected wing bounds.
    banks=[]
    for j,terms in enumerate(SUBSETS):
        row=[]
        for d in terms:
            box=mass(n,blocks['W0'],d)
            wing=mass(n,blocks['wings'],d)
            gem=mass(n,blocks['W1'],d)
            actual=[box,gem,box*R**3+wing,wing]
            errors=[PAPER*v-(PAPER//d)*masses[k] for k,v in zip(names,actual)]
            row.append((d,actual,errors))
        banks.append(row)
    out={}
    for f,cc in FACES.items():
        for i,kind in enumerate(('W0','W1','crown','deduct_U4','deduct_U6')):
            e=4 if i==3 else 6 if i==4 else 0
            ucoeff=upper_coefficients(e) if e else ()
            index=min(i,2)
            base=names[index]
            A=cc[0]; B=(ucoeff[0] if e else 1)
            divisor=A*B
            target_mass=masses[base] if not e else L*R**3
            normalizer=target_mass*divisor*PAPER
            zones=[[0,0,0,0,0] for z in range(2)]
            for j,bank in enumerate(banks):
                c=cc[j] if j<len(cc) else 0
                u=ucoeff[j] if j<len(ucoeff) else 0
                if not c and not u:continue
                for d,acts,gaps in bank:
                    v=B*c*acts[index]-A*u*acts[3]
                    diff=B*c*gaps[index]-A*u*gaps[3]
                    z=zones[int(d>L)]
                    z[0]+=v*PAPER-diff
                    z[1]+=diff
                    z[2]+=abs(diff)
                    z[3]+=1
                    z[4]+=abs(B*c*gaps[index])+abs(A*u*gaps[3])
            net=sum(z[0]+z[1] for z in zones)
            expected=B*phys[base][f]-(A*phys['wings'][f'U{e}'] if e else 0)
            assert net==expected*PAPER
            clear=phys['W0']['clear']*R**3 if e else phys[base]['clear']
            assert expected<=clear*divisor
            if e:
                assert expected<=B*phys['W0'][f]*R**3
            def frac(v):return str(Fraction(v,normalizer))
            peak={'W0':1,'W1':n*n,'crown':R**3}[base]
            out[f+'/'+kind]={'evidence_class':'CERTIFIED_FINITE','mass_denominator':target_mass,
                'zones':[{k:frac(z[i]) for i,k in ((0,'canonical_main'),(1,'signed_error'),
                     (2,'l1_error'),(4,'separate_triangle_l1'))}|{'marked_terms':z[3]} for z in zones],
                'certified_actual_net_weighted_lower':str(Fraction(expected,divisor)),
                'peak_converted_count_lower':str(Fraction(expected,divisor*peak)),
                'certified_main_minus_all_l1_over_mass':frac(sum(z[0]-z[2] for z in zones)),
                'actual_net_over_mass':frac(net),'head_clear_mass':clear}
    return {'evidence_class':'CERTIFIED_FINITE','N':n,'R':R,'z':53,'head':list(HEAD),
        'zone_names':['D<=2N','D>2N'],'mass':masses,'unique_independent_geode_values':phys,'scores':out}


def recon():
    n=256;R=128;forms=[pieces(n,'W0'),pieces(n,'crown',R)]
    weights=[mass(n,x) for x in forms];rows=[]
    for lo,hi in ((2,30),(31,256),(257,512),(513,1536)):
        sums=[sum((abs(Fraction(mass(n,w,d),W)-Fraction(1,d)) for d in range(lo,hi+1)),Fraction(0))
              for w,W in zip(forms,weights)]
        rat=sums[1]/sums[0]
        rows.append([lo,hi,str(rat)])
    return rows
