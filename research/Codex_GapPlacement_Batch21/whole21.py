"""Whole-shell predictive lane enclosures with frozen wave templates and clipped exterior."""
from shared import *
from fractions import Fraction as F
from bisect import bisect_left

def run():
    rows=[];child=read(HERE/'cofactor.json')
    for r,old in zip(child,read(B20/'t1.json')['rows']):
        s=r['S'];left=s*s+1;end=(s+1)**2
        for A,chart in r['charts'].items():
            A=int(A);P=math.lcm(A,4);step=(end-left)//P//64+1
            # Every internal separator lies on a physical wave boundary.
            boundaries=[left,*range((left//P+step)*P,end,step*P),end]
            for lane in range(2):
                slots=[i for i in range(1,P,2) if i%4==2*lane+1 and math.gcd(i,A)==1]
                def before(n):
                    w,b=divmod(n,P)
                    return w*len(slots)+bisect_left(slots,b)
                hi_mass=F();head_count=0;edges=[]
                for a,b in zip(boundaries,boundaries[1:]):
                    k=before(b)-before(a);head_count+=k;hi_mass+=F(k,a*a)
                    edges.append([a//A,a%A,(b-1)//A,(b-1)%A,k])
                lower_mass=F();upper_mass=hi_mass
                # Tighten the head-only upper bound by subtracting known elementary
                # child losses; the complete disjoint Pven census also yields a lower bound.
                child_head=before(left+2310)-before(left)
                child_prime=chart['owner'][lane]
                lost=child_head-child_prime
                assert lost>=0
                upper_mass-=F(lost,(left+2308)**2)
                for t,l,T,qa,qb,ch,exact,pred in chart['parts']:
                    if lane==l:lower_mass+=F(exact,min(left+2308,(t+1)*A-1)**2)
                upper=head_count-lost
                # Compare oracle only after assembling all predictive endpoints.
                truth=old['windows'][0][lane]['prime']
                assert child_prime<=truth<=upper
                unit=10**70;ml=math.floor(lower_mass*unit);mu=math.ceil(upper_mass*unit)
                # Mass/count pincer by endpoint monotonicity on the entire physical shell.
                lower_count=max(child_prime,math.ceil(left**2*lower_mass))
                upper_count=min(upper,math.floor((end-1)**2*upper_mass))
                assert lower_count<=truth<=upper_count
                rows.append(dict(S=s,A=A,lane=lane,count=[lower_count,upper_count],
                    mass=[ml,mu],head=head_count,child_loss=lost,chart_wave_segments=edges))
    return dict(scale=10**70,rows=rows)
if __name__=='__main__':emit('whole_shell',run())

