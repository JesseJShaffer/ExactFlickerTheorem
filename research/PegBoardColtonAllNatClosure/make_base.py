from math import lcm
from make_prefix import HERE, proof, begin, finish


def block(a,b):
    if b-a<64:
        return lcm(*range(a+1,b+1))
    m=(a+b)//2
    return lcm(block(a,m),block(m,b))


def chunks(x):
    z=hex(x)
    if len(z)<3200:
        return z
    return f"(Nat.shiftLeft {chunks(x>>11000)} 11000 + {hex(x% (1<<11000))})"


def generate(stop=800000):
    out = [begin.replace('RefactorableWitness','BalancedAnchorBlocks')]
    a,u,prev,name = 0,1,'initial_anchor','1'
    count=0
    while a<stop:
        b=min(stop,a+max(1,min(a//32,16384)))
        while True:
            w=block(a,b)
            v=lcm(u,w)
            t=v if a+1==b else u
            k = max(0,(1914000*b-6000000+693146)//693147)
            j = 2087000*(a+1)//693148
            if (1<<k)<=t*t and v*v <= (1<<j):
                break
            b=a+max(1,(b-a)//2)
            assert b>a and (a+1!=b or (1<<max(0,(1914000*b-6000000+693146)//693147))<=lcm(u,b)*lcm(u,b))
        out.append(f"def chip{b} : ℕ := {chunks(w)}\ndef run{b} : ℕ := Nat.lcm {name} chip{b}\ntheorem to{b} : PsiPrefix {b} run{b} := psi_advance {prev} {b} chip{b} {k} {j} ({proof}) ({proof})")
        a,u,prev,name=b,v,f'to{b}',f'run{b}'
        count+=1
    print('records',count,flush=True)
    return '\n'.join(out)+finish

if __name__=="__main__":
    s=generate().splitlines()
    j=[i for i,l in enumerate(s) if l.startswith("def chip")][200]
    def seal(b):
        return f"\ntheorem exactAnchor{b} : FlickerWaveform.EuclideanAnchorBridge.lcmAnchorNat {b} = run{b} := to{b}.1\n"
    (HERE/"WheelInitialCases.lean").write_text('\n'.join(s[:j])+seal(2694)+finish)
    (HERE/"WheelBaseCases.lean").write_text(begin.replace("RefactorableWitness","WheelInitialCases")+'\n'.join(s[j:]).replace(finish.strip(),seal(800000)+finish.strip())+'\n')
