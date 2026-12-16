"""Keep the whole two-band charge. No strip discard and no paid starts."""
from readout import bill, flow
from fold import UNIT


def rotate(links,live):
    # Preserve each active endpoint frequency and link count within each class.
    links=[(p,q) for p,q in links if p in live and q in live]
    rights=[q for p,q in links]
    return [(pq[0],r) for pq,r in zip(links,rights[1:]+rights[:1])]


def whole(c,z):
    keys=sorted(c["raw"])
    B=c["B"]
    base,res=bill(B,0,c["net"],keys,z,0)
    answer={"signed":base,"raw":bill(B,0,c["raw"],keys,z,0)[0]}
    for kind in ("positive","quadratic"):
        net={p:c["raw"][p]-c[kind][p] for p in keys}
        answer[kind]=bill(B,0,net,keys,z,0)[0]
    for tag in ("both","blind"):
        answer[tag]=bill(B+c["boost"],0,c[tag],keys,z,0)[0]
    a=c["mirrors"]
    b=c["edges"][3]
    f=c["edges"][4]
    for name,links in (("mirror",a),("mixed3",b),("mixed4",f),("mixed",b+f),
                       ("joint",a+b+f),("shifted",rotate(a,res)+rotate(b,res)+rotate(f,res))):
        answer[name]=flow(base,res,z,links)
    for name,v in answer.items():
        if not c["P"]:
            assert v[0]<=0
        if name not in ("both","blind"):
            assert v[0]<=c["P"]
    return answer


def scaled(A,test):
    # Only a valid finite certificate if R <= 3/10, tested by the caller.
    _,_,B,D,F,R,Q,s=test
    assert D==F==0
    x,y=750*Q,(50*B-A)**2*s*s
    return (x*10**6//y,10*R<=3*UNIT)


def report(trials):
    print("Whole bands with zero discards and starts")
    print("mode test pass finite-rate-pass rate-eligible largest-ppm N-at-max last-ppm")
    for mode in ("physical","delete","even"):
        for key in sorted(trials[-1][mode]["whole"]):
            cases=[]
            exact=0
            for t in trials:
                v=t[mode]["whole"][key]
                exact+=v[0]>0
                ratio,rate=scaled(t[mode]["A"],v)
                cases.append((ratio,t["n"],rate))
            passes=sum(rate and k<10**6 for k,n,rate in cases)
            if mode!="physical":
                assert passes==exact==0
            print(mode,key,passes,exact,sum(rate for k,n,rate in cases),
                  *max((k,n) for k,n,rate in cases),cases[-1][0])
    for key in ("signed","joint","shifted"):
        gaps=[]
        for t in trials:
            s=t["physical"]
            q,ok=scaled(s["A"],s["whole"][key])
            if not ok or q>=10**6:
                gaps.append((t["n"],q,ok))
        print(key,"first 10 gaps",gaps[:10])
    tests=[t["physical"]["whole"] for t in trials]
    print("Physical vs shifted energy lower/equal/higher",*(
        sum(test(x["joint"][6],x["shifted"][6]) for x in tests)
        for test in (int.__lt__,int.__eq__,int.__gt__)))
