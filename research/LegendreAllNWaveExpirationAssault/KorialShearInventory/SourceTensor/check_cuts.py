"""Retest the four smallest boards at each distinct permitted head."""
from tensor_probe import Q, Stage, MODES, HERE, labels, board, passes, prime_ex, json, pulse


def alternate(s,t,tiles,c):
    lab=labels(s,c)
    D,G,w,L,_=lab
    prior={}
    costs={}
    ar=prime_ex(s,t,t+2)
    _,marks,_,_=s.physical(t)
    ans={}
    for mode in MODES:
        def mult(x):
            j=len(ar[x])
            return 1 if mode=='physical' else int(j>1) if mode=='delete' else 2*int(j%2==0)
        def weight(x):
            return sum(a for d,a in w.items() if pulse(d,x))**2
        P=sum(mult(x) for x,f in ar.items() if len(f)==1)
        H={x:len({p for p in f if p>s.y and p*p<=x}) for x,f in ar.items()}
        total=sum(weight(x)*mult(x) for x in ar)
        source=sum(H[x]*weight(x)*mult(x) for x in ar)
        zero=sum(weight(x)*mult(x) for x in ar if not H[x] and min(ar[x])<=s.y)
        F=sum(weight(b)*mult(a*d*b) for a,d,b in marks)
        X=sum(max(0,H[x]-1)*weight(x)*mult(x) for x in ar)-F
        assert total+F+X==P+zero+source
        C=sum(mult(a*d*b) for a,d,b in marks)
        dev=[v*(sum(mult(a*d*b) for a,d,b in marks if pulse(m,b))-Q(C,m)) for m,v in L.items()]
        cost=C/G+sum(map(abs,dev))
        prior[mode]={'C':dict(extra=X,zero=zero,whole=total,large=source)}
        costs[mode]=dict(N=sum(map(mult,ar)),P=P,one_side=cost-F,price=cost)
        z=passes(s,lab,tiles,mode,prior,costs)
        ans[mode]={'margin':str(P-cost),'joint':str(Q(z['limit'])-Q(z['joint_charge'])),
                   'separate':str(Q(z['limit'])-Q(z['off_charge']))}
        if mode!='physical':
            assert P-cost<=0
    return ans


def run():
    s=Stage(3)
    rows=[]
    for start in json.loads((HERE/'receipt_tensor.json').read_bytes())['rows']:
        if start['physical']['joint']:
            continue
        assert start['n']==3
        t=start['t']
        tiles,_=board(s,t)
        choices={c:alternate(s,t,tiles,c) for c in [1,*s.bank] if c<=s.y}
        for mode in MODES:
            assert Q(choices[s.y][mode]['margin'])==Q(start[mode]['limit'])-Q(start[mode]['gross'])
        print(t,{k:[c for c,row in choices.items() if Q(row['physical'][k])>0]
                 for k in ('separate','joint','margin')})
        rows.append(dict(t=t,cuts=choices))
    out=dict(all_checks_ok=True,native_operator_receipts={'full_boards':len(rows)},
        method='#171 physical scan and independent #051 valuation products',rows=rows)
    (HERE/'receipt_cuts.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')


if __name__=='__main__':
    assert __debug__
    run()
