"""Admissible lower trees, exact centered objectives, and tangent upper certificates."""
from hashlib import sha256
from fractions import Fraction as F
from geometry import rosser

def children(a,d,j,positive):
    for i in range(j):
        u=d*a.ps[i]
        if u>a.Q or (not positive and i and u*a.ps[i-1]>a.Q):break
        yield u,i

def structure_check(a,co):
    assert 1 in co
    for j,p in enumerate(a.ps):
        assert p in co
    def visit(d,j,positive):
        count=1
        for u,i in children(a,d,j,positive):
            if positive:assert u in co
            if u in co:count+=visit(u,i,not positive)
        return count
    assert sum(visit(p,j,False) for j,p in enumerate(a.ps))+1==len(co)
    assert max(co)<=a.Q

def linear_tree(a,weights):
    co={1}
    def branch(d,j,positive):
        val=weights[d];pick=[d]
        for u,i in children(a,d,j,positive):
            cost,sub=branch(u,i,not positive)
            if positive or cost>0:val+=cost;pick.extend(sub)
        return val,pick
    for j,p in enumerate(a.ps):
        _,sub=branch(p,j,False);co.update(sub)
    return co

class Price:
    def __init__(self,a):
        self.a=a;self.c={};self.main=0;self.centerloss=0
    def change(self,d,step):
        a=self.a;amount=step*a.sgn[d]*a.ratio[d];self.main+=amount*a.W
        for t in a.div[d]:
            old=self.c.get(t,0);now=old+amount
            self.centerloss+=(abs(now)-abs(old))*a.av[t];self.c[t]=now
    @property
    def margin(self):return self.main-self.centerloss

def greedy_tree(a,reverse):
    price=Price(a);co={1};price.change(1,1)
    def select(d,j,positive):
        chosen=[d];price.change(d,1)
        sons=list(children(a,d,j,positive))
        if reverse:sons.reverse()
        for u,i in sons:
            before=price.margin
            candidate=select(u,i,not positive)
            if positive or price.margin>before:chosen.extend(candidate)
            else:
                for v in candidate:price.change(v,-1)
                assert price.margin==before
        return chosen
    for j,p in enumerate(a.ps):co.update(select(p,j,False))
    return co

def encode(a,co):
    b=bytearray((a.Q+8)//8)
    for d in co:b[d//8]|=1<<(d%8)
    return b.hex()
def decode(s):
    b=bytes.fromhex(s)
    return {8*i+j for i,k in enumerate(b) for j in range(8) if k&(1<<j)}

def digest_add(h,v):
    count=max(1,(abs(v).bit_length()+7)//8)
    h.update(bytes([int(v<0)]));h.update(count.to_bytes(3,'big'));h.update(abs(v).to_bytes(count,'big'))

def cut(a,values):
    last=max((i for i,v in enumerate(values) if v>0),default=-1)
    return a.ps[last+1]-1 if 0<=last<len(a.ps)-1 else a.n if last>=0 else 1

def scan(a,co):
    structure_check(a,co);state=Price(a);state.change(1,1)
    rawloss=0;exact=a.W*a.P
    net=[];raw=[];wings=[];rawwings=[];h=sha256();I=sha256()
    for p in a.ps:
        for d in a.groups[p]:
            if d not in co:continue
            state.change(d,1)
            rawloss+=a.ratio[d]*a.raw[d]
            exact+=a.sgn[d]*a.hit[d]*a.P
        rm=state.main-rawloss;wm=state.margin;assert rm<=exact and wm<=exact
        raw.append(rm);net.append(wm);fee=a.debits[p]*a.P
        wings.append(wm-fee);rawwings.append(rm-fee)
        digest_add(h,rm);digest_add(h,wm);digest_add(I,exact//a.P)
    # Full exact disconnected/connected expansions must have the identical signed value.
    assert exact==sum(z*a.v[t] for t,z in state.c.items())
    def metrics(v,fee):
        idx=max((i for i,w in enumerate(v) if w>0),default=None)
        sel=None if idx is None else a.ps[idx]
        return {'z':cut(a,v),'last_positive_head':sel,'positive_prefixes':sum(w>0 for w in v),
          'last_count_lower':str(F(v[idx],a.P*a.peak)) if idx is not None else None,
          'first_following_net':str(F(v[(idx+1) if idx is not None else 0],a.P*a.W)) if (idx is None or idx+1<len(v)) else None}
    return {'raw':metrics(raw,False),'wick':metrics(net,False),'core_raw':metrics(rawwings,True),
      'core_wick':metrics(wings,True),'coefficient_set_bits':encode(a,co),
      'prefix_net_digest':h.hexdigest(),'signed_physical_prefix_digest':I.hexdigest(),'max_D':max(co),'terms':len(co)},net,wings

def tangent(a,co,i):
    state=Price(a);state.change(1,1)
    for p in a.ps[:i+1]:
        for d in a.groups[p]:
            if d in co:state.change(d,1)
    # At zero coefficient the supporting slope zero belongs to [-1,1].
    z={t:(v>0)-(v<0) for t,v in state.c.items()}
    weights={d:a.sgn[d]*a.ratio[d]*(a.W-sum(z.get(t,0)*a.av[t] for t in ds))
             for d,ds in a.div.items()}
    opt=linear_tree(a,weights)
    total=weights[1];upper=[]
    for p in a.ps:
        total+=sum(weights[d] for d in a.groups[p] if d in opt)
        upper.append(total)
    return opt,upper

def suite(a):
    rawtree=linear_tree(a,{d:(a.sgn[d]*a.W-a.raw[d])*v for d,v in a.ratio.items()})
    ros={d for d,fs in a.fs.items() if rosser(fs,a.Q)}
    trees={'rosser':ros,'raw_opt':rawtree,'wick_bottom_up':greedy_tree(a,False),'wick_reverse':greedy_tree(a,True)}
    out={};results={};upper=None
    def add(tag,t):
        row,net,wnet=scan(a,t);out[tag]=row;results[tag]=net;trees[tag]=t
    for k,v in list(trees.items()):add(k,v)
    for it in range(4):
        winner=max(results,key=lambda s:(cut(a,results[s]),max(results[s])))
        vals=results[winner]
        # At the first failure after the best positive prefix, solve the exact
        # full tree against a supporting hyperplane of the centered objective.
        i=min(len(a.ps)-1,1+max((j for j,v in enumerate(vals) if v>0),default=-1))
        tree,bound=tangent(a,trees[winner],i)
        upper=bound if upper is None else list(map(min,bound,upper))
        assert all(v<=u for v,u in zip(vals,upper))
        if any(tree==t for t in trees.values()):break
        add('wick_tangent_'+str(it+1),tree)
    best=max(v['wick']['z'] for v in out.values())
    bc=max(v['core_wick']['z'] for v in out.values())
    upper_cut=cut(a,upper);assert upper_cut>=best
    core_up=cut(a,[x-a.debits[p]*a.P for x,p in zip(upper,a.ps)]);assert core_up>=bc
    return {'N':a.n,'Q':a.Q,'window':a.name,'M':a.M,'R':a.R,'extended_weight':a.W,'peak':a.peak,
      'wing_debit_primes':a.wing_wheel,'core_cardinality':2*a.M*a.n+a.M*(a.M-1),
      'trial_subtrees':out,'best_wick_cutoff':best,'all_subtree_wick_cutoff_upper':upper_cut,
      'best_debited_core_wick_cutoff':bc,'all_subtree_debited_cutoff_upper':core_up}
