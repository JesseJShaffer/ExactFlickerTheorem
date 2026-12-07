from mpmath.ctx_iv import MPIntervalContext
S=1<<48
def inputs(jobs):
    iv=MPIntervalContext();iv.dps=53
    def floor(x):
        a,b=int(x.a),int(x.b)
        assert a==b;return a
    logs=[floor(iv.log(2**k)*S) if k else 0 for k in range(35)]
    anchors=[floor(iv.log(iv.mpf((1<<15)+j)/(1<<15))*S) if j else 0 for j in range(1<<15)]
    edges=[1]+[floor(iv.exp(iv.mpf(j)/16))+1 for j in range(1,382)]
    j=jobs
    data=['35 '+str(len(edges)),' '.join(map(str,logs)),' '.join(map(str,anchors)),' '.join(map(str,edges)),str(len(j))]
    data+=[' '.join(map(str,[a,b,len(xs),*xs]))for a,b,xs in j]
    return '\n'.join(data)+'\n',edges
