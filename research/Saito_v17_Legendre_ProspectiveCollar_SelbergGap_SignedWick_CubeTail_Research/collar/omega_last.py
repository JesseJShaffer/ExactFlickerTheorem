from receiver import *
from ladder import write
def run():
    n=32768;w=2;l=n*n
    opts=[(1,6*n,3),(l-12*n,l+2*n,3)]
    a,b,rr,keys,base=matrix(n,w,'OMEGA3',0,opts[0])
    z,_,_,kk,_=matrix(n,w,'OMEGA3',0,opts[1])
    a=sparse.hstack((a,z[:,base:]),format='csc');keys=np.concatenate((keys,kk[base:]))
    # A moderate cap on *all* masses encourages a simple nearly-integral law.
    c=np.zeros(len(keys));c[0]=1
    r=linprog(c,A_eq=a,b_eq=b,bounds=(0,None),method='highs-ipm',options={'time_limit':240,'threads':1})
    print('proposal',r.status,r.fun,flush=True)
    if not r.success or r.fun>0:return
    x=exact_active(a,b,r.x)
    if x is None or not exact_check(a,b,x,{}):return
    save={str(int(keys[j])):str(v) for j,v in x.items() if v}
    write(BASE/'witnesses/32768_2_OMEGA3_0.json',{'receipt':{'N':n,'W':w,'universe':'OMEGA3','parameter':0,'status':'EXACT','minimum':'0','target_label_queries':0},'x':save,'y':{},'union_generator':opts})
if __name__=='__main__':run()
