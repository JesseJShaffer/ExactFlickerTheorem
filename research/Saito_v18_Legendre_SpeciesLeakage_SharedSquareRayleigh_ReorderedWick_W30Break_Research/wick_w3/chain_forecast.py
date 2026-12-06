from common import *
import sys
def run(n,w):
    out=[];first=[None]*3
    with subprocess.Popen([binary('chain'),str(n),str(w),'1','560'],stdout=subprocess.PIPE,text=True) as engine:
        for line in engine.stdout:
            m,*scores=map(int,line.split())
            out.append([m,*scores])
            for i,v in enumerate(scores):
                if v>0 and first[i] is None:first[i]=dict(M=m,head=n+m,Q=2*n*m+m*m,score=v)
            if all(first):
                engine.terminate();break
    assert all(first)
    return dict(N=n,W=w,first=dict(zip(NAMES,first)),all_integer_M=out,target_label_queries=0)
def main():
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(2) as ex:
        rows=list(ex.map(lambda w:run(32768,w),(1,6)))
    dump(ROOT/'forecasts/F6.json',dict(id='F6',scope='MULTI_SHELL_CHAIN(M)',evidence_class='PROSPECTIVE_SEALED',target_label_queries=0,rows=rows))
if __name__=='__main__':main()
