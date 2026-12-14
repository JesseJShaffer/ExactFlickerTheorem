import json,sys
src,dst=sys.argv[1:]
lines=[list(map(int,line.split())) for line in open(src)]
bits,n,l,p=lines[0]
blocks=[]
for k,*a in lines[3:]:
    assert len(a)==k*k
    blocks.append([a[i*k:(i+1)*k]for i in range(k)])
assert len(lines[1])==n and len(lines[2])==l and len(blocks)==p
json.dump(dict(bits=bits,x=lines[1],y=lines[2],Y_factors=blocks),open(dst,'w'))
