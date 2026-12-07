"""Recover four ordinary-wave selectors before intersecting their physical supports."""
import gzip
import numpy as np

def decode_columns(path,cols,which):
    count=999999
    selected={}
    with gzip.open(path,'rb') as f:
        for j in range(cols):
            planes=f.read(count*4)
            if len(planes)!=count*4:raise ValueError('Truncated selection stream')
            if j in which:
                vals=np.frombuffer(planes,np.uint8).reshape(4,count).T.copy().view('<u4').reshape(-1)
                selected[j]=np.cumsum(vals,dtype='<u4')
        if f.read(1):raise ValueError('Excess selection bytes')
    return selected

def stage(root,out):
    physical=decode_columns(root/'w1/physical_by_shell.u32d.gz',36,(30,32))
    forecast=decode_columns(root/'w1/source_by_shell.u32d.gz',48,(27,35))
    np.column_stack((physical[30],physical[32],forecast[27],forecast[35])).astype('<u4').tofile(out)
