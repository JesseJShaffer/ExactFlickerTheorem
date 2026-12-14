"""Compare two Run 39A cross-check ledgers with row-coordinate diagnostics."""
import argparse
import json
from pathlib import Path

KEYS={'record_gaps_50_floors':('g',),'w210_open_slots_2_to_210':('g',),
      'wave_crossovers_exact':('A',),'canonical_witnesses':('A','p'),
      'nested_subwave_summary':('W','A')}

def keyed(doc):
    result=dict(doc)
    for section,keys in KEYS.items():
        rows=doc.get(section)
        if not isinstance(rows,list):continue
        if not all(isinstance(r,dict) and all(k in r for k in keys) for r in rows):continue
        index={','.join(str(r[k]) for k in keys):r for r in rows}
        if len(index)!=len(rows):raise ValueError(f'duplicate coordinate under {section}')
        result[section]=index
    return result

def differences(a,b,where=''):
    if type(a) is not type(b):
        yield where,a,b
    elif isinstance(a,dict):
        for k in sorted(a.keys()|b.keys()):
            if k not in a or k not in b:yield where+'/'+k,a.get(k,'<absent>'),b.get(k,'<absent>')
            else:yield from differences(a[k],b[k],where+'/'+k)
    elif isinstance(a,list):
        if len(a)!=len(b):yield where+'/length',len(a),len(b)
        for i,(x,y) in enumerate(zip(a,b)):yield from differences(x,y,where+'/'+str(i))
    elif a!=b:yield where,a,b

if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('peer',type=Path);cli.add_argument('--saito',type=Path,default=Path(__file__).with_name('CROSSCHECK_R39A_V21.json'))
    a=cli.parse_args()
    def read(p):
        def pairs(seq):
            version=dict(seq)
            if len(seq)!=len(version):raise ValueError('duplicate JSON key')
            return version
        def noninteger(value):raise ValueError('nonintegral JSON number '+value)
        return json.loads(p.read_bytes(),object_pairs_hook=pairs,parse_float=noninteger,parse_constant=noninteger)
    saito=read(a.saito);other=read(a.peer)
    delta=list(differences(keyed(saito),keyed(other)))
    print(json.dumps({'same_bytes':a.peer.read_bytes()==a.saito.read_bytes(),'difference_count':len(delta),'differences':delta},sort_keys=True))
    raise SystemExit(bool(delta))
