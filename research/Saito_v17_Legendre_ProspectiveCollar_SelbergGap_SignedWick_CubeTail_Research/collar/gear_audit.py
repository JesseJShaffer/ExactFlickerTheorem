"""Extend certified cap brackets by legal-law inclusion and positive incidence."""
from cap_check import *
from receiver import interval
def audit():
    controls=run();rows=[]
    for n,w in [(8192,2),(32768,6)]:
      for kind,p in [('OMEGA3',0)]+[('SYM',p) for p in (16,32,64)]+[('BUF',p) for p in (1,4,16)]:
        minf=BASE/'witnesses'/f'{n}_{w}_{kind}_{p}.json'
        assert minf.exists()
        inc=F(json.loads(minf.read_text())['receipt']['minimum']);cell={'N':n,'W':w,'universe':kind,'parameter':p}
        if inc>0:
            cell.update(status='INFINITE_UNCAPPED',incidence_min=str(inc))
        else:
            origin='OMEGA3' if kind=='OMEGA3' else 'BUF'
            lo,hi,_=interval(n,kind,p)
            if origin=='BUF':
                al,ah,_=interval(n,'BUF',4);assert lo<=al<=ah<=hi
            receipt=next(c for c in controls if (c['N'],c['universe'])==(n,origin))
            assert all(int(z)<2*QLOG for z in receipt['upper_ticks66'].values())
            cell.update(status='FINITE_BELOW_TWO',lower_ticks66=receipt['common_lower_ticks66'],upper_ticks66=receipt['upper_ticks66'],certificate_origin=origin)
        rows.append(cell)
    (BASE/'gear_coverage.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
    return rows
if __name__=='__main__':print(len(audit()))
