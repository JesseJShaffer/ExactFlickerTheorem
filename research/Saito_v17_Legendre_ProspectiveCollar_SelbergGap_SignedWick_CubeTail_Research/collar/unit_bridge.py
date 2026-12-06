from bridge import *
def run():
    ans=[]
    src=json.loads((ROOT/'receipts/selberg_majorants.json').read_text())['unit_wheel_bridge']
    budgets={(r['N'],r['base']):int(r['B_safe_unit_rail_lower_ticks_2^-66']) for r in src}
    for n in [128,256,512,1024,2048]:
      for w in [2,6]:
        B=Fraction(budgets[n,w],QLOG)
        for k,p in [('BUF',4),('SYM',16)]:
            f=BASE/'witnesses'/f'{n}_{w}_{k}_{p}.json'
            law=read_primal(f);obj=Fraction(json.loads(f.read_text())['receipt']['minimum'])
            c=sum(v*Fraction(log_interval(n*n,-s)[0],SCALE) for s,v in law.items() if s<0)
            ans.append({'N':n,'W':w,'universe':k,'parameter':p,'incidence_min':str(obj),'required_unit_rail_budget':str(B),'witness_lower_charge':str(c),'status':'EXACT_UNCHANGED' if c>=B else 'INCUMBENT_DOES_NOT_CERTIFY_EQUALITY'})
    (BASE/'unit_bridge.json').write_text(json.dumps(ans,separators=(',',':'))+'\n')
    return ans
if __name__=='__main__':print([r['status'] for r in run()])
