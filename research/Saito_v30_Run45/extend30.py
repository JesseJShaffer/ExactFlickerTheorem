"""Conservative finite-B Fejer extension with fixed n=65 tail debit.
No sharp cutoff circle-symbol test. Failed lower certificates are not
identified with counterexamples unless a negative upper-form test passes.
"""
from spectral30 import *
def main():
    data=json.loads((ROOT/'results/spectral.json').read_text());out=[]
    for r in data['rows']:
        if r['B']<360360:continue
        lags=r['lags']['W'];tail=r['cells'][0]['arch_tail_used_ticks'];lo,hi=65,(140-r['support_cells'])//2+1
        assert pd(lags,lo,tail)
        while lo<hi:
            m=(lo+hi+1)//2
            if pd(lags,m,tail):lo=m
            else:hi=m-1
        margin=lower_margin(lags,lo,tail);assert margin>0
        # For real exact matrices in the symmetric interval, upper Loewner
        # envelope non-PD rules out strict PD, but not necessarily negativity.
        upper_nonpd=[]
        for n in (81,97):
            upper_nonpd.append({'n':n,'truncated_form_only':True,'upper_form_non_PD':not w.s10_toeplitz_pd_certified(w.scale_lags_to_boxes(lags[:n],w.BAREISS_W_FALLBACK_SCALE),n,1)})
        out.append({'B':r['B'],'kind':r['kind'],'n':lo,'Leff':rat(lo+1,2),'margin_ticks':margin,'tail_debit_ticks':tail,'upper_form_tests':upper_nonpd})
    save('spectral_extension',{'rows':out,'scope':'largest supported certified dimension under fixed n=65 arch-tail debit and tested box scale; n=81,97 only truncated-form diagnostics, not a full Weil obstruction'})
    print('EXTEND',out,flush=True)
if __name__=='__main__':main()
