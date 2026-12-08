"""Replay all declared finite outputs from source and frozen input lags."""
from native import *
from controls import run_controls
from advance import pronic
from count_only_probe import run_count_only
from bilateral import bilateral
from spectral import run_spectral
from erh import run_erh
from audit import run_audit

def main():
    # The head-only probe runs before the full source bank is constructed.
    run_count_only()
    bank=prime_bank(1000005)
    run_controls(bank)
    save('pronic',pronic(bank))
    bilateral(prime_bank(20000))
    run_spectral(prime_bank(27720))
    run_erh(prime_bank(20000))
    run_audit(bank)
    from crosscheck import assemble
    assemble()
if __name__=='__main__':main()
