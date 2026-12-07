"""Physical targets and 4-aligned anchors, selected without census labels."""
base=[720,30030,510510,518400,9699690,10000000,8*9699690]
previous=[120,720,60060,518400,1021020,19399380]
TARGETS=sorted({n+j for n in base for j in (range(0,12,2) if n<=10000000 else (0,2,4))})
def A(E):return max(a for a in previous if 4*a<=E)
if __name__=='__main__':print(' '.join(f'{E} {A(E)}' for E in TARGETS))
