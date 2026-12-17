from pathlib import Path
import sys,math,subprocess
root=Path(sys.argv[1])
sys.path.insert(0,str(root/'research/LegendreHardeningLab_v364'))
from eft_set_spec import recursive_prime_wave_bank
for w,ceiling in [(2,150),(6,1000),(24,200000),(30,250000),(120,1300000000),(210,88000000000)]:
    T=ceiling//w
    P=recursive_prime_wave_bank(math.isqrt((T+2)*w-1))
    subprocess.run(['./projection',str(w),str(T)],input=' '.join(map(str,P)),text=True,check=True)
