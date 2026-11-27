import sys
from core16 import D,R
sys.path.insert(0,str(R/'Python/grh_stage10_research'))
import tower16

def run():
    from weil16 import run as weil
    return dict(tower=tower16.run(),weil=weil())
