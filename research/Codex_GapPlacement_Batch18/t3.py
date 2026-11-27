from core18 import *
from screen18 import scan
from boundary18 import endpoints
from abel18 import test
from weil18 import run as frames
from census18 import run as census

def run():
    s=scan();rows=s['records']
    for r in rows:r['boundary']=endpoints(r);r['abel']=test(r)
    return dict(screen=s,census=census(s["cap"],rows),weil=frames(rows))

NATIVE=['b18_screen','b18_abel','b18_census','b18_point']
