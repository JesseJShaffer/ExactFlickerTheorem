"""Full deterministic research replay. Inputs remain read-only."""
import hashlib
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parent
assert hashlib.sha256((ROOT/'PLAN.json').read_bytes()).hexdigest()=='c184146202d8b75cb3375fbab9e5409bbfa225c87832b202e8c21ca2bc763437'
assert sys.dont_write_bytecode, 'Use python3 -B replay.py'
import strips, prefix30, bilateral30, spectral30, extend30, contour30, erh30, controls30, audit30
if __name__=='__main__':
    for module in (strips,prefix30,bilateral30,spectral30,extend30,contour30,erh30,controls30,audit30):module.main()
