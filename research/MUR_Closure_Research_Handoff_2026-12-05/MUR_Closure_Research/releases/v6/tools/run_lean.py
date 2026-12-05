"""Run this supplement against a configured Lean project or the captured runtime.

Set MUR_V6_PROJECT to an existing project pinned to Lean 4.36.0 and the
Mathlib revision in the verification receipt. No kernel copy is required.
The original verification environment is also supported when present.
"""
from pathlib import Path
import os
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
RUNTIME = Path(os.environ.get('MUR_V6_RUNTIME', str(ROOT.parent / 'reciprocal_work/runtime')))
env = dict(os.environ)
if os.environ.get('MUR_V6_PROJECT'):
    PROJECT = Path(os.environ['MUR_V6_PROJECT']).resolve()
else:
    PROJECT = RUNTIME / 'mathlib4'
    if not PROJECT.is_dir():
        raise SystemExit('Set MUR_V6_PROJECT to an existing pinned Lean project.')
    env['PATH'] = str(RUNTIME / 'lean-4.36.0-linux/bin') + os.pathsep + env['PATH']
env['LEAN_PATH'] = str(ROOT) + (os.pathsep + env['LEAN_PATH'] if env.get('LEAN_PATH') else '')
env['LEAN_NUM_THREADS'] = '2'
if hasattr(os, 'sched_getaffinity'):
    os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:6])
args = sys.argv[1:]
if not args or args[0].startswith('-') or args[0].endswith('.lean'):
    args.insert(0, 'lean')
if args[0] == 'lean' and '-R' not in args:
    args[1:1] = ['-R', str(ROOT)]
raise SystemExit(subprocess.run(['lake', 'env', *args], cwd=PROJECT, env=env).returncode)
