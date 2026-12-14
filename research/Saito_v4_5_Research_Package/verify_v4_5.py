"""Replay the integrated v4 and v4.5 arithmetic receipts from this directory."""
import subprocess
import sys
from verify_v4 import ROOT, main as replay_base

def main():
    replay_base()
    for name in ('ratchet_shell','ratchet_twist','ratchet_goldbach','ratchet_extra'):
        print(f'Replaying {name}...',flush=True)
        subprocess.run([sys.executable,'-B','run.py'],cwd=ROOT/name,check=True)
    print('All ten track replays passed.',flush=True)

if __name__ == '__main__':
    main()
