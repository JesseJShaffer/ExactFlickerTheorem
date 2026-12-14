"""Run from any directory with python3 -B twist/run.py."""
import argparse
import json
from pathlib import Path
from banks import banks
from common import DISPLAY
from oriented import oriented

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    here=Path(__file__).resolve().parent
    results={'scale':DISPLAY,'finite_bank':banks(),'oriented_semiprime':oriented()}
    receipt=here/'receipt.json'
    if args.write:
        receipt.write_text(json.dumps(results,indent=2)+'\n')
    elif json.loads(receipt.read_text())!=results:
        raise SystemExit('Twist receipt mismatch')
    print('Verified full-bank enclosures, exact small oriented carriers, and six bounded large carriers.')

if __name__=='__main__':
    main()
