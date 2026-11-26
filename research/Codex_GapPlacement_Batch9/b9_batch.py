#!/usr/bin/env python3
"""Rebuild every selected receipt before opening its independent audit."""
import argparse,sys
sys.dont_write_bytecode=True
from b9_common import verified,audit

def main():
    p=argparse.ArgumentParser()
    g=p.add_mutually_exclusive_group(required=True)
    for key in ('execute','prospective-only','audit','summarize'):
        g.add_argument('--'+key,action='store_true')
    p.add_argument('--topic',nargs='+',choices=['t1a','t1b','t1crt','t1exact','t2','t3','t3width','t1geo','t1spectrum'])
    args=p.parse_args()
    order=['t1a','t1b','t1crt','t1exact','t2','t3','t3width','t1geo','t1spectrum']
    selected=set(args.topic or order)
    if 't1crt' in selected:selected.add('t1a')
    if selected.intersection({'t1exact','t1spectrum'}):selected.add('t1b')
    names=[name for name in order if name in selected]
    if args.execute or args.prospective_only:
        for name in names:verified(name,'freeze')
    if args.execute or args.audit:
        for name in names:verified(name,'rebuild')
        for name in names:audit(name)
    if args.summarize or (args.execute and not args.topic):
        from b9_report import summarize
        summarize()
if __name__=='__main__':main()
