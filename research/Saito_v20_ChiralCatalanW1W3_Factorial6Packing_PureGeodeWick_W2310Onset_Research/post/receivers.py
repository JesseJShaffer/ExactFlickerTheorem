"""Independent executables and bounded batch protocol for post-opening observations."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from pathlib import Path
import os,subprocess,time
from post.guard import ROOT

class Receivers:
    def __init__(self,folder):
        self.stack=ExitStack()
        self.threads=int(os.getenv('SAITO_W4_THREADS','6'))
        self.executor=self.stack.enter_context(ThreadPoolExecutor(2))
        def compile(name):
            dest=Path(folder)/name
            subprocess.run(['g++','-O3','-std=c++17','-fopenmp',ROOT/'post'/(name+'.cpp'),'-o',dest],check=True)
            return dest
        with ThreadPoolExecutor(3) as pool:
            exes=list(pool.map(compile,['histogram','nibble','third']))
        def start(exe):
            p=subprocess.Popen([exe,'221000000'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
            self.stack.enter_context(p);self.stack.callback(p.stdin.close);return p
        self.hist=start(exes[0]);self.nib=start(exes[1]);self.third=exes[2]
    def batch(self,nibble,cells,threads=None):
        if not cells:return []
        p=self.nib if nibble else self.hist
        p.stdin.write(f'{len(cells)} {threads or self.threads}\n'+''.join(' '.join(map(str,t))+'\n' for t in cells));p.stdin.flush()
        lines=[p.stdout.readline().strip() for _ in cells]
        if any(not s or s.startswith('ERROR') for s in lines):
            raise ValueError([(c,s) for c,s in zip(cells,lines) if not s or s.startswith('ERROR')])
        return [list(map(int,s.split())) if s!='REJECT' else s for s in lines]
    def close(self):
        self.stack.close()
