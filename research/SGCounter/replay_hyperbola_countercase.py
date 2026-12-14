"""Compile and replay the isolated hyperbola and strip theorems using the cache's Lean."""

import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULES = ('HyperbolaCharacterFold', 'C3RealOffAxisWidening', 'C3PairedOffAxisWidening',
           'C3RealCandidates')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def main():
    libs = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'],
                                   cwd=ROOT, text=True).strip().split(os.pathsep)
    dependency = Path('RiemannHypothesis/Research/DirichletEulerTailGRHBridge.olean')
    obj = next(Path(p) / dependency for p in libs if (Path(p) / dependency).is_file())
    with obj.open('rb') as handle:
        header = handle.read(40)
    if header[:5] != b'olean':
        raise ValueError(f'unrecognized Lean object header in {obj}')
    version = header[7:].split(b'\0', 1)[0].decode()
    env = {**os.environ, 'ELAN_TOOLCHAIN': 'leanprover/lean4:v' + version}
    lean = Path(subprocess.check_output(['elan', 'which', 'lean'], cwd=ROOT, env=env,
                                        text=True).strip())
    pinned = subprocess.check_output(['lean', '--print-prefix'], cwd=ROOT, text=True).strip()
    libs = [str(lean.parent.parent / 'lib/lean') if p == pinned + '/lib/lean' else p
            for p in libs]
    print('Project pin', (ROOT/'lean-toolchain').read_text().strip(), 'cache', version, flush=True)
    with TemporaryDirectory() as tmp:
        env['LEAN_PATH'] = os.pathsep.join([tmp, *libs])
        for module in MODULES:
            src = HERE / (module + '.lean')
            source = src.read_text()
            namespace = re.search(r'^namespace (\S+)$', source, re.MULTILINE).group(1)
            names = [namespace + '.' + n for n in re.findall(r'^theorem (\w+)', source, re.MULTILINE)]
            if not names:
                raise ValueError(src)
            cmd = [lean, '-DwarningAsError=true', '-o', Path(tmp)/(module+'.olean'), src.name]
            subprocess.run(cmd, cwd=HERE, env=env, check=True)
            subprocess.run([lean.with_name('leanchecker'), '-v', module], cwd=HERE, env=env, check=True)
            query = 'import ' + module + '\n' + ''.join('#print axioms ' + n + '\n' for n in names)
            output = subprocess.check_output([lean, '--stdin'], cwd=HERE, env=env, input=query,
                                             text=True)
            matches = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output)
            if [n for n, _ in matches] != names:
                raise ValueError(output)
            for name, raw in matches:
                axioms = {a.strip() for a in raw.split(',') if a.strip()}
                if not axioms <= ALLOWED:
                    raise ValueError((name, axioms))
                print(name, sorted(axioms), flush=True)


if __name__ == '__main__':
    main()
