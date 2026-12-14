"""Derive an import-pruned, private build tree. No theorem is postulated."""
from pathlib import Path
import re
from hashlib import sha256
from functools import cache
HERE = Path(__file__).resolve().parent
EFT = HERE.parents[1]
LIB = Path.home() / 'VirtualFiles/Lake/NewMagik'
NAMES = ("LcmCollisionGroupingAndLambda2Weights","TwoRegimeLargeLcmPhysicalSplit","BlockPureConservationAndKuramaCapstone")
IMPORTS = re.compile(r'(?m)^(?:public )?import ([\w.]+)')

def replace(m, src):
    name = m.split('.')[-1]
    if name == 'RungContinuity':
        return src.replace('module\n','module\npublic import Mathlib.Data.Rat.Floor\n',1)
    if name == 'ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge':
        return src.replace('public import Goldbach.Research.PairedContinuation.OMCReconciliationViewAndModularFiberAcyclicityBridge\n', '')
    single = {
        'SeventeenVersionPn1AndResidueExtractionBridge': ('factorialAnchorGamma','FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse'),
        'MURCubicConservationAndKuramaPronicLedgerBridge': ('pronicMid','Mathlib.Data.Nat.Basic'),
        'KorialFTDMFilterBank': ('korial','FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor')}
    if name not in single:
        return src
    key, dep = single[name]
    ns, = re.findall('(?m)^namespace ([^\\n]+)', src)
    chunk = src[src.index('def ' + key + ' '):].split('\n\n')[0]
    if key=='pronicMid': chunk=chunk.splitlines()[0]
    imp = ('public import ' + dep + '\n') if dep else ''
    op = ('open ExactFlickerTheorem.' + dep + '\n') if key == 'factorialAnchorGamma' else ''
    return f'module\n{imp}set_option autoImplicit false\nnamespace {ns}\n@[expose] public section\n{op}{chunk}\nend\nend {ns}\n'

def prepare(work):
    assert work.is_relative_to(HERE)
    items = {}
    @cache
    def visit(m):
        f = EFT / (m.replace('.', '/')+'.lean')
        if not f.exists():
            return False
        orig = f.read_text()
        src = replace(m,orig)
        if m.startswith('RiemannHypothesis.'):
            raise ValueError(m)
        subs = [visit(child) for child in IMPORTS.findall(src)]
        if any(subs) or src != orig:
            out = work/f.relative_to(EFT)
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_text(src)
            items[m] = [sha256(s.encode()).hexdigest() for s in (orig,src)]
            return True
        return False
    visit('Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.SquarefreeTailDepthAndFiberMultiplicity')
    for f in HERE.glob('*.lean'):
        for m in IMPORTS.findall(f.read_text()):
            visit(m)
    return items
def link_inputs(dest, fresh, strict):
    # Never traverse a symlink to create a build target.
    def mirror(base, local, keys):
        for f in base.iterdir():
            name = f.name.split(".")[0]
            if strict and name == "RiemannHypothesis":
                continue
            to = local / f.name
            if to.exists() or to.is_symlink():
                continue
            sub = [k[1:] for k in keys if k[0] == name]
            if not sub:
                to.symlink_to(f)
            elif f.is_dir() and all(sub):
                to.mkdir()
                mirror(f,to,sub)
    for root in [LIB / "build/lib/lean", *sorted((LIB / "packages").glob("*/.lake/build/lib/lean"))]:
        mirror(root,dest,[m.split(".") for m in fresh])



def configure(work,strict,mods):
    work.mkdir(parents=True, exist_ok=True)
    items=prepare(work) if strict else {}
    dest=work/'.lake/build/lib/lean'
    dest.mkdir(exist_ok=True, parents=True)
    link_inputs(dest,list(items)+list(NAMES),strict)
    for m in mods:
        (work/(m+'.lean')).write_bytes((HERE/(m+'.lean')).read_bytes())
    roots=', '.join(chr(96)+m for m in list(items)+list(mods))
    (work/'lakefile.lean').write_text('import Lake\nopen Lake DSL\npackage leg350\nlean_lib LegProof where\n  roots := #['+roots+']\n')
    return items
