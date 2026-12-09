import ast
from pathlib import Path
from meter48 import Instrument,metered_namespace

def build():
    ns,counts,current=metered_namespace()
    tree=ast.parse(Path(__file__).with_name('rerun48.py').read_text())
    tree.body=[x for x in tree.body if not (isinstance(x,ast.ImportFrom) and x.module=='native48')]
    wanted={'clipped_source_pairs','phase_margins','possible_support','edge_cap_flow','graph_bound','shell_rerun'}
    tr=Instrument()
    for i,x in enumerate(tree.body):
        if isinstance(x,ast.FunctionDef) and x.name in wanted:tree.body[i]=tr.visit(x)
    ast.fix_missing_locations(tree);exec(compile(tree,'rerun48_metered','exec'),ns)
    return ns,counts,current
