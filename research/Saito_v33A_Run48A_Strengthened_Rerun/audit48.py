"""Key-specific static data-flow audit for the new finite experiment.
This is a scoped audit, not the original Tachikoma transitive W_SET harness.
"""
import ast
from pathlib import Path

class Flow:
    def __init__(self):self.env={};self.keys={};self.return_keys={};self.control=set()
    def dep(self,x):
        if x is None:return set()
        if isinstance(x,ast.Name):return self.env.get(x.id,set())
        if isinstance(x,ast.Subscript) and isinstance(x.value,ast.Name) and isinstance(x.slice,ast.Constant):
            key=(x.value.id,x.slice.value)
            if key in self.keys:return self.keys[key].copy()
        if isinstance(x,ast.Call):
            if isinstance(x.func,ast.Attribute) and x.func.attr=='get' and isinstance(x.func.value,ast.Name) and x.args and isinstance(x.args[0],ast.Constant):
                key=(x.func.value.id,x.args[0].value)
                if key in self.keys:return self.keys[key].copy()
            deps=set().union(*(self.dep(y) for y in x.args),*(self.dep(y.value) for y in x.keywords))
            if isinstance(x.func,ast.Name):deps.add(x.func.id)
            else:deps|=self.dep(x.func)
            return deps
        return set().union(*(self.dep(y) for y in ast.iter_child_nodes(x)))
    def bind(self,x,d):
        d=d|self.control
        if isinstance(x,ast.Name):self.env.setdefault(x.id,set()).update(d)
        elif isinstance(x,(ast.Tuple,ast.List)):
            for y in x.elts:self.bind(y,d)
        elif isinstance(x,ast.Subscript) and isinstance(x.value,ast.Name):
            self.env.setdefault(x.value.id,set()).update(d)
            if isinstance(x.slice,ast.Constant):self.keys.setdefault((x.value.id,x.slice.value),set()).update(d)
    def stmt(self,x):
        if isinstance(x,ast.Assign):
            for t in x.targets:
                self.bind(t,self.dep(x.value))
                if isinstance(t,ast.Name) and isinstance(x.value,ast.Dict):
                    for k,v in zip(x.value.keys,x.value.values):
                        if isinstance(k,ast.Constant):self.keys.setdefault((t.id,k.value),set()).update(self.dep(v))
        elif isinstance(x,ast.AugAssign):self.bind(x.target,self.dep(x.target)|self.dep(x.value))
        elif isinstance(x,ast.Expr) and isinstance(x.value,ast.Call) and isinstance(x.value.func,ast.Attribute):
            call=x.value;target=call.func.value
            if call.func.attr in {'add','append','update','extend','setdefault','discard','remove','pop'}:
                while isinstance(target,ast.Subscript):target=target.value
                self.bind(target,self.dep(call))
        elif isinstance(x,ast.For):
            self.bind(x.target,self.dep(x.iter));old=self.control.copy();self.control|=self.dep(x.iter)
            for s in x.body:self.stmt(s)
            self.control=old
        elif isinstance(x,(ast.If,ast.While)):
            old=self.control.copy();self.control|=self.dep(x.test)
            for s in x.body+x.orelse:self.stmt(s)
            self.control=old
        elif isinstance(x,ast.Return):
            if isinstance(x.value,ast.Dict):
                for k,v in zip(x.value.keys,x.value.values):
                    if isinstance(k,ast.Constant):self.return_keys.setdefault(k.value,set()).update(self.dep(v)|self.control)
            elif isinstance(x.value,ast.Name):
                for (n,k),d in self.keys.items():
                    if n==x.value.id:self.return_keys.setdefault(k,set()).update(d|self.control)
    def run(self,fn):
        for _ in range(5):
            for x in fn.body:self.stmt(x)
        return self.return_keys

def synthetic():
    def go(s):return Flow().run(ast.parse(s).body[0])
    a=go('def f():\n x = native()\n return {"cap": 0, "sidecar": x}')
    b=go('def f():\n x = 0\n x += native()\n return {"cap": x}')
    c=go('def f():\n d={"side":native(),"real":0}\n x=d["real"]\n return {"cap":x}')
    d=go('def f():\n assert native()\n return {"cap":0}')
    e=go('def f():\n d={"cap":0,"side":0}\n d["cap"] += native()\n return d')
    return {'reject_sidecar':'native' not in a['cap'] and 'native' in a['sidecar'],'accept_live_augassign':'native' in b['cap'],'reject_unread_key':'native' not in c['cap'],'reject_assert_only':'native' not in d['cap'],'accept_key_augassign':'native' in e['cap'] and 'native' not in e['side']}

def audit():
    folder=Path(__file__).parent;files=sorted(folder.glob('*.py'));hits=[];nodes=0
    for f in files:
        tree=ast.parse(f.read_text())
        for n in ast.walk(tree):
            nodes+=1
            if isinstance(n,ast.Constant) and isinstance(n.value,float):hits.append([f.name,n.lineno,'float'])
            if isinstance(n,ast.Call):
                name=n.func.id if isinstance(n.func,ast.Name) else n.func.attr if isinstance(n.func,ast.Attribute) else ''
                if name in ('gcd','lcm','sqrt','log','exp'):hits.append([f.name,n.lineno,name])
    tree=ast.parse((folder/'native48.py').read_text());fns={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
    sr=Flow().run(fns['shell_row']);fi=Flow().run(fns['firstwave_row']);tests=synthetic()
    checks={'shell_R_uses_head_slots':'head_slots' in sr.get('R',set()),'shell_floor_uses_hybrid_pairs':'hybrid_pairs' in sr.get('floor',set()),'shell_graph_key_uses_graph_peel':'graph_peel' in sr.get('graph_full',set()),'firstwave_lower_phase_flow':'phase_cells' in fi.get('L_coupled',set()),'firstwave_lower_matching_flow':'owner_matching' in fi.get('L_coupled',set())}
    newer=ast.parse((folder/'rerun48.py').read_text());g={n.name:n for n in newer.body if isinstance(n,ast.FunctionDef)}
    shell=Flow().run(g['shell_rerun']);gb=Flow().run(g['graph_bound']);fi2=Flow().run(g['firstwave_rerun']);pb=Flow().run(g['phase_band'])
    checks.update({'rerun_floor_depends_on_cut':'graph_bound' in shell.get('floor',set()),'cut_depends_on_physical_edge_flow':'edge_cap_flow' in gb.get('cap',set()),'cut_depends_on_raw_source_margins':'phase_margins' in gb.get('cap',set()),'cut_depends_on_multimodular_support':'possible_support' in gb.get('cap',set()),'coupled_prefix_depends_on_phase_band':'phase_band' in fi2.get('L_coupled',set()),'upper_depends_on_constructive_cover':'constructive_cover' in fi2.get('U_constructive',set()),'frame_intersection_depends_on_exact_source_phase':'inverse_prime' in pb.get('first_dead',set())})
    return {'ast_nodes':nodes,'files_scanned':[f.name for f in files],'forbidden_hits':hits,'runtime_gcd_calls_on_carriers':sum(x[2]=='gcd' for x in hits),'synthetic':tests,'producer_key_checks':checks,'scoped_key_liveness_passed':all(tests.values()) and all(checks.values()),'full_upstream_wset_certified':False,'limitations':'Conservative scoped key taint with control joins. Not a proof of exact interprocedural alias liveness or the upstream NFF-LAW-2c+ harness. New graph min-cut is live on the prospective floor; original graph diagnostics are separate. All operation counters are scoped proxies, not machine bit complexity.'}
