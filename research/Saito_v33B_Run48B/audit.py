"""Scoped key-sensitive checks and explicit fail-closed acceptance."""
import ast
from pathlib import Path
# Reuse the v33A static dependency checker; conservative, not full alias analysis.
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

def run():
    hits=[];files=sorted(Path(__file__).parent.glob('*.py'));n=0
    for f in files:
        for x in ast.walk(ast.parse(f.read_text())):
            n+=1
            if isinstance(x,ast.Constant) and isinstance(x.value,float):hits.append([f.name,x.lineno,'float literal'])
            if isinstance(x,ast.Call):
                nm=x.func.id if isinstance(x.func,ast.Name) else x.func.attr if isinstance(x.func,ast.Attribute) else ''
                if nm in ('gcd','lcm','sqrt','log','exp'):hits.append([f.name,x.lineno,nm])
    tests=synthetic();assert all(tests.values())
    def keyflow(file,fn,key,dep):
        t=ast.parse((Path(__file__).parent/file).read_text());f=next(x for x in t.body if isinstance(x,ast.FunctionDef) and x.name==fn)
        return dep in Flow().run(f).get(key,set())
    live={'gb_floor_source_rows':keyflow('goldbach.py','run_one','floor','source_rows'),'gb_symbolic_credit':keyflow('goldbach.py','run_one','symbolic_credit','symbolic_pair'),'wave_L_band':keyflow('wave.py','macro','L','band'),'shell_floor_cut':keyflow('shell.py','project','floor','edge_cap_flow')}
    return {'files_scanned':[f.name for f in files],'ast_nodes':n,'forbidden_calls_or_literals':hits,'synthetic_key_and_augassign_controls':tests,'scoped_producer_key_checks':live,'full_transitive_wset_certified':False,'scope':'Scoped static return-key taint; no claim of complete alias/call-graph liveness. Analytic physical spectral track blocked.'}
