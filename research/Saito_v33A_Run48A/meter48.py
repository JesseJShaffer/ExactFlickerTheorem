"""Exact executed explicit-operator/event counter for the Python shell evaluator.
Not a CPU, bit-cost, or historical Run47 counter. Shared bank generation separate.
"""
import ast
from collections import Counter
from pathlib import Path

class Instrument(ast.NodeTransformer):
    def wrap(self,node,cost=1):
        return ast.copy_location(ast.Call(func=ast.Name(id='_meter_value',ctx=ast.Load()),args=[node,ast.Constant(cost)],keywords=[]),node)
    def visit_BinOp(self,node):return self.wrap(self.generic_visit(node))
    def visit_UnaryOp(self,node):return self.wrap(self.generic_visit(node))
    def visit_Compare(self,node):
        # Chain comparisons charged conservatively as their full number of tests.
        return self.wrap(self.generic_visit(node),len(node.ops))
    def visit_AugAssign(self,node):
        node=self.generic_visit(node)
        tick=ast.Expr(value=ast.Call(func=ast.Name(id='_meter_value',ctx=ast.Load()),args=[ast.Constant(None),ast.Constant(1)],keywords=[]))
        return [node,ast.copy_location(tick,node)]
    def visit_Subscript(self,node):
        node=self.generic_visit(node)
        return self.wrap(node) if isinstance(node.ctx,ast.Load) else node
    def visit_Call(self,node):
        node=self.generic_visit(node)
        if isinstance(node.func,ast.Name) and node.func.id in {'len','min','max','divmod','bool','int','set','list','dict','sorted','sum','range','next','iter','tuple','all','any'}:
            return self.wrap(node,2 if node.func.id=='divmod' else 1)
        if isinstance(node.func,ast.Attribute):return self.wrap(node)
        return node
    def visit_For(self,node):
        node=self.generic_visit(node)
        tick=ast.Expr(value=ast.Call(func=ast.Name(id='_meter_value',ctx=ast.Load()),args=[ast.Constant(None),ast.Constant(1)],keywords=[]))
        node.body.insert(0,ast.copy_location(tick,node));return node
    def visit_While(self,node):
        node=self.generic_visit(node)
        tick=ast.Expr(value=ast.Call(func=ast.Name(id='_meter_value',ctx=ast.Load()),args=[ast.Constant(None),ast.Constant(1)],keywords=[]))
        node.body.insert(0,ast.copy_location(tick,node));return node
    def visit_comprehension(self,node):
        node=self.generic_visit(node)
        node.iter=ast.Call(func=ast.Name(id='_meter_iter',ctx=ast.Load()),args=[node.iter],keywords=[]);return node

def metered_namespace():
    path=Path(__file__).with_name('native48.py');tree=ast.parse(path.read_text())
    scope={'bisect_left','bisect_right','root','ceildiv','ipow','windows','head_slots','qclip','direct_pairs','slope_bounds','quadratic_arcs','full_head_arc_mask','hybrid_pairs','factor_from_pairs','graph_peel','shell_row','inverse_prime'}
    t=Instrument()
    for i,node in enumerate(tree.body):
        if isinstance(node,ast.FunctionDef) and node.name in scope:tree.body[i]=t.visit(node)
    ast.fix_missing_locations(tree)
    counts=Counter();current=['setup'];ns={'__name__':'native48_metered'}
    def value(v,n):counts[current[0]]+=n;return v
    def iterate(it):
        for x in it:
            counts[current[0]]+=1;yield x
    def stage(name):current[0]=name;return name
    ns.update(_meter_value=value,_meter_iter=iterate)
    exec(compile(tree,str(path),'exec'),ns);ns['stage']=stage
    return ns,counts,current
