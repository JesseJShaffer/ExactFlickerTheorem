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

def run(P,baseline):
    import shell,common,flow
    counts=Counter()
    def value(v,n):counts['explicit_events']+=n;return v
    def iterate(it):
        for x in it:counts['explicit_events']+=1;yield x
    def instrument(module,fnames):
        ns=dict(vars(module));ns.update(_meter_value=value,_meter_iter=iterate)
        tree=ast.parse(Path(module.__file__).read_text())
        nodes=[Instrument().visit(n) for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in fnames]
        tree=ast.Module(body=nodes,type_ignores=[]);ast.fix_missing_locations(tree);exec(compile(tree,module.__file__,'exec'),ns);return ns
    c=instrument(common,{'root','ceildiv','prod'});f=instrument(flow,{'edge_cap_flow'})
    n=instrument(shell,{'least','rough_support','ranges','verify_macro_cap','project'});n.update({k:c[k] for k in ('root','ceildiv','prod')});n['edge_cap_flow']=f['edge_cap_flow']
    r=n['project'](1000000,P,False)
    assert (r['floor'],r['raw'],r['owned'],r['residual_edges'])==(baseline['floor'],baseline['raw'],baseline['owned'],baseline['residual_edges'])
    return {'explicit_events':counts['explicit_events'],'same_output':True,'scope':'Executed AST explicit operators, comparisons, loop iterations and selected call events; opaque builtin and bit complexity not expanded. Shared prime-bank generation separate. No comparison as exact Tachikoma primitive cost.'}
