from make_prefix import HERE,proof,begin,finish
from schedule import cores
def write():
    out=[begin.replace('RefactorableWitness','CoreTable'),'open LimitsAndBounds.GPFownershipRules']
    for r,rows in zip((2,3,4),cores):
        def tree(xs):
            if len(xs)==1:return '(.leaf ⟨'+','.join(map(str,xs[0]))+'⟩)'
            l=len(xs)//2
            a=tree(xs[:l])
            b=tree(xs[l:])
            if len(xs)>3:b='\n    '+b
            s=f'(.fork {xs[l-1][0]} {a} {b})'
            if 32<=len(xs)<64:
                tag=f'branch{r}x{xs[-1][0]}'
                out.append(f'def {tag} : CoreTree := {s}')
                return tag
            return s
        t=tree(rows)
        end=50000 if r==2 else 20000
        out += [f'def cores{r} : CoreTree := {t}',
                f'theorem ok{r} : CoreTree.ok {r} 2 {end} cores{r} = true := {proof}']
    out.append('''theorem base_caps (d : ℕ) (h : d ∈ cores4.keys) :
    gpfOf d ≤ (CoreTree.atKey d cores4).g := by
  obtain ⟨_,_,e,g⟩ := CoreTree.read ok4 d h
  have c := g.cap
  rwa [e] at c
''')
    (HERE/'CoreTableValues.lean').write_text('\n'.join(out)+finish)
if __name__=='__main__': write()
