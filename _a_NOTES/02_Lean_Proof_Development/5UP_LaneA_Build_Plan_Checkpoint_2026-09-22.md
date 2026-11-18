# 5UP / MUR / 5iBER — Lane A Build Plan Checkpoint

**Date:** 2026-09-22  
**Status:** Lane A initiated  
**Source architecture:** Step 1 V4 — factorial first-owner / exponent-fiber bridge  
**Primary goal:** Build the deterministic factorial-to-derived-generator-to-primorial bridge in pure arithmetic before testing exponent-fiber refinements against MUR.

---

## 1. Three-Lane Architecture

### Lane A — Proof-critical factorial → primorial bridge

Priority path:

\[
\boxed{
\text{integer domain}
\rightarrow
\text{first ownership}
\rightarrow
\text{disjoint owner layers}
\rightarrow
\sqrt n\text{ composite coverage}
\rightarrow
\text{survivors}
\rightarrow
\text{derived generator set}
\rightarrow
\text{primorial}
\rightarrow
\text{existing CRT}
}
\]

This lane is pure finite arithmetic and should not depend on empirical data.

### Lane B — Exponent fibers / MUR refinement

After Lane A is compiled:

\[
\boxed{
\text{first owner}
\times
\text{vertical exponent fiber}
}
\]

Research whether the added vertical information yields a useful injection or exact disjoint accounting refinement for the current MUR obstruction problem.

Empirical work, if used, should be exhaustive finite theorem-discovery/falsification rather than statistical sampling.

### Lane C — Supporting factorial coordinate geometry

Retain but do not put on the proof-critical path:

- factorial magnitude pillar;
- factoradic / factorial-wave address;
- factorial divisor pillar;
- factorial multiplier;
- modular addition transport;
- modular multiplication transport;
- quotient-1 outer shell.

---

## 2. Lane A Gates

### Gate A — Arithmetic partition

Define relational first ownership and prove:

\[
\operatorname{IsFirstOwner}(m,d)
\]

is unique in `d`.

Then prove pairwise disjointness:

\[
d\ne e
\Rightarrow
E_d(n)\cap E_e(n)=\varnothing.
\]

### Gate B — Generator emergence

Prove:

\[
\boxed{
E_d(n)\ne\varnothing
\iff
\operatorname{Nat.Prime}(d)
}
\]

for the appropriate bounds.

`Nat.Prime` is a theorem-level characterization, not part of the construction.

### Gate C — Square-root coverage and survivors

Prove every composite \(m\le n\) is owned by a stage at or below \(\sqrt n\).

Then characterize the survivor set after all stages through \(\lfloor\sqrt n\rfloor\):

\[
\boxed{
S_{\rm surv}(n)
=
\{p:\sqrt n<p\le n,\ p\text{ prime}\}.
}
\]

### Gate D — Derived generator set / primorial

Define

\[
G_{\rm derived}(n)
=
G_{\rm low}(n)\cup S_{\rm surv}(n)
\]

and prove equality with the ordinary finite prime set:

\[
\boxed{
G_{\rm derived}(n)
=
(\operatorname{Icc}2n).\operatorname{filter}(\operatorname{Nat.Prime}).
}
\]

Then the product equality giving the primorial follows.

### Gate E — Existing CRT adapter

Show the derived generator set can be substituted into the existing prime-generator / `crtOrbitPeriod` interface without changing downstream arithmetic.

Do not modify the current FiberSpace theorem spine until this adapter compiles.

---

## 3. Empirical Data Decision

### Not required for Lane A

The following should be proved directly:

- first-owner uniqueness;
- pairwise disjointness;
- nonempty stage iff prime;
- square-root coverage of composites;
- survivor characterization;
- derived generator equality;
- primorial reconstruction.

No empirical campaign is needed.

### Potentially useful after Lane A

Use exact finite experiments only to investigate whether:

\[
\boxed{
\text{owner}+\text{exponent fiber}
}
\]

provides a stronger injection / capacity bound for MUR.

Record exact states such as:

\[
(x,\operatorname{owner}(x),v_{\operatorname{owner}(x)}(x),
\text{other exponent incidences},
\text{MUR first owner}).
\]

The experiment is for theorem discovery or falsification; any useful pattern must later be stated exactly and proved.

---

## 4. Lean Design Choice for Gate A

Start relationally rather than defining a minimum function immediately:

```lean
def IsFirstOwner (m d : ℕ) : Prop :=
  2 ≤ d ∧
  d ∣ m ∧
  ∀ j, 2 ≤ j → j < d → ¬ j ∣ m
```

Then define:

```lean
def firstOwnerLayer (n d : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter (fun m => IsFirstOwner m d)
```

Advantages:

- no finite-minimum API needed in the first module;
- uniqueness is an elementary divisibility argument;
- disjointness follows immediately from uniqueness;
- later we can prove equivalence with `Nat.minFac` under the appropriate hypotheses without making `minFac` the conceptual definition.

---

## 5. First Lean Milestone

File:

`FactorialFirstOwnerDefs.lean`

Initial targets:

1. `IsFirstOwner`
2. `firstOwnerLayer`
3. `isFirstOwner_unique`
4. `firstOwnerLayer_disjoint`

Once this compiles in the current Third Run / FiberSpace kernel, Gate A can be extended with owner existence for composite values and then Gate B.

---

## 6. Current Build Policy

Final project requirements remain:

- no project `sorry`;
- no project-added axioms;
- no proof-closing `decide`;
- no `native_decide`;
- empirical results do not enter the proof spine without an exact theorem;
- preserve the current CRT / FiberSpace kernel until adapter theorems compile.

---

## 7. Immediate Next Action

Compile:

```bash
lake build FactorialFirstOwnerDefs.lean
```

If successful, continue Gate A with:

\[
\boxed{
\operatorname{IsFirstOwner}(m,d)
\iff
d=\operatorname{Nat.minFac}(m)
}
\]

under suitable hypotheses, or directly prove the composite-owner existence theorem needed for square-root coverage.
