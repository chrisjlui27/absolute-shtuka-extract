# Carlitz-type model: where Mason–Stothers' derivative goes

Lean 4.36.0, Mathlib v4.36.0 only. 12 theorems in `src/CarlitzDerivative/Basic.lean`, standard axioms only (`check-output.txt`), no `sorry`.

Build: `lake exe cache get` inside `.lake/packages/mathlib`, then `lake build`; `lake env lean Check.lean` prints the axioms.

Memo and scripts: `report/` (`carlitz-derivative-memo.md`; `e1_elimination.py` needs `sympy python-flint`, `e2_global_forms.py` needs `python-flint`).

Result: in equal characteristic the Frobenius configuration survives and the additive carry vanishes; the release's elimination then fails exactly as for jets, and the Carlitz-derivative Mason route gives no inequality. The derivative is the carry (the swap half's defect, priced by clause 4), not the torus/dlog half.
