# carry-codes

Lean check that the single carry at three sites (the smallest instance of the ℓ-adic Bini lemma (SD), ℓ = 2) reduces to a statement about **two** binary codes (Dec 25 2026, thread "Attack the l-adic Bini lemma"). Memo: `research/bini-attack/bini-attack-memo.md` in the project files.

| Lean name | statement |
|---|---|
| `relift` | if `P = span p ⊆ (ℤ/4)^N` is saturated (every element with even coordinates is twice an element) and `2·τ(pⱼ w) = 0` for all j, there is `δ` with `τ(q (w + 2δ)) = 0` for every `q ∈ P` |
| `three_site_of_two_code` | if `span{uᵢ ∘ vⱼ}` is saturated and `2·τ(uᵢ vⱼ w_h) = 0`, then `w_h` re-lifts to `w_h + 2δ_h` with `τ(uᵢ vⱼ (w_h + 2δ_h)) = 0` in ℤ/4: the third site is free |
| `tensor_coord_eq_dot` | coordinates of `Σₙ ãₙ⊗b̃ₙ⊗c̃ₙ` are the pairings `τ(ũᵢ ṽⱼ w̃_h)` of the coordinate codes |
| `TwoCodeLift` | the two-code statement (T2), as a `Prop`: any two families of F₂-vectors have lifts whose Schur-product span is saturated |
| `no_lift_mod4` (`Counterexample.lean`) | the 49-term Fano dependency `Σ a⊗c⊗d = 0` in 𝔽₂³⊗𝔽₂⁷⊗𝔽₂⁷ has no lift mod 4 (certificate: `Φ(x,y,z) = Σ_p (x·p) y_p z_p`, singular at every point, values sum to 18 ≡ 2 mod 4) |
| `not_twoCodeLift` | `¬ TwoCodeLift`: the coordinate codes of those 49 points (N = 49, 3 and 7 words) are a counterexample |

So `TwoCodeLift → single carry at three sites`. **Update (Dec 25, thread "Prove the two-code lifting statement"): both are false.** `Counterexample.lean` proves `no_lift_mod4` and `not_twoCodeLift` from the Fano-plane configuration. Memo: `research/two-code-lift/two-code-lift-memo.md` in the project files.

Lean 4.34.1, Mathlib `d13f23b` (same pin as the root package). Build: `lake build` (1,372 jobs with the Mathlib cache; `lake exe cache get` inside `.lake/packages/mathlib`). Axioms: `lake env lean Check.lean`, output in `check-output.txt` (only `propext`, `Classical.choice`, `Quot.sound`; no `sorry`).

## Carry cost: obstructions do not compound (Dec 25, `BoundedCost.lean`)

- `Cost.no_lift_of_cert`: the certificate argument of `no_lift_mod4` for any sizes and any form.
- `Cost.TwoPlanes`: two Fano planes in PG(3,2) sharing a line. Each alone has no lift mod 4
  (`plane1_no_lift`, `plane2_no_lift`); their sum (84 terms after cancelling 7 common pairs)
  lifts (`twoPlanes_lift`).
- `Cost.ShareX`: two Fano copies sharing the first factor have no lift (`shareX_no_lift`), but one
  extra term `2·(x⊗y⊗z)` fixes both (`shareX_one_term`).
Build: ~5 min for this file (`decide +kernel` on 84–98 term sums).

## General carry cost bound and depth 2 (Dec 25, `SliceCost.lean`, `Depth2.lean`)

- `Slice.two_site`: a two-site dependency `Σ bₙ⊗cₙ = 0` over F₂ lifts mod 4 (lift a basis of the
  row space; `saturated_of_linearIndependent` + `relift`), with `βₙ = 0` where `bₙ = 0`.
- `Slice.slice_cost`: slicing the first factor, the 0/1 lifts of any one-carry dependency sum to
  twice a sum of `2·Σₙ wt(aₙ)` rank-one terms mod 4.
- `Slice.cost_le_two_mul`: `CostLE a b c (2·r·N)`: the cost is at most `2·r·N` when the first factor
  is `F₂^r`. Linear per term whenever one factor is narrow.
- `Cost.TwoPlanes.twoPlanes_lift_mod8` (+ `mod8_reduce`): the 84-term two-plane dependency lifts
  mod 8, so its depth-2 carry is free.
Memo: `research/carry-cost-bound/carry-cost-bound-memo.md` in the project files.

- `Depth4.lean` (Dec 25, thread "Separate the two carry-cost readings"): explicit rank-one lifts of the 84-term two-plane dependency mod 2^10 (`twoPlanes_lift_mod1024`, `mod1024_reduce`). With the Hensel–Newton argument in `research/carry-readings/` (project files) this shows its carries at every depth are free.

## Matrix-space form of the carry (Dec 25, `MatrixSpace.lean`, thread "Bound Fano pieces to get a carry cost")

- `MatrixSpace.flatten_lift`: flatten a dependency `Σ Aₙ⊗Cₙ⊗Dₙ = 0` along `(A, C)`. If a saturated
  ℤ/4-submodule reducing into `W = span{Aₙ⊗Cₙ}` contains rank-one lifts of all `Aₙ⊗Cₙ`, the third
  factor re-lifts so that the dependency lifts mod 4. Any sizes.
- `MatrixSpace.not_LStar_fano`: the matrix-space conjecture L\* (carry-readings) is false: the
  Fano space `W ⊂ 𝔽₂^{3×7}` (dim 14) has no such lift for its 49 rank-one points.
- `MatrixSpace.cost_le_codim`: if `q` rank-one matrices span `𝔽₂^{s×t}` modulo `W = span{bₙ⊗cₙ}`,
  the cost is at most `q` (`Slice.CostLE a b c q`).
Memo: `research/carry-cost-universal/carry-cost-universal-memo.md` in the project files; scripts in
`scripts/carry-cost-universal/`.
