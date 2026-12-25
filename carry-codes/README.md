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
