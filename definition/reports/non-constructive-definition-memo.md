# The non-constructive Definition, written down and checked in Lean

*Dec 22 2026. Thread "Write the non-constructive Definition in Lean". Lean: extract repo, package `definition/` (requires Sernau's `lsernau/abc-lean` @ `6b1a33c` by git). Sources read: Sernau's `src/New/Model/{Adelic,Gaussian}`; mirefek's extract; our explicit-cone and Gaussian-law memos.*

*Labels: **(Lean)** compiled, standard axioms; **(code)** read in Sernau's sources; **(paper)** argument written here, not formalised.*

## 0. Bottom line

1. **Candidate Definition.** Over a number field K, an *absolute shtuka* (non-constructive candidate) is a **Schmidt datum with a Gaussian layer**:
   - a global log volume J of labelled matrices over K: convex, homogeneous, with Chernoff's upper tail;
   - for each prime 𝔭 a local log volume Δ_𝔭 over the algebraic integers that sees ord_𝔭;
   - Hadamard's bound with no error: 0 ≤ Σ_{𝔭∈P} w_𝔭 (J − Δ_𝔭)(v) ≤ Σ_j log(mass of row j) for integral surjective v;
   - **plus one field, the Gaussian layer:** for a profile x of variance 12, M(r) = J((1 1); (x,1),(0,r)), which plays E max(X+1, r), drops by at least e⁻⁵ between r = 0 and r = −5. In words, the variable X is not zero.

   Schmidt's classical model is this datum with J(v,β) = max_I Σ_{i∈I} βᵢ and Δ_𝔭(v,β) = max_I (Σ βᵢ − ord_𝔭 det v_I), which ignore the profiles. **(paper, §3)**
2. **It gives the geometry (Lean).** `nonempty_adelicModel`: datum + layer ⇒ an `AdelicModel K`, Sernau's 15-field form of AGG (the refactor's counterpart of our extract's `ArithmeticGaussianGeometry`). The proof is Sernau's step 4 with step 3's existence theorem replaced by the hypothesis. The normalisation ‖F(fair coin)‖² = log 2 is not an input: the model rescales by `normalizingFactor`, which the layer makes positive.
3. **Nothing added or dropped (Lean).** `localLogVolumeFamilyEquiv`: datum + layer ≃ Sernau's `LocalLogVolumeFamily K`, by `rfl`. So the candidate is exactly the interface between Sernau's existence half (steps 1–3) and everything after it.
4. **abc needs nothing else from steps 1–3 (Lean closure check, not a theorem).** In the closure of `Theorems.abc` (108,605 constants) there are 1,897 constants from the existence modules (seed, geodesic functional, ranks, invariant mean, step-3 main). With `LocalLogVolumeFamily.nonempty` made opaque, **none** remain except the 6 constants of the structure itself. So: **(∀ number fields K, ∃ Schmidt datum with a Gaussian layer) ⇒ abc**, by the rest of Sernau's tree, with standard axioms.
5. **The layer is exactly the non-classical part (Lean).** `not_gaussianLayer_of_profileBlind`: any datum whose J ignores profiles has no layer. The proof uses only the first rule of a log volume: a constant column of shift r ≤ 1 adds nothing to a constant column of shift 1, so M(0) = M(−5) = 1 (`pairLogVolume_const`). Schmidt's classical datum is profile-blind, so it satisfies every field but this one.
6. **Not vacuous (Lean).** `exists_gaussianLayer`: Sernau's steps 1–3 give such a datum over every number field, by contradiction + duality, Tychonoff and a Markov–Kakutani mean. No explicit one is known (explicit-cone memo: it would need an explicit non-tree spectral point).

**One-line statement.** The Definition, non-constructively, is "Schmidt's log volumes, deformed so that profiles are seen": the classical arithmetic (Hadamard + product formula + ord_𝔭) is untouched, and the single new demand is that J tell a Gaussian variable from a constant.

## 1. Why this cut, and not AGG's 34 fields

- Our extract's `ArithmeticGaussianGeometry` (Sutherland archive) builds the Gaussian law in (`chain`, `normal`) and carries residue geometries `res P` with their own Gaussian layers. There the "layer" is spread over ~20 fields and is not separable from the arithmetic.
- Sernau's refactor has the two halves meet at one structure, `LocalLogVolumeFamily K` **(code: `AdelicModel.nonempty` is `obtain ⟨h⟩ := LocalLogVolumeFamily.nonempty K` followed by a construction from h)**. All of steps 1–3 lives on one side, all of steps 4–8 on the other.
- The explicit-cone memo's 14/15 count was at the `AdelicModel` level (classical W = ℚ, F = 0, Schmidt height; fails `norm_sq_eq`). One level down, at the log-volume level, the same picture is sharper: the classical datum fails exactly one field, and that field is where the normalisation comes from.
- No bridge from `AdelicModel` to the archive's AGG is attempted: the archive's `normal` (exact bivariate Gaussian law) is not derivable from the refactor's fields (Gaussian-law memo).

## 2. Where non-degeneracy is used in step 4 (code)

`le_pairLogVolume_sub` has one direct use, `GaussianLogVolume.variance_le` (siteVariance ξ ≤ 2¹⁸ ‖F(g·ξ)‖²). That feeds three places:
- `norm_filtration_coin_pos` ⇒ `normalizingFactor` > 0 ⇒ the model's `norm_sq_eq` (**normalisation**);
- `steps_model` (scaling by c is onto) ⇒ `dense_isDefinableFrom` and the step lattices;
- `dist_truncate_sq_le`: the thin-tail field is stated with ‖F(x)‖², and variance_le converts the Chernoff bound (in variance) into it.

So "normalisation is the only input" is right in spirit but slightly too narrow: the layer also lets the model's thin-tail and density fields be stated in the model's own norm. All three come from the one field.

## 3. The classical datum satisfies the other fields (paper)

Fix a valuation ord on 𝓞(K̄) extending ord_𝔭 (a choice of prime above 𝔭). For v with r = rank v, let J(v,β) = max Σ_{i∈I} βᵢ over column sets I of size r with some nonzero r×r minor on I, and Δ_𝔭(v,β) = max (Σ_I βᵢ − min_R ord det v_{R,I}). Profiles are ignored.
- `one`: the only such I for the identity is everything; det 1 has ord 0.
- `mul_mul_le` (θ respects labels, l square): Cauchy–Binet, det(lvθ)_{I'} = det l · Σ_I det v_I det θ_{I,I'}; ord det l = 0 (l is invertible since lvθ is onto); a nonzero det θ_{I,I'} needs a matching with labels β'_{i'} ≤ β_{σ(i')}; and ord(Σ) ≥ min ord.
- `add_le`: union of bases of the diagonal blocks; the block-triangular minor is det·det.
- `fromBlocks_eq`: a nonzero maximal minor of a block-diagonal matrix splits (rank count on each block).
- `invariant`, `convexOn`: J is a max of affine functions of (ξ, β), constant in ξ.
- `homogeneous` (J only): ord is trivial on K, so J is a max of linear forms in β.
- Chernoff: M(0) = max(β, 0) ≤ e^β ≤ laplace.
- `hasOrderGE`: row (a 1), labels (0,0),(0,−e): max(−ord a, −e) = −e when ord a ≥ e.
- Hadamard: J − Δ_𝔭 ≥ 0 since ord ≥ 0 on integers; with I* attaining J, J − Δ_𝔭 ≤ ord_𝔭 det v_{I*}; Σ w_𝔭 ord_𝔭 d ≤ log|N d|/[K:ℚ] ≤ log house d (Sernau's `sum_normalizedLogNorm_mul_divisor_le`) ≤ Σ_j log mass(v_j) by expanding the determinant. Over ℤ this is PR #14's `tropical_product_formula`.

Not formalised: building this datum in Sernau's API needs a valuated-matroid library over 𝓞(K̄) (Cauchy–Binet for non-square products, maximal minors). That is the natural next Lean step if a fully Lean-checked "14 of 15" is wanted at this level.

## 4. Lean

Package `definition/` (Lean 4.36.0; requires `lsernau/abc-lean` @ `6b1a33c1`). Files:
- `ShtukaDefinition/Basic.lean`: `SchmidtDatum`, `GaussianLayer`, `toLocalLogVolumeFamily`, `localLogVolumeFamilyEquiv`, `nonempty_adelicModel_of_localLogVolumeFamily`, `nonempty_adelicModel`, `exists_gaussianLayer`.
- `ShtukaDefinition/ProfileBlind.lean`: `ProfileBlind`, `pairLogVolume_const`, `exists_siteVariance_eq_twelve`, `not_gaussianLayer_of_profileBlind`.
- `Check.lean`: `#print axioms` (all `[propext, Classical.choice, Quot.sound]`) and the closure check of §0.4.

Build: `lake build ShtukaDefinition Check`, 19,453 jobs, no errors, no `sorry`; Mathlib v4.36.0 from source ≈ 2.5 h on 4 cores, Sernau's files ≈ 30 min. Output in `check-output.txt` (copied here).

## 5. Open, ranked

1. **Explicit layer.** Is there an explicit J that sees profiles and meets Hadamard with no error? The XOR argument (explicit-cone §5) rules out J's coming from genuine Gaussian processes; the planar-crossing thread is the other side of this question.
2. **Formalise §3** (classical datum in Sernau's API), giving a Lean "all fields but one" at the log-volume level.
3. **Minimal layer.** Sernau's field is quantitative (e⁻⁵ at variance 12). Does any qualitative version (J not profile-blind on pair rows) suffice after rescaling, as the blind ⇒ no-layer direction suggests? Not decided here.
4. **Compare with Alpöge's release when it comes:** the test is whether his Definition is (equivalent to) a `LocalLogVolumeFamily`, i.e. a Schmidt datum with a layer.
