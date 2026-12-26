# Carry cost at k = 2 on the 7×7×46 family

Dec 26, 2026. Thread "Bound the carry cost at k = 2". Follows `research/carry-cost-universal/` (PR 63). Marks: **[exact]** finite computation (scripts in `scripts/`), **[hand]** proof written here, **[open]**.

Setup as in PR 63: T ∈ 𝔽₂^{7×7×46} minimal rank 46, P and Q two optimal decompositions (43 shared points, 3 new, replacing P-indices R = {38, 44, 45}), D₁ = P ⊎ Q (cost 1), D₂ = P⊗P ⊎ Q⊗Q (4,232 terms in 49×49×2116). R1 on this family ⇔ c(D_k) = O(46^{k−1}).

## Result

**16 ≤ c(D₂) ≤ 92.** Before: 1 ≤ c(D₂) ≤ 92. R1 vs R2 is still not decided at k = 2, and the method below cannot push the lower bound past 16.

1. **D₂ is obstructed [exact].** After quotienting the C-tangents, the carry lives in the 267 "cross" blocks (rows or columns of C⊗C indexed by R). There the tangent has rank 26,008 in 76,095 coordinates (codim 50,087), and the carry raises the rank by 1. The other 1,849 blocks carry no carry; they only add independent codimension.
2. **Carry formula [hand + exact].** E₂ = T⊗E₁ + E₁⊗T + T⊗T exactly (P has disjoint C-supports, so X_P = T̃). T⊗Tan₁ and Tan₁⊗T lie in Tan₂, so E₂ ≡ T⊗ρ + ρ′⊗T for any representatives ρ, ρ′ of E₁. This gives the known 92 upper bound, re-checked in the cross-region solver (`cand_92`).
3. **Lower bound 16 [hand, checked exactly].** For any θ ∈ Tan₁^⊥ and any linear κ on the first copy, κ⊗θ kills Tan₂ (a tangent of a term s⊗t is a sum of products tan(s)⊗tan(t), and θ kills tan(t)). Take κ = (W-coordinate)⊗id_C and θ = θ_c, the certificate (θ_c(E₁) = 1). Then Λ = κ⊗θ_c sends E₂ to κ(T)·θ_c(E₁) = the 46×46 identity, and sends a rank-one X⊗Y⊗Z to Σ_m (π_W⊗φ_m)(XY) ⊗ Z[:, m], at most r(θ) rank-one matrices, where r(θ) is the rank of θ as a U*×C* matrix (U = A⊗B). So **c(D₂) ≥ 46 / r(θ_c)**. Every column functional of any θ ∈ Tan₁^⊥ lies in W^⊥ ≅ K* (dimension 3), so r ≤ 3. The minimal certificate has support {38, 44, 45} with three independent column functionals, and no certificate has r ≤ 2 (searched all class subsets) [exact]. Hence c ≥ ⌈46/3⌉ = 16. Checked: Λ kills all 998,752 tangent generators that touch R columns, and Λ(true E₂) = identity (`lamc-out.txt`).
4. **Correction to PR 63's lower bound.** PR 63 said contracting one slot with Φ "kills Tan_{D_k}". Full contraction does not: it sends Tan₂ into Tan₁ and T ∈ Tan₁, which gives nothing. The corrected statement is item 3: keep one copy and contract only the other with θ. For general k the same map gives c(D_k) ≥ 46^{k−1}/3 [hand], a factor 16 better than the stated 46^{k−1}/49.
5. **Why 16 is the ceiling of this method [hand].** Every functional of the form κ⊗θ (θ ∈ Tan₁^⊥) reads at most 3 independent K-directions per fix. A relaxation that keeps all such constraints is satisfiable with about 16 fixes per side, so any better bound needs the "non-product" part of Tan₂^⊥ (the 50,087-dim cross quotient). Coordinate product maps φ⊗ψ fail outright: the tangent images fill 282 of the 285 dims of R (`prodbound.py`).
6. **Upper-bound search [exact, negative].** Each test asks whether E₂ ∈ Tan₂ + Σ_t π₂(X_tY_t) ⊗ (any C⊗C vector on the cross blocks), i.e. fixes with free Z.
   - 16, 30, 46, 60 random (X, Y): all fail.
   - Fixes built on b-groups or a-groups of P (X = Σ a_i⊗x_i, Y = b⊗y), 36 to 50 terms: all fail.
   - The standard 92 fix works. Dropping any one tested term (1 of 92), or a random 10, fails. Keeping only the 46 terms for T⊗r fails.
   So no fix below 92 was found. That leans toward the factor 2 being real, but it is not a proof.

## What this decides

- The family no longer has a 1-vs-92 gap; it is 16-vs-92 at k = 2, and 46^{k−1}/3 ≤ c(D_k) ≤ k·46^{k−1} in general.
- R1 holds on the family iff c(D_k) = O(46^{k−1}). Neither bound decides this. The lower bound proves c(D_k) is at least of R1 order (it cannot be o(46^{k−1})). The factor k is all that is left, now between 1/3 and k.
- To decide: lower-bound c(D₂) using the full cross quotient (non-product certificates), or find a fix with fewer than 92 terms. A good next test is the substitution method on the 267 cross blocks: fix Z to rank ≤ 6 cross matrices (all fixes must essentially live there) and bound the rank of the resulting U⊗U part.

## Files (`scripts/`)

- `base.py`, `d2gen.py`: D₂ cross-region generators after the C-tangent quotient (R = A⊗B⊗A⊗B / W⊗W, 285 dims); E₂ representative.
- `rk.c`, `rk2.c` (M4RI, `apt install libm4ri-dev`): rank and membership tests.
- `ksets.py`: K = U/W and the 2-dim spaces π(T_M).
- `cert.py`: certificate column functionals, and the minimal U|C rank (3).
- `lam.py`: class maps (non-R columns; kill Tan₂, carry → 0). `lamc.py`: the certificate map Λ (output in `lamc-out.txt`).
- `cand.py`, `cand2.py`, `cand3.py`: upper-bound candidate fixes. `prodbound.py`: product-map attempt.
