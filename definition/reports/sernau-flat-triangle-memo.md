# Is Sernau's triangle flat?

*Dec 24 2026. Thread "Settle whether Sernau's triangle is flat". Follows `research/sernau-pairing-mi/sernau-pairing-mi-memo.md`, whose open item 1 was: for uniform independent Z, W and Z′ with W ≼ Z′ ≼ (Z, W), does the pair 𝓘(Z), 𝓘(W) split 𝓘(Z′)? Equivalently, is s = ⟪𝓘(Z), 𝓘(Z′)⟫ equal to the mutual information I?*

*Source: `lsernau/abc-lean` @ `6b1a33c`, now built here (the modules up to `New.ModP.Family.Entropy`). Labels: **(Lean)** compiled against his library, standard axioms; **(proof)** by hand from his lemmas; **(checked)** numerics in this folder; **(code)** read in his sources.*

## 0. Bottom line

1. **Not settled. I could not prove s = I and I could not refute it.** What changed is that the question is now one number, and it is clear why every argument of the available kind stops short.
2. **The lower bound of the first memo is compiled.** `ModP.entropy_mul_sub_sqrt_le`: H·H′ − √(H(J−H)·H′(J−H′)) ≤ J·s for all local Z, Z′. Also compiled: the exact upper bound s + H(W) ≤ H′, and the equivalence "s = I ⟺ flat triangle". **(Lean)**
3. **New: the remainder.** If Z and Z′ together determine a uniform E, then

   𝓘(Z) ∔ 𝓘(Z′) = r ∔ 𝓘(E)

   for exactly one family r. Its mass ⟪r, 𝓘⟫ is the mutual information I, and 2s = ‖r‖² + I. **(Lean)** So

   - s = I ⟺ ‖r‖² = mass of r (r looks like the point of a "common bit", which does not exist as a variable);
   - s = L, the bottom of the band ⟺ r is a multiple of 𝓘(E) (the midpoint of 𝓘(Z), 𝓘(Z′) lies on the ray of 𝓘(Z, Z′), as in a tree).
4. **The smallest open case is a carry.** E uniform mod 8, Z = the top two binary digits of E, Z′ = the top two digits of E + 1. Then I = 1 bit and the question is whether ⟪𝓘(Z), 𝓘(Z′)⟫ is 1 bit or less (it is at least 2/3). In group terms: Z and Z′ are the coset variables of two reflections of the dihedral group of order 8, two subgroups that do not commute. **(proof)**
5. **Why Sernau's calculus cannot decide it.** His order calculus proves s = I whenever the pair comes from one abelian group, and there I equals the common information. The proof needs a square (two values of Z and two of Z′, all four combinations possible). The carry case has none: its graph is an 8-cycle. **(proof, checked)**
6. **Every inequality available gives the same side.** Superadditivity only bounds s from above. All routes I tried (opposites, mass, block sums, Efron–Stein, the exchange inequality) return s ≤ I. Lower bounds come only from Cauchy–Schwarz, which gives L. **(proof)**
7. **The value can differ between cones in principle.** Reduction modulo a fixed prime maps Sernau's number-field cone to the cone over the residue field, keeps the points 𝓘(Z), and can only raise inner products. So s(number field) ≤ s(mod 𝔭) ≤ I. Flatness in characteristic zero would give it mod 𝔭, and not the other way. **(code)**

**Verdict.** Flatness is an extra property of the model, on the evidence here, and not a consequence of the entropy-cone axioms by any argument I can find. It says that the model treats two non-commuting subgroups as a modular lattice would. Sernau's abc proof does not use it.

## 1. What is compiled

Package `definition/` of the extract, library `PairingBound` (file `pairing/PairingBound.lean`), which imports only `New.ModP.Family.Entropy`. Statements, with H, H′, J the entropies of Z, Z′, (Z, Z′):

| Lean name | statement |
|---|---|
| `PairingBound.inner_combination_sq_le` | in any CAT(0) cone, if ‖x‖² ≤ ⟪j, x⟫ and ‖z‖² ≤ ⟪j, z⟫ then (a‖x‖² + b‖z‖²)² ≤ ‖j‖²·‖a x ∔ b z‖² for a, b ≥ 0 |
| `ModP.entropy_mul_sub_sqrt_le` | H·H′ − √(H(J−H)·H′(J−H′)) ≤ J·⟪𝓘(Z), 𝓘(Z′)⟫, all local Z, Z′ |
| `ModP.inner_info_add_entropy_le` | Z uniform, W a uniform function of Z′ independent of Z: s + H(W) ≤ H′ |
| `ModP.inner_info_eq_iff_splits` | Z, W, Z′ uniform, Z ⊥ W, W ≼ Z′ ≼ (Z, W): s = H′ − H(W) ⟺ `Splits (𝓘 Z) (𝓘 W) (𝓘 Z′)` |
| `ModP.exists_remainder` | κ, κ′ jointly injective on Γ: ∃ r, r ∔ 𝓘 = 𝓘∘κ ∔ 𝓘∘κ′, ⟪r, 𝓘⟫ = H(κ) + H(κ′) − log |Γ|, 2⟪𝓘∘κ, 𝓘∘κ′⟫ = ‖r‖² + ⟪r, 𝓘⟫ |
| `ModP.remainder_unique` | r ∔ 𝓘 = r′ ∔ 𝓘 ⟹ r = r′ |

Build and axiom report: `check-output.txt`. The general upper bound s ≤ I (block argument with privacy amplification) is still a sketch, as in the first memo.

## 2. The remainder

**(Lean)** Proof in words. Put a group law on Γ. The family x = 𝓘(κE) absorbs κ in 𝓘 (`one_leAlong_infoComp`), and z = 𝓘(κ′E) absorbs κ′. So x ∔ z absorbs the pair (κ, κ′), hence the identity, since the pair is injective. Sernau's exact subtraction (`exists_coneAdd_smul_one_eq`) then gives r with r ∔ 𝓘 = x ∔ z. The mass is additive, which gives ⟪r, 𝓘⟫ = H + H′ − log |Γ|. Taking squared norms on both sides gives 2s = ‖r‖² + I. Adding 𝓘 is an isometry, so r is unique.

Consequences.

- s ≥ I/2 at once, and Cauchy–Schwarz against 𝓘 gives ‖r‖² ≥ I²/J, which is the bound L when H = H′.
- ⟪r, 𝓘(Z)⟫ = ⟪r, 𝓘(Z′)⟫ = s exactly, because a pair always splits its own members.
- **Angles (sketch, standard CAT(0) geometry, not written out).** Adding 𝓘(E) is an isometry on the centered points on E, so the rays t ↦ y ∔ t𝓘(E) are parallel and these points split off the direction of 𝓘(E). Write each point as a multiple of 𝓘(E) plus a horizontal part. In the carry case the horizontal parts of 𝓘(Z) and 𝓘(Z′) have squared length 2/3 bit and s = 4/3 + (2/3)·cos φ. The triangle inequality for angles gives φ ≥ 120°, which is s ≤ 1. **Flat is φ = 120°. The bottom of the band is φ = 180°.** Linear pairs (two planes of 𝔽₂³) sit at exactly 120°.
- If the triangle is flat then r has norm² 1, mass 1, pairs to 1 with both 𝓘(Z) and 𝓘(Z′) and to 0 with 𝓘(W). It behaves in every respect as the point of a bit that is a function of Z and of Z′. No such bit exists, and r cannot depend only on Z and also only on Z′: the permutations that fix Z and those that fix Z′ generate all permutations of the 8 outcomes, and a centered point fixed by all of them is zero.

## 3. The carry case and the dihedral group

The memo's example Z = (d, a), Z′ = (c, a + cd) on three bits has this graph: left vertices the 4 values of Z, right vertices the 4 values of Z′, one edge per outcome. It is a single 8-cycle. Number the edges around the cycle by E ∈ ℤ/8. Then Z = ⌊E/2⌋ and Z′ = ⌊(E+1)/2⌋ mod 4: the top two digits of E and of E + 1. So

 s = ⟪x(E), x(E+1)⟫, where x is the family E ↦ 𝓘(top two digits of E).

This x is Sernau's own example of a family with ¬ x ≤ x "because of the carry" (`Order.lean`, on ℤ/4). The 8-cycle is the Cayley graph of the dihedral group D₄ for two reflections σ, σ′, and Z, Z′ are the variables "E mod ⟨σ⟩", "E mod ⟨σ′⟩". The subgroups ⟨σ⟩, ⟨σ′⟩ do not commute and generate D₄, so the common information is 0 while I = log(8·1/(2·2)) = 1 bit. The subgroup lattice of D₄ is not modular. **Flatness says: the cone assigns to ⟨σ⟩, ⟨σ′⟩ the meet a modular lattice with dimension would, of dimension 1 bit.**

## 4. Where the order calculus stops

**(proof)** Sernau's exchange inequality (`LeAlong.exchange`), with x′ = z, y = 𝓘, p = x, reads: if 𝓘 absorbs the identity in z and in x for one and the same group law, then mass z + mass x ≤ s + log |Γ|, which is s ≥ I. I rewrote its proof without the group: it needs only a table S = m(E, D), bijective in each argument, such that Z′(S) and Z′(E) determine each other given D, and Z(S) and Z(D) determine each other given E. Inside one cell of such a table two values of Z and two values of Z′ must be compatible in all four combinations. The 8-cycle has no 4-cycle, so no such table exists (also confirmed by exhaustive search, `latin.py`, for the 8-cycle and the 6-cycle). Blocks of n copies do not help: the largest complete bipartite piece of the n-fold graph has 2ⁿ edges and 4ⁿ are needed.

For two subgroups H, H′ of any finite group the method does apply to (left cosets of H, right cosets of H′), and gives s ≥ H + H′ − log |G|. But there the graph is a union of complete bipartite pieces (the double cosets), so I equals the common information and nothing new is learned.

## 5. Everything else returns the upper bound

**(proof)** In the example write x = 𝓘(d, a), C = 𝓘(c), z = 𝓘(c, μ), and x⁻ = F⁻(sites of d, a), the opposite of x.

- ⟪z, x⁻⟫ = −1 exactly (two superadditivity chains, one from each side). So s ≤ 1, with equality ⟺ the opposite pair x, x⁻ splits z. Sernau proves such splitting only for points on Z.
- z_c ∔ z_{c+1} = 𝓘 ∔ C for the two shears of z; pairing with x gives 2s ≤ 2.
- Efron–Stein (`dist_condProj_sq_le_sum`) bounds a distance to a projection from above, but 𝓘(Z) only ever enters as one of the comparison points, which again bounds s from above.
- Lower bounds through chains of nested variables are capped by L, and n copies do not improve them, because common information does not grow with n.

So the missing ingredient is a metric one: an upper bound for the distance d(𝓘(Z), 𝓘(Z′)), that is, a short path. Flatness is d² = H(Z|Z′) + H(Z′|Z).

## 6. Numerics

**(checked)**

- `boot.py`, `tree.py`: for every variable V on three bits, the known lower bounds for ⟪𝓘(V), 𝓘(Z)⟫ + ⟪𝓘(V), 𝓘(Z′)⟫ stay within what the bottom value s = 2/3 allows (the worst case is V = Z, with equality). So single variables do not exclude the bottom of the band.
- `toy2.py`, `toy3.py`: a finite model, flags of a vector space with Gaussian weights, where the Toffoli permutation is replaced by a generic change of basis that fixes the filtrations it must fix. It gives s = 0.67, the bottom of the band, against 0.99 for the aligned frame. The same generic map gives ⟪𝓘(a), 𝓘(μ)⟫ = −0.33, which Sernau's axioms forbid, so the true map is not generic and this model decides nothing. It shows only that a building-type cone can hold both values.

## 7. Corrections and links

- First memo, §7 item 1: still open, now in the form "‖r‖² = I".
- First memo, §4: the statement "s = I ⟺ splits" is now Lean, with the extra hypothesis that Z′ is uniform (needed for ⟪𝓘(Z′), 𝓘(W)⟫ = H(W)).
- Lattice test (Dec 24 morning): its gap "I − common information" is exactly the non-commuting of two subgroups. The pairing sits strictly above the common information (s ≥ L > 0) and at most at I.
- Witt threads: the open case is literally the pairing of the high digits before and after a carry. This is the same object as the single-carry question at ℓ = 2, seen in the cone.

## 8. Open

1. ‖r‖² for the carry case, in any one model. A value below 1 in one model and 1 in another would make the pairing model-dependent.
2. Does the number-field cone give the same value as its reductions on the carry pair (is the pair preserved, `PreservesInner`)?
3. A non-abelian version of Sernau's lattice of indicators (coset variables of D₄). If the indicators of a non-abelian group still form a modular lattice in the cone, flatness follows.
4. The general upper bound s ≤ I in Lean.

## 9. Files

- Lean: `definition/pairing/PairingBound.lean`, `definition/CheckPairing.lean` in the extract repo; copies and `check-output.txt` here.
- `boot.py`, `tree.py`, `latin.py`, `toy2.py`, `toy3.py` and their `-out.txt`.
