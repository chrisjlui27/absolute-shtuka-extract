# The three gaps to Scholze's shtuka: global legs, a leg at ∞, a Kodaira–Spencer class

## Referee corrections (26 Dec 2026)

Applied from the independent Fable referee report `research/referee-dec26/item6-shtuka-gaps-clause8/referee-report.md` (check files in `checks/` there). Everything marked compiled compiles and every number reproduces. The corrections are to what the compiled statements are said to mean. The text below is unchanged.

- The Lean is elementary: 14 theorems (not 11), identities about polynomials and powers. No scheme, section, leg, cohomology class or triple appears in the file. "Gap 1 supplied [L]" and "KS class nonzero at every prime [L]" are true as mathematics, but the Lean covers only the last algebraic step of each. `toric_lift_exists` proves only that X^p vanishes at 0, and `carry_integral` proves p ∣ (a+b)^p − a^p − b^p.
- "All three gaps can be supplied" should read: one classical object proposed, one archimedean extension for the toric half, one local class established. The object of gap 1 is a classical Λ-scheme with marked sections, a candidate analogue; it is not a bundle with legs and nothing is tested against Scholze's side.
- The solid part is the Kodaira–Spencer part: the obstruction to a Frobenius lift of (P¹, {0,1,∞}) mod p² is nonzero at every prime, its natural cocycle is the Witt carry polynomial, its value at λ is the entropy mod p (needs ℓ ∤ c), and the archimedean analogue is the Shannon entropy. Leg zeros have order exactly v_ℓ(abc) for odd ℓ.
- The idele class identification is wrong. The idele scaling action translates log|u|; the power flow dilates it. The matching Connes–Consani object is the scaling site [0,∞) ⋊ ℕ^×.
- Off-leg zeros: the exact expectation grows like about 2·Σ 1/ℓ, not Σ 1/ℓ. "So the assembled class has infinitely many zeros" is a random-model heuristic; for a fixed triple it is open.
- "Exactly Mason's local law, zeros of order v − 1": the order v − 1 belongs to Buium's δ of a single coordinate, not to the entropy, whose order is v.
- The Mason inequality: the right form is log(abc/rad) ≤ log(ab) + εh, which is log c ≤ log rad + εh. "abc restated" holds with this form.
- Chebyshev maps are a second commuting family of Frobenius lifts, so the toric line is not "the only standard place".
- Do not lean on: "the information layer and the carries are the same entropy" (asserted, not compared anywhere); that a/c is a marked point of Sernau's P¹ (in Sernau's files the marked points are all of F_p and the sheets carry no triple); "no product formula for the KS components" as a no-go (it is an absence).
- The comparisons to Scholze are against a paraphrase. We hold three paragraphs of his MathOverflow answer through a third-party copy; the flow, time-p map, legs and mapping torus come from secondhand summaries. The rows on the flow line and the time-p map match in shape. The rows on legs, differentials and the Kodaira–Spencer class are not supported (the last is a name match only).

Dec 25 2026. Thread "Fill the gaps to Scholze's shtuka" (step 4 of the Dec 25 list). Starts from clause F (`research/shared-axiom/shared-axiom-memo.md`, PR 62), whose §6 lists the three things Scholze's description has and clause F lacks.

**Marks.** **[L]** compiled today (`shtuka-gaps/src/ShtukaGaps/Basic.lean`, Lean 4.36.0, Mathlib v4.36.0, 11 theorems, axioms propext / Classical.choice / Quot.sound only, `check-output.txt`). **[C]** exact or numerical check (`scripts/checks.py`, `checks-out.txt`, ~3 s). **[lit]** read today. **[R]** our reading.

**Files.** `shtuka-gaps/` in the extract repo (lakefile, `src/ShtukaGaps/Basic.lean`, `Check.lean`, `check-output.txt`, `scripts/`, this memo). Copy in `/mnt/project-files/research/shtuka-gaps/`.

---

## 0. Verdict

All three can be supplied. Two come out classical; the third, the Kodaira–Spencer class, exists at every place, but only one place at a time. Assembling it into one global class with a degree is where abc sits, as every earlier route found.

| gap | what supplies it | status |
|---|---|---|
| 1. global object with legs | ℙ¹ over ℤ with fixed legs 0, 1, ∞, the moving leg λ = a/c, and the power maps ψⁿ: u ↦ uⁿ (Borger's Λ-structure on the toric line) | **supplied** [L]. One family over ℤ, Frobenius mod every ℓ at once. Clause F's specialization A is its fibre at ℓ. Specialization B is the pull-back of the legs along ψⁿ. |
| 2. leg at ∞ | at the real place the power maps extend to the flow u ↦ uᵗ, t ∈ ℝ₊. It scales contact with the legs 0, ∞ by t, as ψ^ℓ does at every finite place | **supplied for the legs 0, ∞** [L]. This is the idele-class picture (ℝ₊ acting on 𝔸^×/ℚ^×). **Fails at the leg 1**, at ∞ and at every ℓ alike. |
| 3. Kodaira–Spencer class | the obstruction to a Frobenius lift of (ℙ¹, {0, 1, ∞}) mod ℓ², equal to the commutator of ψ^ℓ with the reflection u ↦ 1 − u. It is nonzero at every prime [L]. Its value at λ is Leinster's entropy mod ℓ (Kontsevich's 1½-logarithm), and at ∞ the same commutator is the Shannon entropy H(λ) [L] | **supplied place by place**. **Blocked globally**: the components at different places come from no single global element. The finite-place zeros are log abc at the legs plus Wieferich-type zeros off the legs, and those grow like Σ 1/ℓ [C]. A degree bound for the assembled class is abc restated. |

So the missing piece of the Definition is not any of these three objects. It is a **global reciprocity for the Kodaira–Spencer components**: a product formula linking the entropies at all places. In Mason–Stothers that link is free, because λ′ is one element of the function field. Over ℤ no such element is known. The one exact global identity we found, log C(c, a) = Σ_ℓ carries_ℓ(a, b)·log ℓ, has the wrong scale: it is of size c·H(a/c), not log c (§4). **[R]**

## 1. Gap 1: the global object with legs

**Object.** X = ℙ¹_ℤ with sections 0, 1, ∞ (fixed legs) and λ = a/c (moving leg), plus the commuting monoid ℕ^× acting by ψⁿ(u) = uⁿ. This is the toric line with its Λ-structure (Borger). It is the only standard place where Frobenius lifts exist for all primes at once.

- ψᵐ ∘ ψⁿ = ψᵐⁿ, and the maps commute: `psi_comp`, `psi_commute` **[L]**.
- Mod ℓ, pulling back along ψ^ℓ is the Frobenius: f(u^ℓ) = f(u)^ℓ in 𝔽_ℓ[u]: `psi_eq_frobenius` **[L]**. So clause F's (F1), "pull-back along u ↦ u^ℓ multiplies weights by ℓ", is the reduction of one global map.
- The legs 0, 1 (and ∞) are fixed by every ψⁿ over ℤ: `legs_fixed` **[L]**. The moving leg is fixed only mod ℓ (Fermat): `leg_fixed_mod_p` **[L]**.

**How clause F's two specializations come out of it [R].**
- *A (marked points in ℙ¹(𝔽_ℓ), fixed by Frobenius)* is the fibre at ℓ: the four legs reduce to 𝔽_ℓ-points.
- *B (marked points at Galois sheets, permuted by Frobenius)* is the pull-back of the legs along ψⁿ: ψⁿ⁻¹(1) = μ_n and ψⁿ⁻¹(λ) = λ^{1/n}. Frobenius at ℓ permutes these by ζ ↦ ζ^ℓ. These are exactly the Kummer sheets ℚ(ζ_n, (a/c)^{1/n}) through which the shared-axiom memo (§3) found the triple entering clause 8.

So one legged object with one monoid action yields both regimes. A is "the legs", B is "the ψ-preimages of the legs".

**What it is not [R].** It is ℕ^×-equivariant, not ℝ≥1-equivariant. The non-integer part of Scholze's flow exists only at ∞ (§2). And the legs live in the fibre ℙ¹, not on the base Spec ℤ. The base-side picture is the collision locus: leg λ meets leg 0 over the primes dividing a, leg 1 over those dividing b, and leg ∞ over those dividing c. Read on Spec ℤ, the shtuka's "legs" are therefore the primes of rad(abc), with multiplicities v_ℓ(a), v_ℓ(b), v_ℓ(c). That is the Arakelov intersection of λ with the three cusps, Σ_v (λ·legs)_v = 3h(λ), with the archimedean share log(c³/abc).

## 2. Gap 2: the leg at ∞

At the real place the power maps extend to the continuous flow u ↦ uᵗ (t > 0) on ℝ_{>0}. In the coordinate μ = −log u that flow is μ ↦ tμ, which is clause F's digit line (ℝ₊, dμ/μ) with Frobenius at ℓ = time log ℓ. This answers the shared-axiom memo's open item 2 in one reading: **the digit line's coordinate is the archimedean log-contact with the legs 0, ∞.**

- Contact with legs 0, ∞ scales under ψⁿ at **every** place: log|λⁿ| = n·log|λ| (`log_abs_pow`) and v_ℓ(λⁿ) = n·v_ℓ(λ) (`padicVal_pow`) **[L]**. The product formula Σ_v log|λ|_v = 0 is flow-equivariant. The {0, ∞} part of the object is the idele class group with its ℝ₊ action (the Connes–Consani scaling picture, periodic orbits of length log ℓ).
- Contact with the leg 1 does **not** scale, at any place. At ℓ odd with ℓ | x − 1: v_ℓ(xⁿ − 1) = v_ℓ(x − 1) + v_ℓ(n) (lifting the exponent, `contact_one_leg`) **[L]**. So ψ^ℓ *adds 1* where the char-ℓ Frobenius *multiplies by ℓ*. At ∞, |λᵗ − 1| is not |λ − 1|ᵗ.

**Verdict.** A leg at ∞ exists for the toric half (legs 0, ∞): it is the real point of the idele class. The leg 1, which is where a + b = c sits, has no flow-equivariant ∞ leg, because addition does not commute with the flow. That failure is gap 3. **[R]**

## 3. Gap 3: the Kodaira–Spencer class

**Local class, every prime.** The arithmetic Kodaira–Spencer class of a ℤ_(ℓ)-scheme is the obstruction to lifting Frobenius mod ℓ² (Shimada, arXiv 2608.21772: κ_X = 0 iff a Frobenius lift exists; equal to the Deligne–Illusie class up to sign) **[lit]**. For the log pair (ℙ¹, {0, 1, ∞}) it lives in H¹(ℙ¹, F*T(−log D)) = H¹(𝒪(−ℓ)), of dimension ℓ − 1. With two legs {0, ∞} the obstruction group is H¹(𝒪) = 0, and the lifts form the affine line u = 1 + ℓc of the power-map memo.

- **The class is nonzero at every prime** [L, `no_log_frobenius_lift`]. A log lift must send u ↦ αu^ℓ (legs 0, ∞) and satisfy 1 − αu^ℓ = β(1 − u)^ℓ (leg 1) with α, β units mod ℓ². Comparing derivatives at 0 gives ℓβ = 0, which is impossible. (Reduction to this polynomial form: a lift with φ*(0) = ℓ·0 and φ*(∞) = ℓ·∞ has a degree-ℓ numerator and a constant denominator.)
- **It is the commutator of the two global symmetries.** (1 − u)^ℓ = 1 − u^ℓ mod ℓ (`reflection_commutes_mod_p`) but not mod ℓ² (`reflection_not_commute_mod_sq`) **[L]**. The difference is ℓ times the Witt carry polynomial C_ℓ(u) = ((1 − u)^ℓ + u^ℓ − 1)/ℓ. So the reflection (clause F's F2) and the Frobenius (F1) both lift globally, but not together. Their mismatch is the KS class.

**Its value at the moving leg is an entropy, at every place.**
- *Finite ℓ.* −C_ℓ(λ) ≡ Σ_{r<ℓ} λ^r/r mod ℓ. This is Kontsevich's 1½-logarithm, which Leinster (arXiv 1903.06961) identifies as the entropy mod ℓ, H_ℓ(λ, 1 − λ) = δ(λ) + δ(1 − λ) − δ(1) with δ(x) = (x − x^ℓ)/ℓ, Buium's ℓ-derivation **[lit]**. Checked for all residues and all odd ℓ < 100; the chain rule holds mod ℓ in 4,475 random cases **[C]**. Integrality: `carry_integral` **[L]**.
- *∞.* The infinitesimal commutator of the flow with the reflection is the Shannon entropy: d/dt [λᵗ + (1 − λ)ᵗ − 1] at t = 1 equals −H(λ) (`flow_reflection_commutator`, using Mathlib's `Real.binEntropy`) **[L]**. Kontsevich already suggested H_ℓ is the "residue mod ℓ" of H_ℝ **[lit]**.

So the KS class of the legged object at λ is the entropy of the partition (λ, 1 − λ), read at each place. This ties clause 5 (carries) to the information layer, clauses 2 and 3 (mutual information). Both are the same entropy, at the finite places and at ∞ respectively. **[R]**

**Where it is blocked: no global assembly.** In Mason–Stothers, λ′ is one element of k(t), so its zeros are bounded by the degree of one line bundle. Here the components at different ℓ are unrelated numbers.
- *Zeros at the legs* [C, 12/12 triples with all primes < 200]. For odd ℓ | abc, v_ℓ((c^ℓ − a^ℓ − b^ℓ)/ℓ) = v_ℓ(abc), so the leg zeros total log abc. With Buium's δ of the colliding coordinate the zeros have order v − 1, exactly Mason's local law, and total log(abc/rad).
- *Zeros off the legs.* ℓ ∤ abc with c^ℓ ≡ a^ℓ + b^ℓ mod ℓ² (Wieferich/Mirimanoff type). The mean count per triple for ℓ < X is 2.40, 2.58, 2.80 at X = 5k, 20k, 50k, tracking Σ 1/ℓ (1.91, 2.06, 2.14) plus a small-prime excess [C]. In the random model this diverges like log log X. So the assembled class has infinitely many zeros: it is not a section of any finite-degree line bundle on Spec ℤ. This is the W2 memo's "first order fails in the random model", met again.
- *The inequality a global class would need.* Mason's argument over ℤ reads: leg zeros log(abc/rad) ≤ (2 + ε)·h + O(1). With log abc ≈ 3h this is h ≤ (1 + ε)·log rad, which is abc itself. That matches track 44: a Mason-grade derivative over ℤ is equivalent to abc. **[R]**

## 4. The one global identity, and why it is at the wrong scale

The integer C(c, a) = c!/(a! b!) is a global element whose local data are KS-type at every place [C, 5/5 exact]:
- at ℓ, v_ℓ C(c, a) is the number of base-ℓ carries in a + b (Kummer);
- at ∞, log C(c, a) = c·H(a/c) − ½ log(2πab/c) + o(1) (Stirling).

The product formula then gives Σ_ℓ carries_ℓ(a, b)·log ℓ = c·H(a/c) + O(log c), an exact reciprocity between the entropy at ∞ and digit carries at all ℓ. But both sides are of size c, not log c. For (1234, 5678, 6912), log C = 3238 while log c = 8.8. The identity is the size degree d₁ (eighth-clause memo), linear in c, so it cannot price rad, which lives at log c. To be abc-relevant, a reciprocity has to hold at the scale of one Frobenius step, i.e. for H_ℓ itself, not for the base-ℓ expansion. **[R]**

## 5. Against Scholze's description (MO 519575; tracks 8, 15)

| Scholze | here |
|---|---|
| bundle on S × Spec ℤ with legs | ℙ¹_ℤ with legs 0, 1, ∞, λ; base-side legs = primes of rad(abc) (collisions) — **supplied, ℕ^× not ℝ≥1** |
| time-p map = Frobenius on the char-p locus | ψ^p reduces to Frobenius at every p simultaneously [L] |
| ℝ≥1 flow, orbits of length log p | ℝ₊ flow only at ∞ (u ↦ uᵗ), integer part ψⁿ everywhere; the toric half is the idele class picture |
| Weil-type base with differentials | reflection × Frobenius, the affine monoid of clause F |
| arithmetic Kodaira–Spencer class | Frobenius-lift obstruction of (ℙ¹, {0, 1, ∞}), nonzero at every ℓ [L]; value at λ = entropy mod ℓ, and Shannon entropy at ∞ [L] — **local only** |
| Diophantine use via differentials | needs a product formula for the KS components; none known; the degree bound needed is abc |

## 6. Open

1. **A reciprocity for H_ℓ.** Is there any global object whose ℓ-adic data for all ℓ are the entropies mod ℓ of (λ, 1 − λ)? Leinster §7 shows H_ℓ is well defined on real entropies of rational distributions and additive, so a "global entropy" ring may exist. That is the first place to look for gap 3's assembly.
2. **ℝ≥1 versus ℕ^×.** Scholze's flow needs real times at finite places. A candidate is Λ-structure plus perfection (u ↦ u^{ℓ^{-1}}), which gives ℤ[1/ℓ]-powers, still not ℝ. Whether ℝ-times are needed for abc is untested.
3. Fold into the Definition rewrite (step 1 of the Dec 25 list): clause F becomes "the fibre at ℓ of the Λ-legged ℙ¹_ℤ", and KS = the class of (1 − u)^ℓ − (1 − u^ℓ) mod ℓ², the commutator of the reflection with ψ^ℓ.

## 7. Reproduce

```
cd shtuka-gaps && lake exe cache get && lake build && lake env lean Check.lean
python3 scripts/checks.py   # needs sympy
```
