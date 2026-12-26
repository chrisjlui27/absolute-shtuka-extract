# Clause 8 and clause 5+7 as one axiom: Frobenius as time log ℓ of the digit flow

## Referee corrections (26 Dec 2026)

Applied from the independent Fable referee report `research/referee-dec26/item6-shtuka-gaps-clause8/referee-report.md`. The closure table reproduces and the Lean compiles. The text below is unchanged.

- "One axiom" is not established. The memo shows that abc and RH share lemmas. It does not exhibit one statement from which both follow; clause F is stated only in prose. The memo's own third reading ("hierarchy, not symmetry") is the accurate one: base → Witt action → abc, with Galois sheets added for RH.
- "The same Frobenius pull-back law (C4) serves both sides" is wrong at lemma level. `leastSaturating_pow_smul` (abc side) does not have C4 in its closure; it rests on `fibre_hnFiltration_pullback`, `hasFibres_pow_char` and `map_pow_primeFieldPoint`. The two RH-only pull-back lemmas rest on C4 and on none of those three. C4 and `fibre_hnFiltration_pullback` are independent. The only items common to both Frobenius uses are the definition `RationalMap.pow` and `le_multiplicity_pow_char`. C4 reaches the Witt action through the torus maps, not through Frobenius, and C4 is not in the spectral measure's closure (§4's sentence saying otherwise is a slip). Fair wording: both sides use "pull-back along u ↦ u^p multiplies contact by p" through two different, independent theorems.
- "Clause 8 is not a separate axiom, it is a corollary" is unverified. Clause 8 still needs the residue law, a 763-line Stepanov-type argument, RH-only lemmas and the Galois datum; nobody has written the derivation.
- "abc cannot come from the clause-8 side" is unverified; point 3 of its argument is circular.
- The comparisons to Scholze are against a paraphrase (see the shtuka-gaps correction). "The closest match so far to Scholze's shtuka axiom" is acceptable for the flow-line and time-p rows only; "differentials ↔ the affine half" is not supported.
- The rival reading (a Kummer-sheet count to pick abc's prime) was tested later: no.

Dec 25 2026. Thread "Test the eighth clause as a shared axiom". Takes up §4 of `research/eighth-clause-rh/eighth-clause-memo.md` (PR 57) together with `research/witt-from-relation/` (PR 54).

**Marks.** **[L]** checked today on a compiled build (proof-term closures, or a Lean proof). **[S]** read in a source file head or docstring. **[R]** our reading.

**Naming.** Two different things are called "swap" in Sernau's tree. *The reflection* u ↦ 1 − u (`Orbit/Lines.reflection_mem_hom`) is the additive half of the Witt action. *The Stepanov swap* (`Zeta/FixedPrime/Swap.inner_red_coneAdd_le_swap`) is clause 8's orbit separation. Below, "swap" alone in the clause-8 context means the Stepanov swap; the reflection is always called the reflection or u ↦ 1 − u.

**Sources.** Sernau's readable rewrite `lsernau/abc-lean` @ `6b1a33c`, rebuilt here today (`lake build Theorems.Riemann Theorems.Abc`, exit 0, Lean v4.36.0, Mathlib cache). Files read: `ModP/ParabolicBundle/HNFiltration/{Frobenius,Perturbation}`, `ModP/ParabolicBundle/LocalParabolicDegree` (C4), `ModP/Saturation/{Least,PencilFibre}`, `ModP/Arc/KeepArc`, `ModP/SpectralMeasure/Orbit/{Splitting,Lines,Scalars}`, `Zeta/FixedPrime/{Swap,MoveDigits}`, `Lift/DigitPoint/Frobenius`. Our notes: tracks 8, 15, 37 (frobeniusLimit), eighth-clause, witt-from-relation.

**Files.** `lean/FrobeniusAffine.lean` (abstract, Mathlib only, compiled, standard axioms: `lean/check-output.txt`); `lean/SharedDeps.lean`, `lean/SpecPath.lean` (closure queries run inside Sernau's tree); `reports/shared-report.txt` (27 lemmas × 7 roots, with and without cutting at the residue law and the Witt action), `reports/spectral-frobenius-path.txt`, `reports/abc-frobenius-path.txt`. Repo dir `shared-axiom/`.

---

## 0. Verdict

1. **Yes, one axiom, and it sits lower than either clause.** Clause 8 and the merged clause 5+7 are two uses of one law: *at a prime ℓ, pulling back Harder–Narasimhan curves on ℙ¹ over 𝔽̄_ℓ along the maps u ↦ α u^(ℓ^e) + β multiplies the parabolic weights by ℓ^e, and the reduced digit filtrations of the uniform pencil V + wU are the fibres of such a curve.* Multiplying weights by ℓ is moving μ ↦ ℓμ on the digit line (ℝ₊, dμ/μ), so Frobenius is the time-log ℓ map of the digit flow. The affine part (torus and reflection u ↦ 1 − u) gives the Witt action; the Frobenius part with sheets permuted by a Galois Frobenius gives clause 8. **[L for the shared lemmas, R for the packaging]**

2. **abc uses the Frobenius half too, at its own prime.** The coordinator's note (and the eighth-clause memo) said abc uses none of the counted-prime machinery. That holds **[L]**: `IsFrobenius`, the Stepanov swap, `samePairing_polygon`, `eventually_isFrobenius` and the weighted Frobenius pull-back of limit curves (`mul_parabolicDegree_le_pullback_pow`, `HasFullContactBeside.pullback_pow`) are all absent from the closure of `Theorems.abc`. But the time-log ℓ law itself is in abc's closure **[L]**: `RationalMap.pow`, `hasFibres_pow_char`, `le_multiplicity_pow_char`, `OnePoint.map_pow_primeFieldPoint`, `leastSaturating_pow_smul` (⌈ℓ^k f⌉ = ℓ^k ⌈f⌉), the Artin–Schreier shear `pencilFibre_smul_leAlong`, and the arc laws on the circle ℝ₊/ℓ^ℤ (`keepArc_inf_keepArc_le`). It even sits inside `ModP.exists_spectralMeasure`, the existence of the base's spectral measure, which uses no Witt action (path in `reports/spectral-frobenius-path.txt`). So "time-log ℓ = Frobenius" is part of the shared base, used by both theorems; what is RH-only is its transport to counted primes with Galois sheets.

3. **abc genuinely needs the other side.** The clause-8 side alone cannot give abc **[R, with L support]**. Its elements are u ↦ u^(ℓ^e) acting on Galois sheets: a commutative, purely multiplicative monoid with no translations. abc's Witt vanishing needs the translations u ↦ u + β, which come only from the reflection (`reflection_mem_hom` is in abc's closure **[L]**, through `exists_isTeichmullerAction` → `exists_distributionModel` → `exists_jetDuality`, path in `reports/abc-frobenius-path.txt`). And clause 8 is about uniform residues: each counted prime contributes its Weil term whatever the triple is, and a triple can enter only as the ramified exceptions of a Kummer field, which read the conductor (rad) and not the height. abc compares the two, so it needs the height-reading Witt-vanishing side.

4. **Closeness to "the Definition."** This is the closest match so far to Scholze's shtuka axiom: one ℝ₊ flow line, closed orbits of length log ℓ at every prime, time-log ℓ map equal to Frobenius on the char-ℓ reduction. Sernau's tree uses this at three kinds of primes: the digit prime (RH), the auxiliary prime (abc) and the counted primes (RH). The affine half (translations, hence Witt jets) is the nearest thing to Scholze's "differentials". Still missing: a global object over Spec ℤ carrying all primes at once with legs, the ∞ leg as a point of the flow, and a Kodaira–Spencer class. And this describes how Sernau's compiled proofs work. Alpöge's Definition is still unreleased. **[R]**

## 1. The shared law in Sernau's tree

**Real parabolic weights are defined through Frobenius.** `HNFiltration/Frobenius` makes the filtrations of a module over 𝔽̄_p into a cone of weights with scales q_k = p^(k!), "so that s ↦ s^(q_k) fixes any given point for large k", and pull-back along it multiplies weights and fibres by q_k **[S]**. Real-weight HN filtrations are limits along these Frobenius scales. This is track 37's frobeniusLimit (Langer's strong HN filtration). **[R]**

**The pull-back law (C4).** `mul_localParabolicDegree_le_pullback`: if c ≤ the multiplicity of s in the fibre of φ over t, then c·(local parabolic degree at t of ξ for z) ≤ (local parabolic degree at s of φ*ξ for c·z). "Ramification multiplies orders of contact; Frobenius does so at every point." **[S]** Its global form `sum_sub_le_parabolicDegree_pullback` serves both sides **[L]**:
- torus: `Orbit/Splitting.orbitMap_orbitMap`, pull-back along u ↦ t u^k, gives N_s ∘ n_t = n_{t s^k};
- clause 8: `Perturbation.mul_parabolicDegree_le_pullback_pow` (RH-only), pull-back along Fr j = s ↦ s^(p^j).

**Specialization A: marked points in 𝔽_ℓ, fixed by Frobenius.** `Saturation/Least.leastSaturating_pow_smul`: "Frobenius fixes the points of ℙ¹(𝔽_p), so q·w saturates q·f iff w saturates f", hence ⌈p^k f⌉ = p^k⌈f⌉, "the laws of rounding a positive number up to a set μ p^ℤ" **[S]**. `Arc/KeepArc` then cuts characters by arcs of the circle ℝ₊/p^ℤ, where an arc of length 1 − s carries dimension (1 − s) log p **[S]**. `Saturation/PencilFibre`: at the Artin–Schreier root t^p = t + 1, Frobenius acts as the shear (x, y) ↦ (x, x + y). That is Frobenius composed with a translation, so an element of the full monoid **[S]**. Then `Scalars.exists_isTeichmullerAction` uses the torus, the reflection and t ↦ t^(p^n) (Serre) **[S, L]**.

**Specialization B: marked points at residues of Galois sheets, moved by Frobenius.** `Swap`: a gap at (k, μ) is a line subbundle touching the line of V + rU at the residue of k(r), to order μ; pull-back by Fr multiplies μ by p and takes p-th roots of points, so it sends (φk, μ) to (k, pμ) **[S]**. Orbit separation is the degree count (Stepanov). Orbit invariance of β_𝔭 is `MoveDigits` **[S]**.

**Closure table** (`reports/shared-report.txt`; YES = in the proof-term closure) **[L]**:

| lemma | abc | RH | Witt action | Stepanov swap (8b) | spectral measure |
|---|---|---|---|---|---|
| `RationalMap.pow`, `hasFibres_pow_char`, `le_multiplicity_pow_char`, `map_pow_primeFieldPoint` | YES | YES | YES | YES | YES |
| `leastSaturating_pow_smul`, `pencilFibre_smul_leAlong`, `keepArc_inf_keepArc_le` | YES | YES | pow_smul only | YES | YES |
| C4 `mul_localParabolicDegree_le_pullback`, `sum_sub_le_parabolicDegree_pullback` | YES | YES | YES | YES | no |
| `reflection_mem_hom`, `pow_eq_zero_of_add_eq_one`, `exists_ringHom_teichmuller` | YES | YES | YES | via residue law | no |
| `mul_parabolicDegree_le_pullback_pow`, `HasFullContactBeside.pullback_pow` | no | YES | no | YES | no |
| `IsFrobenius`, Stepanov swap, `samePairing_polygon` | no | YES | no | YES | no |
| `eventually_isFrobenius` | no | YES | no | no | no |
| `HeightOneSpectrum.pairing` (β_𝔭) | YES | YES | no | YES | no |

With traversal cut at `red_digitPoint` and `exists_isTeichmullerAction`, the Stepanov swap still reaches C4, the weighted Frobenius pull-back, `map_pow_primeFieldPoint`, `leastSaturating_pow_smul` and the arc laws, but not the reflection u ↦ 1 − u **[L]**. So clause 8's own proof uses the Frobenius half directly and gets the affine half only through the residue law (8c).

## 2. The axiom

**Clause F (Frobenius–affine law of the digit flow).** The digit points of the base carry one line of digit scales (ℝ₊, dμ/μ). For every prime ℓ and every reduction at a place over ℓ:

- (F0) *Pencil.* The reduced digit filtrations of the uniform pencil V + wU are the fibres, at marked points of ℙ¹(𝔽̄_ℓ), of one parabolic Harder–Narasimhan curve (U at ∞).
- (F1) *Frobenius = time log ℓ.* Pull-back along u ↦ u^(ℓ^e) multiplies the weights by ℓ^e, which is μ ↦ ℓ^e μ on the digit line, and moves each marked point to its ℓ^e-th root. The local parabolic degree grows at least by the ramification factor (C4).
- (F2) *Affine symmetry.* The torus u ↦ tu acts multiplicatively on fibres. The reflection u ↦ 1 − u exchanges the legs at 0 and 1.

The maps in (F1)+(F2) form one monoid, 𝓜_ℓ = {u ↦ α u^(ℓ^e) + β} = Aff₁(𝔽̄_ℓ) ⋊ Frob^ℕ, in which Frobenius acts on the affine part by raising coefficients to the ℓ-th power **[L: `FrobAff.toFun_comp`, `frob_comp_aff`, `eq_comp_frobPow`, `translation_eq`]**.

**The two specializations** differ only in where the marked points are:

| | A: marked points in ℙ¹(𝔽_ℓ) | B: marked points = residues of Galois sheets |
|---|---|---|
| what Frobenius does to them | fixes them (`FrobAff.frobPow_fixes_primeField` **[L]**; Sernau `map_pow_primeFieldPoint`) | permutes them by the sheet Frobenius φ (`FrobAff.frobPow_sheet` **[L]**; Sernau `IsFrobenius`) |
| consequence of F1 | rounding is Frobenius-stable; the circle ℝ₊/ℓ^ℤ with arcs of mass log ℓ | T_𝔭(k, μ) = (φk, μ/p); 8a invariance, 8b separation (Stepanov count) |
| consequence of F1+F2 | W(𝔽̄_ℓ) acts on digit characters (clause 5+7) | 8c residue law (inherits the Witt action from A) |
| used by | abc at its auxiliary prime; RH at its digit prime P → ∞; the base itself (spectral measure) | RH at the counted primes |

On the Witt side, time log ℓ shows up as F[t] = [t^ℓ] and V∘F = ℓ (`FrobAff.wittFrobenius_teichmuller`, `verschiebung_wittFrobenius` **[L]**). One Frobenius step on the torus coordinate followed by one digit shift is multiplication by ℓ.

**What clause 8 becomes.** Clause 8 is not a separate axiom. It is clause F at a counted prime, plus the arithmetic datum that the sheets are Galois conjugates. Sernau proves that datum (`eventually_isFrobenius`, a theorem about Galois number fields, not an axiom of the cone). The eighth-clause memo's (8a)/(8b) "theorems from clauses 1–6 plus the Frobenius permutation" fits this: the clauses-1–6 part they use is clause F. **[R]**

## 3. Does abc follow from the clause-8 side?

**No [R].** Three reasons, one checked in Lean.

1. *Missing translations.* B uses only Frob^e (no β), which together with the torus is a commutative multiplicative monoid. Serre's universal property needs the additive relation (f s + f t − 1)^n = 0, which comes from the reflection. abc's Witt vanishing uses the Witt action through jet duality (translations X ↦ X + [t], `exists_distributionModel` → `exists_jetDuality` **[L path]**), and track 48 showed that the step needing Witt rather than jets is a derivative made from carries. Without F2 there are no carries.
2. *Triple-blindness.* Clause 8 is a statement about uniform residues V, U. Summed over counted primes, it gives Castelnuovo–Severi (an upper bound for prime-power sums), the same for every triple. A triple can enter only through the sheets, e.g. L = ℚ(ζ_n, (a/c)^(1/n)). Then the exceptional set of "almost every 𝔭" is the set of primes dividing nabc, and the discriminant reads n²·log rad: the conductor, not the height. This is the Dec 20 all-primes verdict (rad enters globally only via the tame different, Vojta/Belyi ⇔ abc) and the track-26 Kummer-torsor verdict, met again from the shtuka side.
3. *Lean.* No B-only lemma is in abc's closure. The B-only lemmas are `IsFrobenius`, `eventually_isFrobenius`, the Stepanov swap, `samePairing_polygon`, `mul_parabolicDegree_le_pullback_pow` and `HasFullContactBeside.pullback_pow` **[L]**.

**Rival reading kept (untested).** Clause 8 might *help* abc without replacing anything: abc's prime selection takes a generic window prime by a union bound and Markov (track 47, p ≤ 2(4 log c)^10). A Frobenius-orbit count over Kummer sheets could pick the auxiliary prime more cheaply and improve the constant. That is a refinement of the selection step, not a route to abc from clause 8.

## 4. Readings

- **R-one (favoured): one clause, two marked-point regimes.** Supported at lemma level: the same Frobenius pull-back law (C4, `RationalMap.pow`) and the same Frobenius-stable rounding are in the closures of the Witt action, the clause-8 swap and the spectral measure **[L]**.
- **R-two: two clauses that share a lemma about ℙ¹.** The shared part is classical geometry of ℙ¹ in characteristic ℓ (pull-back multiplies contact by ℓ). The new content lives in what reads the result: the inner product on the HN curve (A) versus the local Busemann pairing β_𝔭 and its orbit invariance (B). Against R-two: β_𝔭 itself (`HeightOneSpectrum.pairing`) is in abc's closure too **[L]** (product formula). What is B-only is the *orbit invariance* of β_𝔭, which `MoveDigits` derives from F1 with sheets. So R-two reduces to "B = A + Galois datum", which is R-one. Kept as a bookkeeping alternative, not as independent content.
- **Hierarchy, not symmetry.** The two specializations are not on an equal footing. A is inside B (via 8c) and inside the base (via the spectral measure). The honest shape is: base ⊃ F at 𝔽_ℓ-points ⊃ Witt action (F1 + F2) → abc; Witt action + F at Galois sheets → RH.

## 5. Answers to the eighth-clause memo's §4 questions

- (a) *Can (8a) be stated on the cone alone, without random V?* Partly. F1 is a property of HN curves on ℙ¹ and needs no V. The identification of digit points with fibres of a pencil (F0) is where V enters, so (8a) as stated needs the pencil V + wU. The V-free part is "β_𝔭 ∘ T_𝔭 = β_𝔭 on period profiles", which is F1 applied to the reduced curve. **[R]**
- (b) *Could abc use clause 8 instead of one-prime selection?* No as a replacement (§3). Possibly as a better selection (rival reading, untested).
- (c) *Release ERH (project 14) at decl level:* not re-checked. The release is obfuscated; everything here is Sernau's rewrite.

## 6. Comparison with Scholze (MO 519575; track 15)

| Scholze | clause F |
|---|---|
| ℝ≥1 rescaling flow on the base | the digit line (ℝ₊, dμ/μ), carried by every digit point **[S]** |
| periodic orbits of length log p | circle ℝ₊/ℓ^ℤ; an arc of length 1 − s carries dimension (1 − s) log ℓ (`KeepArc`) **[S]** |
| time-p map on the char-p locus = Frobenius | F1: pull-back by u ↦ u^ℓ on ℙ¹ over 𝔽̄_ℓ = weights × ℓ = μ ↦ ℓμ **[L]** |
| Weil-type base with "differentials" | affine half F2: translations give Witt jets (jet duality); used by abc **[L]** |
| arithmetic Kodaira–Spencer class | absent |
| shtuka = global bundle with legs | absent: clause F is prime-by-prime; the ∞ leg is not a point of the flow |

Scholze's remark predicts that abc needs the "differentials" and the flow alone is not enough. The compiled proofs fit: abc needs F2 (translations), and the clause-8 side (F1 with sheets, no translations) cannot replace it.

## 7. Open

1. State F0 as a Lean structure over Sernau's `LimitBundleFiltration` and derive both `leastSaturating_pow_smul` and `Swap.parabolicDegree_pullback_nonneg` from one hypothesis (today they share lemmas, not a single statement).
2. The ∞ leg: does the digit line's μ → ∞ end play the archimedean place (the size degree d₁ = ∫ f dμ of the eighth-clause memo)? If so, clause F would have a leg at ∞.
3. Test the rival reading in §3: a Kummer-sheet clause-8 count as a replacement for the union bound in abc's prime selection.

## 8. Reproduce

```
git clone https://github.com/lsernau/abc-lean && cd abc-lean && git checkout 6b1a33c
lake exe cache get && lake build Theorems.Riemann Theorems.Abc   # ~20 min wall on 4 cores with cache
lake env lean SharedDeps.lean    # writes /tmp/depcheck/shared-report.txt
lean -o <dir>/DepCheck.olean DepCheck.lean; LEAN_PATH=$(lake env printenv LEAN_PATH):<dir> lean SpecPath.lean
```
Abstract file: `shared-axiom/` in the repo (`lake exe cache get && lake build && lake env lean Check.lean`).
