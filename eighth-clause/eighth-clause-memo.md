# The eighth clause: Frobenius at the counted primes (what RH needs from the Definition)

Dec 25 2026. Thread "Find the eighth clause for ERH". Follows `research/stepanov-over-z/stepanov-over-z-memo.md` (P4 open, three readings R1–R3).

**Marks.** **[L]** checked today on a compiled build (declaration-level proof-term dependencies). **[S]** stated in a source file head or docstring. **[R]** our reading.

**Sources.** Sernau's readable rewrite `lsernau/abc-lean` @ `6b1a33c` (Dec 18), built here: `lake build Theorems.Riemann` (Lean v4.36.0, Mathlib cache; 52 CPU-min user, 17 min wall on 4 cores, exit 0) and `lake build Theorems.Abc` (13 CPU-min more, exit 0). Heads of `Zeta/PrimeSide/Defs`, `Zeta/CastelnuovoSeveri`, `Zeta/LocalGain`, `Zeta/HeightLowerBound/Main`, `Zeta/HeightUpperBound/Main` + `Jets`, `Zeta/FixedPrime/{Main,Swap,Polygon,MoveDigits}`, `Lift/DigitPoint/Frobenius`, `Lift/FiltrationCone/LocalPairing`, `Lift/FullNorm/{Main,Interpolation}`, `ModP/SpectralMeasure/{Main,Orbit/Scalars,OsculatingCurve}`. Our notes: tracks 8, 15, basic-square-vs-agg, square-fold, witt-from-relation (sibling, PR 54).

**Tool.** `DepCheck.lean` (here and in the repo, `eighth-clause/`): a 60-line Lean metaprogram that walks the constants used by the type and value of a theorem, transitively (theorem, definition and opaque values, plus inductive constructors and recursors), and prints a path to each target name. Run with `lake env lean` against the built tree. Outputs in `reports/`.

---

## 0. Verdict

1. **P4 is settled: yes.** The proof term of `Theorems.riemannHypothesis` depends on `ModP.SpectralMeasure.exists_isTeichmullerAction` (the W(F̄_p)-action on digit characters built from s + t = 1) and on Serre's `WittVector.exists_ringHom_teichmuller` **[L]**. The path (33 steps, `reports/rh-report.txt`):

   RH → CS inequality → index inequality → `exists_localPrimeSide_le` → **`FixedPrime` (Frobenius at the counted prime p)** → `IsPeriodSum.red_digitPoint` (r periods at p record V mod p^r) → `Residue.OneDigit` → `Pencil.CheapestLifts` → `DigitPoint.ParabolicDegree` → `OsculatingCurve.le_inner_taylorFlag_fibre_hnFiltration` → `orbitMap_chart` → `exists_isTeichmullerAction_unit` → **`exists_isTeichmullerAction` (Witt action at the digit prime P)**.

   Both halves of Castelnuovo–Severi use it: the height upper bound (`HeightUpperBound.exists_nearHeightLEOn_windowStack`) and the swap lemma both reach it **[L]**. The height laws (`lipschitzHeight_coneAdd_le`) and the local-pairing law (`isLocalPairing_pairing`) do not **[L]**. The sibling thread's report (same action in the RH closure) is confirmed at proof-term level.

2. **So the Stepanov memo's "split" (P2) was wrong for RH.** RH uses **both** Frobenius roles, in one chain: Frobenius at the counted prime p (sheets permuted, `IsFrobenius`, the swap) and the Witt/Teichmüller action at the digit prime P → ∞. That is OpenAI's "two uses of Frobenius at different primes" (OERH 424–431), inside Alpöge's own RH proof. The split holds only in the other direction: **abc uses no counted-prime Frobenius** **[L]**: `SplittingHoms.IsFrobenius`, `eventually_isFrobenius`, `isFrobenius_intCoordinates`, the swap, `samePairing_polygon`, `IsLocalPairing` and `discPairing` are all absent from the closure of `Theorems.abc` (108,604 constants), while the Teichmüller action is present (via `WittVanishing.JetDuality`).

3. **Stepanov's count is the local engine of Weil's global inequality.** The swap lemma (`Zeta/FixedPrime/Swap`, RH-only) proves orbit separation by Stepanov's argument verbatim, at the counted prime **[S]**: "`1/f − 1/f′` vanishes to an order above t at the p points of ℙ¹(𝔽_p) other than 0, and its only pole, at 0, has order at most p t; so f = f′." A digit at μ is a subbundle of degree μ touching each 𝔽_p-point to order μ; Frobenius pull-back s ↦ s^p multiplies μ by p and takes p-th roots of points. So reading **R3 closes in a precise form**: globally the proof is Weil's (quadratic Castelnuovo–Severi, index inequality, positivity of H); locally, at each counted prime, the gain is computed by a Bombieri–Stepanov degree-versus-contact count on ℙ¹ over 𝔽̄_p. R2 ("Stepanov over ℤ, weakened") is partly revived: the Stepanov count is used, but per prime, not as a global auxiliary polynomial.

4. **The eighth clause** (§2): *at almost every prime 𝔭, reduction makes the time-log p map of the scaling flow on the digit line equal to Frobenius on the sheets, and the local pairing at 𝔭 is invariant along that map's orbits and separates distinct orbits.* Its consequence is "local gain ≥ Weil's term". It is the shtuka axiom ("time-p map of the flow = Frobenius on the char-p locus"), stated at the counted primes and in inequality form.

5. **Weil-type base: yes, as an intersection theory without differentials or a Kodaira–Spencer class** (§3). Compared with OpenAI's basic square, the eighth clause is the square's Frobenius-graph clause (iii), but proved as an inequality (≥, no transversality) where the square posits an equality (the lens law, dF = 0).

---

## 1. The RH-side structure in plain mathematics

Fix a Galois number field L ∋ √−1 of degree d with group G. Everything below lives on the **filtration cone** X over L: a CAT(0) cone of limits of real filtrations of an adelic model, with a sum ∔, an inner product ⟪·,·⟫, and information points 𝓘(Z) with ‖𝓘(Z)‖² = entropy of Z. (Clauses 1–3 of the Definition: height datum, information layer, pairing ≤ mutual information.)

**The digit line.** Fix a digit prime P → ∞. A random V ∈ 𝓞_L and a *profile* a (weights a_k(j, μ) ≥ 0 on sheet k = an embedding, digit j, and μ > 0) give a *digit point* ζ_a(V) ∈ X. The line μ > 0 carries the measure dμ/μ. A *period* of a prime p is an interval (t, pt]; it has mass log p. **[S]** So the μ-line with dμ/μ is a flow line on which every prime has closed orbits of length log p. **[R]**

**Height.** H : X → [0, ∞), Lipschitz envelope of the Arakelov height −∫deg y_a da. It is ≥ 0, subadditive, zero on 𝓘(Z), and bounded on Harder–Narasimhan fibres by pole discs. **[S, L for use]**

**Local pairing (local intersection number).** At a prime 𝔭 of L over p, reduction x ↦ x̄ and a Busemann pairing β_𝔭 with ⟪y, x⟫ ≤ β_𝔭(y, x) ≤ ⟪ȳ, x̄⟫ (Cornut 5.2.12 in finite rank). β_𝔭(y, x)·log N𝔭/d is the rate at which deg y grows when the lattice at 𝔭 gets denominators 𝔭^(−a) along the steps of x. **Product formula:** H − Σ_𝔭 (log N𝔭/d)·β_𝔭(·, u_𝔭) is still subadditive. The *local gain* of points y_i with Σ y_i ∔ o = 0 is Σβ(y_i, u) + β(o, u). Example: lines through (1, 0), (1, a) in L² give gain ord_𝔭(a), and the product formula reads Σ ord_𝔭(a) log N𝔭/d ≤ log house(a). **[S]**

**Residue law.** If V is uniform mod p^r, the digit point of r periods (t, pt] on all sheets reduces at 𝔭 to the reduction of 𝓘(V mod p^r). **[S]** This law is where the Teichmüller action enters RH (§0.1): its proof goes through cheapest lifts and the osculating curve (Taylor flags of a random polynomial at the digit prime, made into fibres of one subbundle filtration by the W(F̄_P)-action).

**Frobenius at the counted prime.** A permutation φ of sheets is a *Frobenius at 𝔭* if residues on sheet φk are p-th powers of residues on k and sheets stay apart mod 𝔭 (`IsFrobenius`); for almost all 𝔭, a Frobenius element c acting on conjugates is one (`eventually_isFrobenius`). Put T_𝔭(k, μ) = (φk, μ/p).
- *Coincidence:* the digit at (k, pμ) and the digit at (φk, μ) are orthogonal over L, but at 𝔭 the first acts as one more digit at the place of the second. For V uniform on [0, p²), the digit 0 over (t, pt] and over (pt, p²t] are orthogonal and both reduce to 𝓘(V mod p)‾.
- *Orbit invariance* (`MoveDigits.samePairing_polygon`): β_𝔭(y, ζ(a_s)V) does not change as the digits of the profile move up their T_𝔭-orbits; ⟪y, ζ(a_s)V⟫ does change. The excess of β over ⟪·,·⟫ comes from here.
- *Orbit separation* (`Swap.inner_red_coneAdd_le_swap`): after reduction, digits on different T_𝔭-orbits pair as if attached to independent variables. Proof: the Stepanov count of §0.3.

**Local index inequality** (`FixedPrime.Main`): with Weil's term W_p(f) = Σ_{e≥1} Σ_k ∫ f_k(p^e μ) f_{φ^e k}(μ) dμ, some test profile u above the support has W_p(f) + mass(u) ≤ Σ_i β_𝔭(ζ(a_i), ζ(u)). Example (`Polygon`): one sheet, f = 1 on (1, p²]: W_p = p − 1. **[S]**

**Castelnuovo–Severi for primes.** Put f_τ on G × ℝ₊ as a sum of trapezoids h_i φ(μ/s_i). With B = Σ_{m,σ,τ} Λ_σ(m) ∫ f_τ(mμ) f_{στ}(μ) dμ (prime powers with Frobenius σ, above a cutoff Q):

B ≤ (∫ f dμ)·(∫ f dμ/μ) + C Σ s_i h_i² ((i+1)x + log N).

The analogy, stated in the source: f plays a correspondence D on C × C, B half of D·D without the diagonal, ∫ f dμ and ∫ f dμ/μ the two degrees d₁, d₂, and the inequality is D·D ≤ 2d₁d₂. Proof: take V = U + Q^r W uniform modulo high powers of all counted primes; digit points y_i of the windows; (lower) gains at counted primes ≥ Weil's terms, and primes over Q give back r log Q ∫ f dμ, so B/d + r log Q ∫ f dμ ≤ Σ H(y_i) ("index inequality", replacing Hodge index); (upper) Σ H(y_i) ≤ z ∫ f dμ with z ≈ r log Q + d⁻¹∫ f dμ/μ, the analogue of log|σv| ≤ z; cancel r. RH needs N = 2. **[S, L for the chain]**

What each degree measures **[R]**: d₂ = ∫ f dμ/μ is entropy (number of residues, Σ log p over periods, a finite-place degree); d₁ = ∫ f dμ is size (it is paid for by the house of V, the infinite places). So the "two factors" are not symmetric: one is read by entropy at the finite places, the other by size at ∞.

## 2. The eighth clause

**Clause 8 (Frobenius at the counted primes).** For a Galois L and almost every prime 𝔭 of L over p, with Frobenius c, let T_𝔭 act on (sheets) × (digit line) by (k, μ) ↦ (c·k, μ/p). Then after reduction at 𝔭:
- (8a) *Lefschetz/invariance:* β_𝔭(y, ·) is constant along T_𝔭-orbits of period profiles (a digit at (k, pμ) counts as one more digit at (ck, μ));
- (8b) *separation:* digits on distinct T_𝔭-orbits do not interact (pair as independent);
- (8c) *residues:* r periods on all sheets reduce to 𝓘(V mod p^r) for uniform residues.

Consequence: local gain at 𝔭 ≥ Weil's term W_p(f). One-line form: *reduction at 𝔭 makes the time-log p map of the digit-line flow equal to Frobenius on the sheets, and the local pairing is invariant under it.*

Status and placement **[L/R]**:
- (8c) is **shared**: `IsPeriodSum.red_digitPoint` is in the abc closure too. It is not new; it belongs with clause 6 (residues / rad as residue divisor) and is where the Witt action (clauses 4–5) enters RH.
- (8a) and (8b) are **RH-only** and new to our list. The Lean objects: `SplittingHoms.IsFrobenius`, `FixedPrime.Swap`, `FixedPrime.MoveDigits`, `FixedPrime.Orbits`, plus `IsLocalPairing` (β(y, x) + ⟪y, z⟫ ≤ β(y, x ∔ z) for preserved pairs) and `discPairing`, which abc also does not use. The RH-only part of the decl-level closure is exactly 44 modules: 38 in `Zeta`, plus `Lift.DigitPoint.Frobenius`, `Lift.FullNorm.{Curve,Shear}`, `Lift.Pencil.{DiscPairing,JetCongruence}` and `ModP.ParabolicBundle.HNFiltration.Perturbation` (`reports/rh-only-New-modules.txt`).
- (8a)+(8b) are **theorems from clauses 1–6 plus the Frobenius permutation**, not extra axioms of the cone: the swap is proved from parabolic degrees on ℙ¹ over 𝔽̄_p (the shared Stepanov/Frobenius rounding law of step 5) and the residue law. What is genuinely added is the *datum* φ = Frobenius on sheets with the p-th-power property, i.e. the Galois structure of L at 𝔭.
- Only "≥" is needed. Weil needs Γ_F·Δ = #C(𝔽_q), which uses transversality (dF = 0). Alpöge's RH needs only gain ≥ Weil's term (each coincidence counts at least once). So clause 8 requires no differential and no transversality.

Corrections this makes:
- Stepanov memo §5 "clauses 4–5 are abc-only": **false at proof-term level**. RH uses the Witt/Teichmüller action through (8c). The accurate split is: clauses 1–6 shared; (8a)–(8b) RH-only; Witt vanishing (jet duality, Liouville at one prime, auxiliary polynomial) abc-only.
- Stepanov memo §0.2 / P2 "no theorem uses both Frobenius roles": false for RH.
- Decl-level module counts (sharper than import closure): RH touches 242 `New` modules, abc 271, shared 198 (`reports/*-New-modules.txt`). Import closure had 540/595/490 including `Lib`.

## 3. Is the base then a Weil-type intersection theory on "Spec ℤ × Spec ℤ"?

Scholze, MO 519575 para 4 (verbatim, track 15): "For diophantine problems, it is not so much the shtukas themselves that are relevant, but the space they are defined on, which is some Weil-type incarnation of Spec(ℤ) that supports a notion of 'differentials'; relatedly, the theory should yield an arithmetic Kodaira–Spencer class." His shtuka (secondhand, track 15): a bundle with an ℝ≥1 rescaling flow whose time-p map on the char-p locus is Frobenius; periodic orbits of length log p.

| Weil-base ingredient | Alpöge/Sernau base + clause 8 | OpenAI basic square |
|---|---|---|
| divisors / degree | height H ≥ 0, subadditive, product formula with local β **[L]** | grading with rebate (QGauge.ht_grade) |
| local intersection numbers | β_𝔭 (Busemann pairing, Cornut) **[S]** | lens length = mass·comass·log p |
| positivity (Hodge index) | H ≥ 0 + subadditivity ("index inequality") **[S]** | not needed for BSD rank |
| flow with periods log p | digit line μ, dμ/μ; period (t, pt] of mass log p; Frobenius rounding law makes ℝ₊/P^ℤ a circle **[S/R]** | log-frequency line x = log s, Frobenius graph = translation by j log p |
| Frobenius graph meets diagonal | clause 8: T_𝔭(k, μ) = (ck, μ/p), β invariant along orbits, gain ≥ Weil term **[L]** | posited as lens law (equality, = dF = 0) |
| C × C, two degrees | f on G × ℝ₊; d₁ = ∫f dμ (size, ∞), d₂ = ∫f dμ/μ (entropy, finite) **[S/R]** | tapes (sections) × slots (values) |
| differentials | none in clause 8; Witt jets at the digit prime are used (Taylor flags, osculating curve) but as interpolation, not as a derivative of a Diophantine function **[L/R]** | none; different only at ramified q |
| arithmetic KS class | absent | absent |

Verdict **[R]**:
- **Weil-type intersection theory: yes.** The base plus clause 8 has every ingredient Weil's proof uses except differentials, and RH provably needs no differential (only ≥). This upgrades R1 from "favoured reading" to "what the compiled proof does".
- **"Spec ℤ × Spec ℤ": only in an asymmetric sense.** The two factors are (Galois sheets × flow line) read by entropy at finite places, and size at ∞. There is no symmetric product and no diagonal as a subvariety; the diagonal appears only through the coincidence "one digit at (k, pμ) = one more digit at (ck, μ)" after reduction.
- **Shtuka: the clause is the shtuka axiom at counted primes.** "Time-log p map of the flow = Frobenius" is exactly (8a)'s T_𝔭, with the flow being μ-scaling. Missing for Scholze's object: a global bundle over S × Spec ℤ with free legs, the ∞ leg as a flow point, and differentials/KS. Scholze's remark predicts that RH needs the flow + Frobenius and abc needs differentials; the compiled proofs split exactly that way (RH: clause 8, no Witt vanishing; abc: Witt vanishing, no clause 8). **[L for the split, R for the match]**
- **Against the square:** clause 8 = the square's clause (iii) (Frobenius-translated evaluations on the log-frequency line), with two differences: Alpöge proves it as an inequality via Stepanov's count, the square posits equality (lens law, transversality); and Alpöge's Weil term is ∫ f(p^e μ) f(μ) dμ (Lebesgue dμ, the size degree), while the square's triangular weight is the overlap |I ∩ (I − j log p)| in x = log s. The square has no Gaussian layer; Alpöge's RH uses the Gaussian model (`Model.Gaussian.*` is in the RH decl-level closure). So the v3 candidate (square-fold memo) should read: (i) shared core; (ii) local Witt/A_inf data (used by both theorems); (iii) Frobenius graphs at counted primes = clause 8, needed with ≥ for RH and with = for BSD.

## 4. Readings: closed and carried

- **R1 (Weil base): closed as yes**, in the precise form above (intersection theory without differentials).
- **R3 (Bombieri ≈ Weil): closed as yes, refined.** Global Weil, local Stepanov (swap lemma), with both Frobenius roles in one chain.
- **R2 (weakened Stepanov): partly revived.** Stepanov's count is used per counted prime; no global auxiliary polynomial in RH (`WittVanishing`/`AuxiliaryPolynomial`: 0 modules in the RH decl closure).
- **Carried:** (a) whether (8a) can be stated as a property of the cone alone (β_𝔭 ∘ T_𝔭 = β_𝔭 on the closure of period profiles) without random V; (b) whether the abc proof could use clause 8 to replace one-prime selection (the "all primes at once" route was ruled out Dec 20, but that route lacked the swap); (c) the release's own ERH (project 14, track 23) was not re-checked at decl level: the release is obfuscated, and this result is for Sernau's rewrite.

## 5. Reproduce

```
git clone https://github.com/lsernau/abc-lean && cd abc-lean   # 6b1a33c
lake exe cache get && lake build Theorems.Riemann Theorems.Abc   # ~65 CPU-min with cache
lean -o <dir>/DepCheck.olean DepCheck.lean
LEAN_PATH=$(lake env printenv LEAN_PATH):<dir> lean RH.lean    # writes reports
```
Files here: `DepCheck.lean`, `RH.lean`, `Sub.lean`, `ABC.lean`, `reports/`.
