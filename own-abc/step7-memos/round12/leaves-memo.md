# Step 7 round 12: the remaining leaves of `subLeGen_r11_deep` (GL₂ block, layer cake, one-step pairing, scale, tail)

*Dec 30 2026. Lean: `own-abc/OwnAbc/S07R12Leaves/Leaves.lean` in /home/user/absolute-shtuka-extract (not committed).
Written incrementally, one section per leaf; the status block at the top is the latest.*

**Status (final for this round).** (a)–(d) done; the whole file compiles with `lake env lean` (0 errors, no `sorry`,
axioms only `propext`, `Classical.choice`, `Quot.sound`). **Composite `subLeGen_r12_deep` 493 / 14** (round 11: 596 / 117;
after (a)–(c) only, `subLeGen_r12abc_deep`: 525 / 46; release `subLeGen`: 824 / 345). The 14: one real leaf
(`JointComp` = `measureIdentity_10`) and 13 names that sit in the *statements* of the leaves `DistMaxL`, `DiscDist`,
`ConvComm` (well-definedness proofs inside the definitions truncate / discretize / ⊞) — see "What cannot be moved".

Naming: the after-(a)–(c) composite is `compat_r12abc` / `subLeGen_r12abc_deep`; `compat_r12` / `subLeGen_r12_deep` is
the final one with the (d) leaves plugged in.

| leaf (outside the 479 vocabulary) | round 11 | round 12 | Lean |
|---|---|---|---|
| `PullJetLe` | 35 | **5** inside the leaf; 0 once `StdMono`, `SymInter` are ours (d) | `pullJetLe_of`, `pullJetLe_r12` |
| `ChartRkPieces` | 18 | **0** | `chartRkPieces_of`, `chartRkPieces_r12` |
| `ToZeroDet` | 2 | **0** | `toZeroDet_of` |
| `DegForm` | 18 | **1** (= `JointComp`) | `degForm_of`, `degForm_r12` |
| `StepForm` | 17 | **1** (= `JointComp`) | `stepForm_of`, `stepForm_r12` |
| `OneStepPair` | 15 | **1** (= `JointComp`) | `oneStepPair_of`, `oneStepPair_r12` |
| `Scale` | 13 | **1** (= `JointComp`) | `scale_of`, `scale_r12` |
| `KerSplit` / `StdMulInto` / `StdTrunc` / `StdMono` | 7 / 6 / 5 / 3 | **0 / 0 / 0 / 0** | `kerSplit_of`, `stdMulInto_of`, `stdTrunc_of`, `stdMono_of` |
| `SatDiv` / `SymInter` / `ComapComp` | 4 / 2 / 0 | **0 / 0 / 0** | `satDiv_of`, `symInter_of`, `comap_comap_of` |
| `TruncPi` / `MulRank` / `ShiftPi` | 3 / 3 / 1 | **0 / 0 / 0** | `truncPi_of`, `mulRank_of`, `shiftPi_of` |
| `PullSplit` / `GenLattice` / `MeetLe` / `JetMono` / `LenSum` | 2 / 2 / 2 / 1 / 1 | **0** each | `pullSplit_of`, `genLattice_of`, `meetLe_of`, `jetMono_of`, `lenSum_of` |
| `SupInfDir` | 2 | 2 (not moved, see below) | — |
| `JointComp` | 1 | 1 (not moved) | — |

**Audit status of the (d) proofs — please read.** Every (a)–(c) theorem and `satDiv_of`, `symInter_of`, `comap_comap_of`,
`lenSum_of` are 0 beyond their statement's vocabulary and cite 0 release theorems. The other (d) proofs (`truncPi_of`,
`shiftPi_of`, `mulRank_of`, `jetMono_of`, the trunc cluster `stdMono_of` … `kerSplit_of`, `genLattice_of`,
`pullSplit_of`) are 0 outside the 479 but **cite in-vocabulary release lemmas directly** (`aEqB`, `subIff_3`,
`iffEquivIdentity`, `galoisConnectionSub_2`, `monoIdentity`, `rank_bot`, `rank_eq_rank_map_add_rank_inf_ker`,
`eIdentity_2`, `eqZeroOrPosSubsingletonLe`, `cofiniteEq`, `isGLBInProof`, `tendstoGtCofinite`, `iffIInfLeOfFinite`, …;
full lists in `audit-output.txt` under `#r12_direct`). So they are leaf replacements in the style of the `*_imported`
theorems, not hypothesis-only `*_of` layers, despite the suffix. (My scratch measurements had printed "cited directly 0"
for them because the scratch build measured constants imported from another module; the final single-file audit is
authoritative.) Turning them into hypothesis-only layers is mechanical but was not done this round.

## (a) The GL₂ block: `PullJetLe`, `ChartRkPieces` — no inverse-matrix lemmas, `Sym` multiplicativity from Mathlib

Notation: forms of degree < e in one variable X (dehomogenised binary forms), coordinates = coefficients.
For g ∈ GL₂(K) with rows ℓ₀ = g₀₀X + g₀₁, ℓ₁ = g₁₀X + g₁₁ (`rowPolynomial g k`), `Sym^e g` is the e×e matrix whose
column j is the coefficient vector of ℓ₀ʲ ℓ₁^{e−1−j} (`symPowMatrix`). The jets of a saturated family 𝔟 at g are
J_n(𝔟, g) = ⨆_e trunc_n (Sym^e g)^*𝔟_e (`SaturatedFamily.supportMemIdeal`).

Plain math:

1. [`act_mul_of`, `act_one_of`, `act_smul_of`, `map_map_of`, `map_one_of`, `map_smul_le_of`, `comap_eq_map_of`; Mathlib
   only, from the definitions of `arithmeticAction`, `Sub.map`, `Sub.comap`; release `hIdentity`, `matrixLeS`,
   `comapSubmoduleIdentity`] Matrices act on W^ι by x ↦ (Σᵢ t_{ki} xᵢ)_k; this action is multiplicative and unital, so
   images compose, the scalar c·t has image inside that of t, and **if st = 1 = ts then comap along s = map along t**.
2. [`symMul_of`; release `matrixIdentity_16`, 11 outside] **Sym(gγ) = Sym γ · Sym g.** Write H_d(Q)(a, b) =
   Σ_{k+l=d} q_k aᵏ bˡ for the homogeneous evaluation (Mathlib's `Polynomial.homogenize`, evaluated by `aeval`; our `hev`).
   Multiplying the column vector of Q (deg Q < e) by Sym^e γ gives the coefficients of H_{e−1}(Q)(λ₀, λ₁), λₖ the rows of γ
   (`hev_sum`). H is multiplicative in Q with degrees adding (`homogenize_mul`; `hev_mul`, `hev_pow`), and
   H₁(ℓₖ)(λ₀, λ₁) = g_{k0}λ₀ + g_{k1}λ₁ is the k-th row of gγ (`hev_row`). Hence column j of Sym γ · Sym g is the coefficient
   vector of (row₀ gγ)ʲ (row₁ gγ)^{e−1−j}. [`symOne_of`: Sym 1 = 1, a `simp`.] Classical: Sym^• is a functor
   (GL₂ acts on K[X,Y]_{e−1} by substitution).
3. [`symComap_of`] From 1–2: if gh = 1 = hg then (Sym^e g)^* = (Sym^e h)_* on every M.Sub (Fin e). This replaces the
   release chain `comapSubmoduleEqMatrix` ← `comapSubmoduleIdentity_24` (det Sym^e g ≠ 0, `matrixNeZero_2`) ←
   `matrixIdentity_708` ((Sym g)⁻¹ = Sym g⁻¹). **Only Mathlib's 2×2 inverse is used; no determinant of Sym^e g.**
4. [`truncCoeff_of`; release `truncEqCoeff`, 6 outside] **Frobenius residue blocks.** In degree qm, the column qj + r of
   Sym g is ℓ₀^{qj+r} ℓ₁^{qm−1−qj−r} = (ℓ₀^r ℓ₁^{q−1−r}) · expand_q(ℓ₀^φ ʲ ℓ₁^φ ^{m−1−j}), because ℓ^q = expand_q(ℓ^φ)
   (`powExpand_of`, from the `Frobenius` structure fields `poly`, `apply_eq_pow`). With deg(ℓ₀^r ℓ₁^{q−1−r}) < q, the
   coefficient at qi + r' is coeff_{r'}(ℓ₀^r ℓ₁^{q−1−r}) · coeff_i(ℓ₀^φ ʲ ℓ₁^φ ^{m−1−j}) (`expandCoeff_of`). So the
   (r', r) residue block of trunc_n · Sym^{qm} g is a scalar times trunc · Sym^m(g^φ) (`truncSym_apply`: entry (i, j) of
   trunc · Sym g is coeff_i ℓ₀ʲℓ₁^{e−1−j}; `len_mul_of`: ⌈(qm − r)/q⌉ = m).
5. [`pullJetLe_of`; release proof of `PullJetLe` = the ≤ half of `SaturatedFamily.pullEqFam`] J_n(F^*𝔟, g) ⊆
   F^*J(𝔟, g^φ)_n: each term at degree e is ≤ the term at qe (monotone in e: `StdMono` applied to the chart family
   g^*(F^*𝔟), saturated by `ChartSat`); write (Sym g)^* as (Sym g⁻¹)_* (3), split into residue blocks (`PullBnd` =
   release `pullBound`, inside the vocabulary), each block is a scalar times trunc · Sym(g⁻¹)^φ (4), drop the scalar (1),
   and turn (Sym (g⁻¹)^φ)_* back into (Sym g^φ)^* (3, with (g⁻¹)^φ g^φ = 1).
6. [`chartRkPieces_of`; release `subInfBotEq`, `comapSubmoduleEqBot_2`, `matrixNeZero_2`, `comapSubmoduleEqA_2`]
   rk (Sym^e g)^*A = rk A: by 3 the left side is rk (Sym^e g⁻¹)_*A ≤ rk A, and A = (Sym^e g)_*(Sym^e g⁻¹)_*A gives ≥
   (`RankMapLe`: rank does not grow under a matrix map = release `rank_eq_rank_map_add_rank_inf_ker` + rank ≥ 0, inside
   the vocabulary).
7. [`toZeroDet_of`] det of the chart matrix of s ∈ P¹ is 1 (`cases s; simp`).

Measured (closure / outside the 479; every new theorem 0 beyond its statement's vocabulary, 0 release theorems cited
directly): `pullJetLe_r12` 126 / **5** (release `pullJetLe_imported` 162 / 35; one layer `pullJetLe_r12a`, keeping
release `SymMul`, `TruncCoeff`: 145 / 20); `chartRkPieces_r12` 68 / **0** (99 / 18). The 5 left in `PullJetLe` are
`StdMono` (`monotoneGtTrunc`, 3, own 0) and `SymInter` (`addIdentity_104`, 2, own 0) — both shared with other leaves.
`PullBnd` (77 / 0) and `RankMapLe` (68 / 0) are leaves inside the vocabulary.

Classical sources: functoriality of Sym (Fulton–Harris, *Representation theory*, §6.1 / any text on GL₂ acting on binary
forms); Frobenius on binary forms: (αX + β)^p = α^p X^p + β^p in characteristic p.

## (b) The layer-cake pair `DegForm` / `StepForm` (one Fubini–Tonelli lemma)

Notation: J(z, x) the joint rank measure (finite on ℝ², quadrant values J(Ici a × Ici b) = rk(z_a ⊓ x_b)); mixed moment
⟨z, x⟩ = ∫ p₁p₂ dJ(z, x) (`mixedMoment`); 1_S the filtration with steps ⊤ (a ≤ 0), S (0 < a ≤ 1), ⊥ (`ofLatticeElement`);
comp φ x the monotone reparametrisation, (comp φ x)_c = ⨆_{φ(b) ≥ c} x_b (round 11).

Plain math:

1. [`layerCake_of`; Mathlib only; release `integrableGtStep_2`, `integralIdentity_16`, `ioiEqPow`, `stepEqIntegral`,
   `integrableGtProd_2`] **Signed layer cake with a weight.** For a finite measure μ, measurable f, g with g and g·f
   integrable: a ↦ ∫ g [a ≤ f] dμ − [a ≤ 0] ∫ g dμ is integrable and its integral is ∫ g f dμ. Proof: the kernel
   lk(s, a) = [a ≤ s] − [a ≤ 0] = 1_{(0,s]} − 1_{(s,0]} has ∫ lk(s, ·) = s and ∫ |lk(s, ·)| = |s| (`lk_integral`,
   `lk_abs_integral`), so (ω, a) ↦ g(ω) lk(f ω, a) is integrable on μ ⊗ Lebesgue (Tonelli: ∫|·| = |g f|), and Fubini
   swaps the integrals. [`ioi_iic_of`: ∫_{a>0} u + ∫_{a≤0} (u − t) = ∫ (u − [a ≤ 0] t), splitting ℝ.]
2. [`indData`, `ind_comp`, `oneData`, `top_comp`; structure fields only; release `stepEqIndicator` (← `comp_step`, 20
   own), `indicatorInProof_4`, `stepEqS/Top/Bot_3`] 1_{x_a} = comp [a ≤ ·] x and 1_⊤ = comp 1 x.
3. [`mom_comp`; from `JointComp`] ⟨z, comp φ x⟩ = ∫ p₁ φ(p₂) dJ(z, x) (z = comp id z, `comp_id`; J of reparametrisations
   is the push-forward). Hence ⟨z, 1_{x_a}⟩ = ∫ p₁[a ≤ p₂] dJ(z, x) and ⟨z, 1_⊤⟩ = ∫ p₁ dJ(z, x).
4. [`degForm_of`; release `prodIdentityIdentity_4`] **DegForm**: ⟨z, x⟩ = ∫ p₁p₂ dJ = (1 with g = p₁, f = p₂)
   ∫ (⟨z, 1_{x_a}⟩ − [a ≤ 0] ⟨z, 1_⊤⟩) da = integratedDegree (S ↦ ⟨z, 1_S⟩) x. Integrability from `JointL2`.
5. [`marg_snd`] J(z, y)(ℝ × [b, ∞)) = rk y_b: ℝ × [b, ∞) = ⋃ₙ Ici(−n, b) (round 11 `real_ctblUnion`), and
   ⨆ₙ z_{−n} ⊓ y_b = y_b (`InfSupDir`, `z.top`). (Replaces release `measureEqStep_3`.)
6. [`stepForm_of`; release `integrableEqStep_5`] **StepForm**: with y = 1_S, y₁ = S, so (3) ⟨z, 1_S⟩ = ⟨z, 1_{y₁}⟩ =
   ∫ [p₂ ≥ 1] p₁ dJ(z, y). Apply 1 with g = [p₂ ≥ 1], f = p₁: = ∫ (J(Ici a × Ici 1) − [a ≤ 0] J(ℝ × Ici 1)) da =
   ∫ (rk(z_a ⊓ S) − [a ≤ 0] rk S) da (`JointQuad`, 5). Integrability comes out of 1.

Leaves: `JointComp` (release `measureIdentity_10`, closure 73, **1** outside, own 1), `JointFinite`, `JointL2`,
`JointQuad`, `RankMono`, `InfSupDir` (all 0 outside). Measured: `degForm_r12` 94 / **1** (release 113 / 18),
`stepForm_r12` 94 / **1** (110 / 17); the 1 is `measureIdentity_10` in both. `degForm_of`, `stepForm_of`, `layerCake_of`
etc.: 0 beyond vocabulary, 0 cited directly.

Classical: the layer-cake (Cavalieri) representation f = ∫₀^∞ [f ≥ a] da − ∫_{−∞}^0 [f < a] da and Fubini–Tonelli; for
lattice filtrations this is the "integrated degree" (slope) formula of Harder–Narasimhan theory (deg of a filtered object
= ∫ deg of its steps).

## (c) `OneStepPair` and `Scale`

Plain math:

1. [`oneStepPair_of`; release `L2Filtration.matrixIdentity_29` ← `matrixEqStep_2` (173 own)] ⟨1_S, 1_T⟩ = rk(S ⊓ T): the
   cone pairing is the mixed moment (round 11 `cone_eq_mom_of`), and `StepForm` at z = 1_S gives
   ∫ (rk((1_S)_a ⊓ T) − [a ≤ 0] rk T) da, whose integrand is rk(S ⊓ T)·1_{(0,1]}(a) (⊤ ⊓ T = T below 0, ⊥ above 1).
2. [`piInf_of`; definitions + `iInf_inf_eq`; release `submoduleSystemSubGt`] product subspaces meet coordinatewise.
3. [`jointPi_of`; release private `sumIdentity_361`] J(⊕ⱼ xⱼ, ⊕ⱼ yⱼ) = Σⱼ J(xⱼ, yⱼ): both finite, compare on quadrants
   (`QuadUnique`): rk(⊕ x_{j,a} ⊓ ⊕ y_{j,b}) = Σ rk(x_{j,a} ⊓ y_{j,b}) by 2 and `PiRank` (release `sumIdentity_7`, inside
   the vocabulary: it is used in the definition of the product filtration `subInProof_42`).
4. [`distPi_of`; release `distIdentity_61`] d(⊕x, ⊕y)² = Σ d(xⱼ, yⱼ)² (`DistJoint` + 3 + linearity of ∫ in the measure).
5. [`addData`, `shift_comp`, `distShift_of`; release `distIdentity_17`] the shift by c is comp (· + c), so
   J(x[c], y[c]) = (+c, +c)_* J(x, y) (`JointComp`) and the distance is unchanged.
6. [`scale_of`; release `distIdentity_40`] the diagonal jet Z_q z = ⊕_{i<q} z[i] (definition `subInProof_25`), so
   d(Z_q z, Z_q z')² = Σᵢ d(z[i], z'[i])² = q·d(z, z')².

Measured: `oneStepPair_r12` 238 / **1** (release 252 / 15), `scale_r12` 217 / **1** (release 270 / 13); the 1 is again
`measureIdentity_10` (`JointComp`). New leaf `PiRank` 78 / 0. Classical: the L² (Euclidean building) metric on a product
of buildings is the ℓ² product metric; translations are isometries.

## Composite after (a)–(c)

`subLeGen_r12_of` (all leaves as hypotheses; `PullJetLe`, `ChartRkPieces`, `DegForm`, `StepForm`, `Scale`,
`OneStepPair`, `ToZeroDet` replaced by `PullBnd`, `RankMapLe`, `JointComp`, `DistJoint`, `PiRank` and the joint-measure
leaves): closure 492 = its statement's vocabulary, 0 beyond; against the 479 it has 13 outside — exactly the 13
definition artefacts below, which enter through the *statements* of its hypotheses. **`subLeGen_r12abc_deep` (release
leaves plugged in): 525 / 46** (round 11: 596 / 117; release 824 / 345).

## (d) The tail: `SatDiv`, `SymInter`, `ComapComp`, the trunc cluster, `TruncPi`/`ShiftPi`/`MulRank`, `PullSplit`, `LenSum`, `GenLattice`, `MeetLe`, `JetMono`

Notation as in (a): W^e the coefficient space of forms of degree < e; `polyMulMatrix p e e'` = multiplication by p
(W^e → W^{e'}); `trunc q e` = keep the first q coefficients; `linearMulMatrix α β e` = multiplication by αX + β;
𝔟_e the graded pieces of a saturated family; the standard q-jets J_q(𝔟) = ⨆_e trunc_q 𝔟_e (`evalEqZero_34`).

Plain math:

1. [`comap_comap_of`, `comap_one_of`; definitions + `Submodule.comap_comp`; release `comapEqV`] preimages compose and
   the identity matrix has trivial preimage.
2. [`satDiv_of`; release `FamDegNatDegreeTruncData.polynomialMvPolynomial_16`, 4 outside] **Saturation divides by X^q**:
   (X^q)^*𝔟_{e+q} = 𝔟_e. Induction on q: X^{q+1} = X · X^q as matrices (`polyMul_succ_of`, Mathlib coefficient
   computation), preimages compose (1), and the saturation axiom of 𝔟 for the linear form X ((α, β) = (1, 0)) does one
   step. Classical: a saturated graded submodule of K[X,Y] is closed under division by a linear form.
3. [`linMul_apply`, `symInter_of`; release `ValCastSuccValSuccTheory.addIdentity_104`, 2 outside] **Sym intertwines
   multiplication by a linear form**: Sym^{e+1}g · (αX + β) = (α'X + β') · Sym^e g with (α', β') = (α, β)g. Column j of
   the right side is (α'X + β')·ℓ₀ʲℓ₁^{e−1−j} (`linMul_apply`), and α'X + β' = αℓ₀ + βℓ₁, so it equals
   α·ℓ₀^{j+1}ℓ₁^{e−1−j} + β·ℓ₀ʲℓ₁^{e−j} = column j of the left side (a `ring` identity). Classical: GL₂-equivariance of
   multiplication K[X,Y]₁ ⊗ K[X,Y]_{e−1} → K[X,Y]_e.
4. **The trunc cluster** [`truncPoly_of` (trunc_q = mult. by 1 into W^q), `truncMulPoly_of`, `polyTrunc_of`,
   `truncTrunc_of`, `mapISup_of` (images commute with ⨆: left adjoint), `leStd_of`; release `powerSeriesIdentity_4`,
   `truncIdentity_3/4/6`, `truncEqPow`, `submoduleSystemEqSub`, `monotoneGtTrunc`, `leISupOfLeNatDegreeLe`,
   `powBoundInProof_388` — 14 distinct names outside, shared by four leaves]:
   - `stdMono_of`: e ↦ trunc_q 𝔟_e increases: trunc_q on W^e = trunc_q ∘ (mult. by 1 into W^{e+1}), and 𝔟_e ⊆ 𝔟_{e+1}
     under that map (the multiplicativity of the saturated family, `eqZeroOrPosSubsingletonLe`, inside the vocabulary).
   - `stdTrunc_of`: trunc_q J_{q'} = J_q for q ≤ q' (trunc_q trunc_{q'} = trunc_q, images commute with ⨆).
   - `stdMulInto_of`: X^i J_q ⊆ J_{q+i} (X^i ∘ trunc_q = trunc_{q+i} ∘ X^i on low degrees, `polyTrunc_of`; then `leStd_of`).
   - `kerSplit_of`: **0 → W^e —X^q→ W^{e+q} —trunc_q→ W^q → 0 is exact**, as a rank count rk B = rk trunc_q B +
     rk (X^q)^*B. Coefficient formulas: X^i acts by shifting up by i (`shiftPowAct_of`), trunc reads off the low
     coefficients (`truncAct_of`); hence ker X^i = 0 (`shiftKer_of`) and ker trunc_i = im X^i (`truncKer_of`); then
     rank–nullity for trunc (`rank_eq_rank_map_add_rank_inf_ker`, inside the vocabulary), B ⊓ im X^q = X^q (X^q)^*B, and
     rank–nullity again for the injective X^q.
5. [`truncPi_of`, `shiftPi_of`, `mulRank_of`; release `arithmeticActionEqCastLE`, `trunc.eq_1`, `xMemSub`,
   `arithmeticActionCons`, `subInfBotEq`, `submoduleSystemSub_5`] coordinate subspaces: a free top coordinate is a
   truncation preimage; a zero bottom coordinate is the image of X (X acts as `Fin.cons 0`, `shiftAct_of`); X is
   injective so preserves rank.
6. [`pullSplit_of`, `frame_of`, `selAct_of`; release `GradedFamily.pull.eq_1`, `arithmeticActionIdentity_10`] the
   Frobenius pull of a graded family splits over residues r < q (`Fin (qm) ≃ Fin m × Fin q`), with the pull unfolded by
   `change` and the selection matrices computed directly.
7. [`lenSum_of`, `lenLt_of`; release `icoEqExp`] Hermite's identity Σ_{r<q} ⌊(e + q − 1 − r)/q⌋ = e, by the bijection
   Fin e ≃ Σ_r Fin(len r), i ↦ (i mod q, i div q). Mathlib only.
8. [`genVal_of`, `genMeet_of`, `genLattice_of`; release `submonoidEnd_2.genIdentity_7`, `genIdentity_2`] the generator
   of 𝔟 in the cofinite lattice has rank rk 𝔟, and generators take meets of families to meets (IsGLB uniqueness against
   the cofinite limit — `cofiniteEq`, `isGLBInProof`, `tendstoGtCofinite`, inside the vocabulary).
9. [`meetLe_of`, `jetMono_of`] the meet of two families lies below each (`inf_le_left/right` pointwise); jets are
   monotone in the family (`iSup_mono` of `monoIdentity ∘ monotoneSetoid`).

Measured (closure / outside the 479): `satDiv_of` 0/0 (release 17/4), `symInter_of` 0/0 (8/2), `comap_comap_of` 0/0,
`kerSplit_of` 70/0 (102/7), `stdMulInto_of` 93/0 (99/6), `stdTrunc_of` 70/0 (76/5), `stdMono_of` 93/0 (96/3),
`truncPi_of` 70/0 (73/3), `mulRank_of` 70/0 (88/3), `shiftPi_of` 71/0 (72/1), `pullSplit_of` 77/0 (79/2),
`genLattice_of` 317/0 (319/2), `meetLe_of` 71/0 (73/2), `jetMono_of` 71/0 (72/1), `lenSum_of` 0/0 (3/1).
Intermediate composites (scratch): + `SatDiv`, `SymInter`, `ComapComp`, `TruncPi`, `ShiftPi`, `MulRank`, `MeetLe`,
`JetMono` → 512 / 33; + trunc cluster → 498 / 19; + `LenSum`, `PullSplit`, `GenLattice` → **493 / 14** (final).

Tried and dropped: `supInfDir_of` (b ⊔ − is 1-Lipschitz for val, so it commutes with directed meets, via
`directedSemilatticeSupEq`). It removes nothing — `supLeSupLeftSupLeSupRightEq` and `relLeENNReal` stay in through the
definition of ⊞ (`LimTendstoAtTopAntiData.add`) — and adds `directedSemilatticeSupEq`: 494 / 15. Not in the final file.

## Final composite and what cannot be moved

`subLeGen_r12_deep` = `compat_r12` = `subLeGen_r12_of` with ours for every leaf of (a)–(d) and release `*_imported` for
the rest: **closure 493, 14 outside the 479** (round 11: 596 / 117). Every remaining `*_imported` leaf except
`JointComp` is 0 outside the vocabulary (`#r12_beyond` in `audit-output.txt`).

The 14, ranked:

1. `L2Filtration.measureIdentity_10` (`JointComp`: the joint rank measure of two reparametrisations is the push-forward).
   A real measure-theoretic leaf, used by `DegForm`, `StepForm`, `OneStepPair`, `Scale`, `DistMaxL`, `DiscDist`. Route:
   both sides are finite measures on ℝ², so compare on quadrants (`QuadUnique`): (comp φ x)_a = ⨆_{φ(b) ≥ a} x_b, and
   the push-forward of Ici a × Ici b is {φ ≥ a} × {ψ ≥ b}, an upper set whose J-mass is rk of the meet of the
   corresponding sups — needs continuity of rk along the directed sup (`SupVal`-type, inside the vocabulary) and the
   quadrant formula for upper sets. Not attempted this round; estimated one focused session.
2. The 13 definition artefacts: `L2Filtration.{iioGt, stepGt_6, stepGt_17}`, `LeIInfLeISupTheory.{LimTendstoAtTopAntiData.add,
   directedGtStep, iioGt, stepEqIio_3, stepGt_6, stepGt_8, stepGt_10, stepGt_17}`, `CompleteRankLattice.supLeSupLeftSupLeSupRightEq`,
   `RealValuedLattice.relLeENNReal`. These are the well-definedness proofs (step functions are antitone, right-continuous,
   bounded) inside the release definitions of truncate, discretize and ⊞ on L² filtrations. They are in the *statements*
   of `DistMaxL`, `DiscDist`, `ConvComm` (the hypothesis-only `subLeGen_r12_of` already has exactly these 13 outside),
   so **no proof can remove them**. Moving them needs our own definitions of truncate / discretize / ⊞ — e.g. all three
   as `comp φ x` for φ = clamp, floor-grid, and a sum construction — and re-stating the three leaves with them. That is a
   change of statement, i.e. of the chain above `subLeGen`, not of a leaf proof.

Classical sources for (d): exactness of multiplication/truncation on polynomial coefficient spaces (any commutative
algebra text, e.g. Eisenbud, *Commutative Algebra*, §1.9 on graded modules); saturation = closure under division by
linear forms for graded submodules of K[X,Y] (Hartshorne, *Algebraic Geometry*, II.5, saturated ideals);
Hermite's identity (Graham–Knuth–Patashnik, *Concrete Mathematics*, §3.4).

Files: `own-abc/OwnAbc/S07R12Leaves/Leaves.lean` (4307 lines; lines 1–3095 are round 11 renamed, then (a)–(d), audit,
sizes) and `audit-output.txt` (full compile output, 4 m 45 s).
