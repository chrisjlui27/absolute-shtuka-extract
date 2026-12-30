# Step 7 round 4: rank invariance of the lifting model's limit data (`matrixConditionGtFinsuppSingle`)

*Dec 30 2026. Lean: `own-abc/OwnAbc/S07R4Rank/` in /home/user/absolute-shtuka-extract (not committed): `Rank.lean`
(layers R0–R2), `Core.lean` (layer R3), `Measure.lean` … `Measure4.lean` (sizes), `audit-output.txt`.
Both Lean files compile, no sorry, no axiom; every "ours" theorem cites 0 release theorems and adds 0 beyond its
statement's vocabulary.*

Release theorem: `ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory.matrixConditionGtFinsuppSingle`
(src/P/Framework/PrimePowerFiltrations/LiftingModels/Below.lean:107), part (a) of the point/hyperplane data (PH) of
the lifting model (round-3 memo §2.3). Sizes: closure without projections, run Dec 30; "out spec" = outside the
closure of the spectral theorem `ResidueGeometry.measurableSetEqIoc` (5,059); "core" = `onePointIdentity_3`.

## Status table

| piece | before (round 3) | now | Lean | size (closure; out spec) |
|---|---|---|---|---|
| rank invariance `matrixConditionGtFinsuppSingle` | one leaf, 4,425; 1,334 out spec; plain math one paragraph | **ours** `rank_of` (R0) from Lift, Move, Hyp, Opp, Transport; plain math §2 | `Rank.lean` | release 4,425; 1,334 → our layers with release leaves `rank_imported` 4,400; 1,309 |
| transport + opposite swap `appCone_2` | named | **ours** `transport_of` (R1) + `split_of` from Swap, Cone, Zero | `Rank.lean` | Swap `submoduleSystemSub_7` 1,312; 57 (all its own) |
| limit equivariance `moveSubgroupZModEq` | named | **ours** `moveLimit_of` (R2a) from FinMove, USI, LowEv, EmbAct | `Rank.lean` | 4,217; 1,179 → FinMove 1,118 (5 own) |
| hyperplane split `linearMapIdentity_3` | named | **ours** `hyperplaneSplit_of` (R2b) from HypAt, FinAdd, EmbBox | `Rank.lean` | 4,274; 1,236 |
| opposite pair `leRfl_11` & co. | named | **ours** `oppositePair_of` (R2c) from FinOpp, Bot, USI, AtTop | `Rank.lean` | ~4,264; ~1,226 |
| assembled | — | **ours** `rank_of_leaves`: 14 named leaves | `Rank.lean` | leaves outside spec ∪ core: 207 in all (largest 88) |
| **shared core**: subspace filtration well defined `rowHaEq` | unseen | **ours** `rowHaEq_of` (R3a), `boxRow_of` (R3b), `rowHaEq_of_leaves`: 8 named leaves; plain math §3 | `Core.lean` | 4,135; **1,100** → `core_imported` 4,132; 1,097 |
| good-rule calculus under the core | unseen | measured (§4); deepest: `IsGoodRule.injectiveNotMemRange` 932, plain math §4 | `Measure3.lean`, `Core.lean` audit | §4 |

**Headline.** The 1,334 is not spread over the proof: **1,100 of it is one finite-level fact**, that the subspace
filtration of a good rule does not depend on the adapted basis (`rowHaEq`). That fact is Gaussian elimination over
Z/p^{j+1} plus three invariances of the box sum (unit scaling, shear, digit carry). Underneath all three is one
Pythagoras-type identity, `IsGoodRule.injectiveNotMemRange` (932 out spec): G(E) ⊞ Off(E) = Ent(E) with
⟨G(E), Off(E)⟩ = 0. Budget of the 1,334: 932 in that identity, 168 in the rest of the core, 207 in the limit-layer
leaves outside the core (932 + 168 + 207 = 1,307, plus 2 for `onePointIdentity_3` = the 1,309 of `rank_imported`), and 25
replaced by our own elementary lemmas. The limit layer on top (ultralimit, opposite pair, transport) is bookkeeping
over named leaves; the largest single leaf outside spectral ∪ core is 88.

## 1. First finding: where the 1,334 sit

Sub-lemmas of the release proof (Measure.lean, Dec 30):

| sub-lemma (release) | role | closure | out spec | own (out spec ∪ the other rows) |
|---|---|---|---|---|
| `stableGL.atTopSubgroup` | g acts below d eventually | 1 | 1 | 0 |
| `Tag.tagAtTop` | tags live below d eventually | 3 | 3 | 2 |
| `subgroupIdentity` | lift F_p → Z/p^{j+1} | 17 | 17 | 0 |
| `toLinearMapIdentity_5` | g preserves F_p^d | 4 | 4 | 3 |
| `Tag.moveEqToLinearMap` | tag spaces move with g | 6 | 4 | 4 |
| `moveSubgroupZModEq` | equivariance of limit data | 4,217 | 1,179 | 12 |
| `belowEqIsLeft` (`linearMapIdentity_3`) | hyperplane datum splits | 4,275 | 1,237 | 18 |
| `leRfl_11`, `eventuallyGeAtTopMono`, `leRflEventuallyGeAtTop` | opposite pair at d₀ | ~4,264 | ~1,226 | 1 each |
| `appCone_2` | transport + opposite swap | 1,328 | 62 | 62 |
| — `CastLEProdNonnegTheory.submoduleSystemSub_7` | opposite swap | 1,312 | 57 | |
| residue of the theorem itself | | | | 2 |

**The 1,334 is one shared block.** The rows `moveSubgroupZModEq`, `linearMapIdentity_3` and the opposite pair each
reach ~1,200 outside the spectral theorem but only 1–18 of their own. Their common part is the finite-level
**well-definedness of the subspace filtration** `onePointIdentity_3` / `SupportSingleSubsetIsDenseTheory.rowHaEq`
(1,102 / 1,100 out spec): the intersection of the closures of `matrixZModEqOnePoint`, `rangeRenamingOnePoint`,
`finsuppSingleIdentity`, `supportSubsetRange` outside the spectral theorem is exactly 1,102 theorems.

## 2. Plain math of the rank invariance (numbered; Lean names in brackets)

**Setting** (round-3 memo §2.2–2.3). T is the directional ultralimit of the stable GL(Z/p^{j+1}) action along
V_d = `coordBoxSum G d`. Limit data: for a line, F(d) = lowOnePoint T (span{d}) = T.low(d' ↦ subspace filtration of
span{d} at level d'); for a hyperplane functional φ, H(φ) = T.embed(hyperplane filtration of G at φ). A *tag* τ is a
vector d or a nonzero finitely supported functional φ; x(τ) = F(d) or H(φ); g ∈ GL_∞(F_p) moves tags by d ↦ gd,
φ ↦ φ∘g⁻¹ [`Tag.move`].

**Theorem** [`matrixConditionGtFinsuppSingle`, `MatrixCondition_17`]. For every g, finite family of tags a_i, levels
α_i and matrix t, the rank of the configuration Σ_i t_{·i}·x(a_i)_{≥α_i} [`subInProof_85`] equals that of
Σ_i t_{·i}·x(g a_i)_{≥α_i}.

Proof.
1. *(Truncation level.)* Choose d₀ such that g and g⁻¹ act below d₀ (preserve F_p^{d₀} = `coordSubspace p d₀` and fix
   e_i, i ≥ d₀) and every a_i and g·a_i lives below d₀ (lines inside F_p^{d₀}, functionals vanishing on e_i, i ≥ d₀).
   [ours: `actsBelow_eventually`, `tagBelow_eventually`, `coord_map_eq`; release `stableGL.atTopSubgroup`,
   `Tag.tagAtTop`, `toLinearMapIdentity_5`.] Elementary.
2. *(Lift.)* Lift g to g₁ ∈ GL_∞(Z/p^{j+1}) acting below d₀ and reducing to g mod p [(Lift) `LiftBelow`; release
   `subgroupIdentity`, 17 theorems]. Classical: GL_m(Z/p^k) → GL_m(F_p) is onto since Z/p^k is local.
3. *(Shape of the data at level d₀.)* For a tag τ below d₀ put B_τ = span{d} or ker φ ∩ F_p^{d₀} [ours `tagSpace`]. Then
   x(τ) = F(B_τ) for a line, and x(τ) = E(B_τ) ⊞ c for a hyperplane, where E(B) = T.embed(subspace filtration of B at
   the fixed level d₀) [`existsIsUnitFactorial`] and c = T.embed(hyperplane correction at d₀) [`spanRangeSubgroupZMod`]
   [(Hyp) `HyperplaneSplit`, release `linearMapIdentity_3`]. And B_{gτ} = g(B_τ) [ours `tagSpace_move`].
4. *(Equivariance.)* The limit action b_{g₁} sends F(B) ↦ F(gB) and E(B) ↦ E(gB) for B ⊆ F_p^{d₀}
   [(Move) `MoveLimit`, release `moveSubgroupZModEq`]; in particular it fixes a := E(F_p^{d₀}).
5. *(Opposite pair.)* a and c are opposite (a ⊞ c = 0), and all F(B), E(B) (B ⊆ F_p^{d₀}) have cancelling pairings on
   steps against (a, c) [(Opp) `OppositePair`, release `leRfl_11`, `eventuallyGeAtTopMono`, `leRflEventuallyGeAtTop`].
6. *(Transport and swap.)* Abstract lemma [(Tr) `ConfigTransport`, release `appCone_2`]: let ψ be a rank-preserving
   endomorphism fixing a, (a, b) opposite, ψ x_i = x'_i, ψ y_i = y'_i, all with cancelling pairings for (a, b). Then
   rank Σ t·(c_i ? x'_i : y'_i ⊞ b)_{≥α} = rank Σ t·(c_i ? x_i : y_i ⊞ b)_{≥α}. Proof [ours `transport_of`]: ψ preserves
   rank, so the right side equals the rank of the ψ-image, which is the configuration of x'_i and y'_i ⊞ ψb [(Cone)
   `ConeFunctorial`]; ψb is again opposite to a (ψa = a), and replacing one opposite of a by another does not change the
   rank of such a configuration [(Swap) `OppositeSwap`, release `CastLEProdNonnegTheory.submoduleSystemSub_7`, 57 of
   its own: pass to the graded system along a, where both opposites become the same `a'`, `existsSub_8`]. The `if` is
   split into two configurations [ours `split_of`].
7. Apply 6 with ψ = b_{g₁}, x = F(B_{a_i}), y = E(B_{a_i}), x' = F(B_{g a_i}), y' = E(B_{g a_i}), c_i = "a_i is a line".
   [ours `rank_of`]  ∎

**One layer down: steps 3–5 from finite-level facts plus generic ultralimit facts.**
* 4 [ours `moveLimit_of`]: at every level d ≥ d₀ the finite-level action moves the subspace filtration of B to that
  of gB [(FinMove) `FiniteMove` = release `subgroupZModEqMatrixZMod` + `matrixZModEqOnePoint`]; subspace filtrations
  have an ultralimit [(USI) `SubspaceUSI`, `rangeRenamingOnePoint`]; the limit action commutes with low (structure
  field `act_low`), the ultralimit sees only the tail [(LowEv) `LowEventually`, `DirectionalUltralimit.lowIdentity_2`],
  and the embedding is equivariant [(EmbAct) `EmbedAct`, `DirectionalUltralimit.stepEq`].
* 3 [ours `hyperplaneSplit_of`]: the hyperplane filtration is computed at any level past the support
  [(HypAt) `HyperplaneAt`, `finsuppSingleIdentity`] as subspace(ker φ ∩ F_p^{d₀}) ⊞ correction; T.embed preserves this
  box sum because pairing with V_d is additive on it [(FinAdd) `FiniteAdditive`, `onePointIdentity_9` +
  `onePointEqRangeRenaming`; (EmbBox) `EmbedBox`, `DirectionalUltralimit.distIdentity_27`].
* 5 [ours `oppositePair_of`]: at the finite level Vf G d₀ and the correction are opposite and every subspace filtration
  below d₀ cancels pairings against them [(FinOpp) `FiniteOpposite`, `supportSubsetRange` + `eqOrNeElim_2`], V_d is
  the subspace filtration of 0 [(Bot) `BotIsBox`, `onePointEqRangeRenaming`], and opposition/cancellation pass to the
  embedding and to ultralimits [(AtTop) `OppositeLimit`, `DirectionalUltralimit.atTopLow`].
So the limit statement is bookkeeping over the finite-level statements (FinMove, USI, HypAt, FinAdd, FinOpp, Bot), which
all rest on one fact, §3.

## 3. The shared core: the subspace filtration is well defined (`rowHaEq`, 1,100 out spec)

**Definitions.** For a good rule G at level j put R_true = G⁺ := `lowDigitExtension G` (entropy filtration of digit 0
⊞ G of the higher digits; a rule at level j+1) and R_false = G↑ := `G.up (j+1)` (G of the low j digits). An *adapted
basis* (g, s) of B ⊆ F_p^d at level d [`IsAdaptedBasis`]: g ∈ GL_∞(Z/p^{j+1}) acting below d, s ⊆ [0, d), B = span of
the reductions of the columns g e_l, l ∈ s. Its box sum is Σ(g, s) = ⊞_{l<d} R_{l∈s}(L_l), L_l = linear form of the
column g e_l [`adaptedBoxSum`]. The subspace filtration [`subspaceFiltration G B d`] is Σ of a chosen adapted basis.

**Theorem** [`rowHaEq`, via `onePointIdentity_3`]. Σ(g, s) = Σ(g', s') for two adapted bases of the same B at level d.

Proof [ours: `Core.lean`, `rowHaEq_of`, `boxRow_of`].
1. The two bases differ by a permutation π and a matrix M ∈ GL_d(Z/p^{j+1}) with M_{αβ} ≡ 0 mod p for α ∈ s, β ∉ s
   (block upper-triangular mod p) [(Change) `BasisChange`, release `isUnitEqFinsupp`, 38 theorems: linear algebra].
2. The box sum can be read in any order [(Reindex) `BoxReindex`, release `spanIdentity_84`]; the linear form of a
   combination of columns is the combination of the linear forms [(LinForm) `fromBlocksIdentity_3`]; the columns form a
   uniform tuple [(Unif) `submoduleZModGt`]. So it suffices that ⊞_α R_{α∈s}(Σ_β M_{αβ} E_β) = ⊞_α R_{α∈s}(E_α) for a
   uniform tuple E [(RowInv) `BoxRowInvariance`, release `spanIdentity_98`]. [ours `rowHaEq_of`]
3. Gaussian elimination over the local ring Z/p^{j+1} respecting the block: such M is a product of (i) a row scaled by a
   unit, (ii) row l' added to row l when l' ∈ s or l, l' ∉ s, (iii) p·(row l') added to row l [(Elim) `GaussElim`,
   release `zModIsUnit`, 16 theorems; classical]. [ours `boxRow_of`, with `rows_*` for the matrix-to-tuple dictionary]
4. Each elementary operation keeps the tuple uniform and the box sum fixed:
   (i) [(Scale) `RowScale`] unit invariance of G↑ and G⁺ (`valuationEqOne_23`: IsGoodRule.unit, and for G⁺
       `IsGoodRule.valuationEqOne_28`, a carry computation using `addIdentity_163` with `Le G entropy`);
   (ii) [(Add) `RowAdd`] the shear identity R_c(L + L') ⊞ R_{c'}(L') = R_c(L) ⊞ R_{c'}(L') for c → c' (`Le R_c R_{c'}`:
       `iioLePow` from the axioms `flat : Le G G`, `le_lowDigitExtension : Le G↑ G⁺` and `IsGoodRule.eqvReflEqv_2 :
       Le G⁺ G⁺`), plus regrouping a box sum of independent centred equivariant filtrations two terms at a time
       (`spanIdentity_85`, `flatMem`, `FixCondition.spanIdentity_39`);
   (iii) [(Carry) `RowCarry`] the digit carry G⁺(L + pL') ⊞ G↑(L') = G⁺(L) ⊞ G↑(L') (`addIdentity_287`,
       `IsGoodRule.addIdentity_44`: adding p·L' changes only the higher digits, where G sees L' through G↑).

So the well-definedness is **Gaussian elimination over Z/p^{j+1} + invariance of the box sum under each elementary
operation**, the second being the *good-rule calculus at level j+1*: G↑ and G⁺ are centred equivariant, unit
invariant, shear-related (`Le`) and satisfy the carry identity. Classical analogue: the norm/filtration on a
sub-lattice defined through an adapted basis is basis-independent because the change of adapted basis lies in a
parahoric (block-triangular mod p) subgroup generated by elementary matrices — the Iwahori/Bruhat–Tits
bookkeeping. Not citeable verbatim: the invariances (i)–(iii) are properties of the framework's filtration rules.

## 4. Under the core: the good-rule calculus and the identity G ⊞ Off = Ent

Sizes (`Measure3.lean`, `Core.lean` audit; out spec / own = outside spec ∪ the other rows of the same split):

| release lemma | content | closure | out spec | own |
|---|---|---|---|---|
| (Scale) `valuationEqOne_23` | unit invariance of G↑, G⁺ | 4,033 | 998 | 4 |
| (Add) `iioLePow` | shears `Le R_c R_c'` | 4,035 | 1,000 | 0 |
| (Carry) `addIdentity_287` | digit carry | 4,047 | 1,012 | 8 |
| `elimMemRange` / `exactsAddIdentity` | G↑, G⁺ centred equivariant | 4,032 / 4,031 | 997 / 996 | 1 |
| `flatMem`, `FixCondition.spanIdentity_39` | regroup box sums of independent terms | 1,193 / 62 | 475 / 10 | 1 / 4 |
| (Elim) `zModIsUnit` | Gaussian elimination mod p^{j+1} | 16 | 16 | 14 |
| (Change) `isUnitEqFinsupp` | change of adapted basis | 38 | 38 | 37 |
| `IsGoodRule.valuationEqOne_28` | G⁺ unit invariant | 4,005 | 970 | 3 |
| `IsGoodRule.eqvReflInd` | G⁺ centred equivariant | 1,230 | 513 | 3 |
| `IsGoodRule.eqvReflEqv_2` | Le G⁺ G⁺ | 4,009 | 974 | 3 |
| `IsGoodRule.matrixGtIndicatorBase` | properties of G↑ | 4,024 | 989 | 20 |
| `IsGoodRule.addIdentity_44` | carry for G⁺ | 1,257 | 540 | 5 |
| `Le.valuationLeSize` | iterate a shear | 455 | 52 | 1 |
| **`IsGoodRule.succHG`** | **Le G Ent** | 3,980 | 945 | 7 |
| **`IsGoodRule.injectiveNotMemRange`** | **G ⊞ Off = Ent, ⟨G, Off⟩ = 0** | 3,967 | **932** | 0 |

So every operation of §3 reaches the same ~930-theorem block through `succHG : Le G (entropyFiltration W)`, which is
`injectiveNotMemRange` plus 7 theorems.

**Plain math of `injectiveNotMemRange`** (IsGoodRule.lean:327). Notation for a uniform E : Ω → Z/p^j: Ent = entropy
filtration of E; Win, Off = digit filtrations of E with weights 1_window, 1 − 1_window on each digit (`windowDigitFiltration`,
`offWindowDigitFiltration`); m_W = `windowMass η`. Good-rule axioms used: asymptotic (G(E) is strongly asymptotic to
Win(E) in the direction of the truncated entropy sum), mass (⟨Ent, G⟩ = j·m_W).
1. Digit calculus: Win ⊞ Off = Ent, ⟨Win, Off⟩ = 0, |Win|² = j·m_W, ⟨Ent, Off⟩ = |Off|² (private lemmas
   `subalgebraIdentity_12`, `matrixEqZero_68`, `powEqMul_24`, `matrixEqSubalgebra`, from `spanRangeIdentity`: digit
   filtrations are additive in the weight, with ⟨γ-filtration, γ'-filtration⟩ = Σ_i ∫ γγ' dm, and
   `spanRangeIdentity_2`: weight 1 gives Ent, the chain rule for the digits of a uniform variable).
2. ⟨G, Off⟩ ≤ ⟨Win, Off⟩ + δ(G, Win)·|Off| = 0: pairing against Off is 1-Lipschitz for the asymptotic distance δ along
   the truncated entropy sum, as Off cancels pairings against its opposite pair (`matrixSpanRange`,
   `matrixBound_28`); δ(G, Win) = 0 by the asymptotic axiom.
3. |G|² = |Win|² = j·m_W (`IsGoodRule.powEqFinrank`, the asymptotic axiom again).
4. Expand |Ent − (G ⊞ Off)|² (G, Off fixed by the stabiliser of E, `matrixIdentity_74`):
   |Ent|² + |G|² + |Off|² + 2⟨G,Off⟩ − 2⟨Ent,G⟩ − 2⟨Ent,Off⟩ = (j m_W + |Off|²) + j m_W + |Off|² + 2⟨G,Off⟩ − 2 j m_W − 2|Off|²
   = 2⟨G, Off⟩ ≤ 0. Hence G ⊞ Off = Ent and ⟨G, Off⟩ = 0. ∎
Classification: step 4 is the equality case of a Pythagoras/Cauchy–Schwarz estimate (classical in form); steps 1–2 are
the framework's digit-filtration calculus over the prime digit model D.

Split of `injectiveNotMemRange` (932 out spec; residue 5): `spanRangeIdentity` 697 (own 0), `spanRange_5` 677,
`matrixSpanRange` 636 (own 37), `spanRangeIdentity_2` 565 (own 7), `matrixIdentity_74` 374 (own 2),
`IsGoodRule.powEqFinrank` 842 (own 129), `existsIndRangeIdentity` 76, `matrixBound_28` 4. **Where understanding stops:**
the digit-filtration calculus (`spanRangeIdentity`, `spanRange_5`, `spanRangeIdentity_2`, `matrixSpanRange`), i.e. how
the prime digit model's weighted filtrations of the digits of a uniform variable add up to its entropy filtration.
Not read this round. It is the framework's own vocabulary (entropy filtrations of uniform variables in the Gaussian
model), with a classical shadow (chain rule of entropy for the digits of a uniform Z/p^j-variable; independence ⇒
orthogonality).

## 5. Lean written this round

All "ours" theorems: `#r4_direct` = 0 release theorems cited; `#r4_proof` = 0 beyond the statement's vocabulary
(audit in `audit-output.txt`; see there for the exact closure numbers). Hypotheses are `def … : Prop`, universally
quantified like round 3. The `*_imp` theorems discharge each leaf by the release, for measurement only.

**`Rank.lean`**

| layer | ours | replaces | leaves (release; closure / out spec / own = out spec ∪ other leaves / out spec ∪ core) |
|---|---|---|---|
| R0 | `rank_of` (+ `actsBelow_eventually`, `tagBelow_eventually`, `tagSpace_move`, `coord_map_eq`, …) | `matrixConditionGtFinsuppSingle` | Lift, Move, Hyp, Opp, Transport |
| R1 | `transport_of`, `split_of` | `appCone_2`, `subSubmoduleSystemGt` | (Swap) `submoduleSystemSub_7` 1,312 / 57 / 57 / 57; (Cone) `coneIff` + `coneInProof_4` + `coneIdentity` + `appMatrix_2` 520 / 2 / 2; (Zero) `Sub.matrixEqBot` 69 / 0 |
| R2a | `moveLimit_of` (+ `coord_mono`, `actsBelow_mono`) | `moveSubgroupZModEq` | (FinMove) `matrixZModEqOnePoint` + `subgroupZModEqMatrixZMod` 4,153 / 1,118 / 5 / 16; (USI) `rangeRenamingOnePoint` 4,196 / 1,158 / 1 / 56; (LowEv) `lowIdentity_2` 422 / 11 / 2 / 10; (EmbAct) `stepEq` 90 / 1 / 1 / 1 |
| R2b | `hyperplaneSplit_of` | `linearMapIdentity_3` | (HypAt) `finsuppSingleIdentity` 4,183 / 1,148 / 12 / 46; (FinAdd) `onePointIdentity_9` + `onePointEqRangeRenaming` 4,225 / 1,190 / 3 / 88; (EmbBox) `distIdentity_27` 1,231 / 31 / 0 / 29 |
| R2c | `oppositePair_of` | `leRfl_11`, `eventuallyGeAtTopMono`, `leRflEventuallyGeAtTop` | (FinOpp) `supportSubsetRange` + `eqOrNeElim_2` 4,219 / 1,184 / 0 / 82; (Bot) `onePointEqRangeRenaming` 4,140 / 1,105 / 0 / 3; (AtTop) `atTopLow` 1,242 / 39 / 7 / 36 |
| — | (Lift) `subgroupIdentity` | | 17 / 17 / 0 / 0 |
| all | `rank_of_leaves` | | `rank_imported` 4,400 (release 4,425) / 1,309 / residue 1 (`toLinearMapInProof`, in the vocabulary of `Tag.move`) / 207 |

**`Core.lean`**

| layer | ours | replaces | leaves (closure / out spec / own) |
|---|---|---|---|
| R3a | `rowHaEq_of`, `rule_congr` | `rowHaEq` | (Change) `isUnitEqFinsupp` 38 / 38 / 16; (Reindex) `spanIdentity_84` 4,068 / 1,033 / 10; (LinForm) `fromBlocksIdentity_3` 4 / 4 / 4; (Unif) `submoduleZModGt` 90 / 90 / 0; (RowInv) → R3b |
| R3b | `boxRow_of`, `step_transfer`, `rows_one/_update/_smul/_add` | `spanIdentity_98` (+ `updateRowEqUpdate`) | (Elim) `zModIsUnit` 16 / 16 / 14; (Scale) 4,034 / 999 / 4; (Add) 4,051 / 1,016 / 0; (Carry) 4,058 / 1,023 / 7 |
| all | `rowHaEq_of_leaves` | | `core_imported` 4,132 (release 4,135) / 1,097 / residue 0 |

## 6. Corrections to round 3

1. Round 3 (§2.3a, §6.2) described the rank invariance as "bookkeeping on top of the equivariance of G". Confirmed for
   the limit layer (steps 1–7 of §2: ~0 theorems of their own), but the weight is not the equivariance: **1,100 of the
   1,334 is the finite-level well-definedness of the subspace filtration** (`rowHaEq`), shared by every finite-level
   leaf (equivariance, square integrability, hyperplane split, additivity, opposite pair).
2. Round 3 named `appCone_2` (`submoduleSystemSub_7`) as a sub-lemma to read. It is small: 57 theorems outside the
   spectral theorem, all its own (pass to the graded system along `a`, `existsSub_8`, where any two opposites of `a`
   have the same image).
3. Round 3 named `moveSubgroupZModEq`, `belowEqIsLeft`/`linearMapIdentity_3` as separate sub-lemmas. They have 12 and
   18 theorems of their own. Their ~1,200 outside the spectral theorem is the same core.
4. The 1,334 also contains ~20 release theorems that our elementary lemmas replace (`stableGL.atTopSubgroup`,
   `Tag.tagAtTop`, `toLinearMapIdentity_5`, `Tag.moveEqToLinearMap`, `subalgebraInProof_33`, …): `rank_imported` is
   4,400 / 1,309 against the release's 4,425 / 1,334.

## 7. What still resists (ranked by weight; smallest sub-lemma, and why)

1. **`IsGoodRule.injectiveNotMemRange`** (932 out spec, 0 own; reached through `IsGoodRule.succHG`, 945). Plain math §4
   is done; it reduces to the **digit-filtration calculus**: `spanRangeIdentity` (697), `spanRange_5` (677),
   `matrixSpanRange` (636, 37 own), `spanRangeIdentity_2` (565, entropy chain rule over the digits), `matrixIdentity_74`
   (374), `IsGoodRule.powEqFinrank` (129 own). The Pythagoras step is classical in form; the digit calculus is the
   framework's own. Next: write `injectiveNotMemRange_of` (§4 steps 1–4) with these as hypotheses, then read
   `spanRangeIdentity_2`.
2. The rest of the core, outside spectral ∪ (1) (`Measure4.lean`): `rowHaEq` 168 in all. Per lemma: (Reindex)
   `spanIdentity_84` 101, (Carry) `addIdentity_287` 80, (Add) `iioLePow` 68, (Scale) `valuationEqOne_23` 66,
   `IndepIsDenseTheory.addIdentity_163` 22, `IsGoodRule.addIdentity_44` 21, `IsGoodRule.eqvReflInd` 5, `flatMem` 1.
   So the good-rule calculus itself (centred equivariance of G⁺, shears, carry, unit invariance) is small once (1) is
   granted: bookkeeping over (1).
3. Specific finite-level leaves outside spectral ∪ core (207 in all): (FinAdd) 88, (FinOpp) 82, (USI) 56, (HypAt) 46,
   (AtTop) 36, (EmbBox) 29, (FinMove) 16, (LowEv) 10. Each is a computation with adapted bases at a fixed level, or a
   limit identity of the directional ultralimit. Writable as further `_of` layers.
4. (Swap) `submoduleSystemSub_7`, 57 own: graded system along an opposite pair; writable.
5. Classical and small: (Lift) 17 (GL_m(Z/p^k) → GL_m(F_p) onto); (Elim) 16 (Gaussian elimination over a local ring);
   (Change) 38; (Unif) 90 (columns of an invertible matrix give independent uniform linear forms).

## 8. Files
`own-abc/OwnAbc/S07R4Rank/Rank.lean` (R0–R2, imported leaves, audit), `Core.lean` (R3, imported leaves, audit, split of
`injectiveNotMemRange`), `Measure.lean` (first-layer sizes), `Measure2.lean` (core identification, module histogram),
`Measure3.lean` (good-rule calculus sizes), `Measure4.lean` (core outside the identity), `audit-output.txt` (final audit of Rank.lean and Core.lean),
`audit-output-run1.txt`, `audit-core-run1.txt` (first audit runs, before the equation-lemma fixes: those still cited
`box.congr_simp`, `mvPolynomialEqAeval.congr_simp` and four `.eq_1` lemmas; the leaf sizes are the same).
