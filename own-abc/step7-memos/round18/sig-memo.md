# Step 7 round 18: the other half of the tail signature `powBoundInProof_565`, and partner existence

*Dec 31 2026. Lean: `own-abc/OwnAbc/S07R18Sig/` in /home/user/absolute-shtuka-extract (not committed).
`Sig.lean` compiles (no sorry, autoImplicit false). Axioms of every ours-theorem: propext, Classical.choice, Quot.sound.
Audit output: `S07R18Sig/audit-output.txt`; sizes `measure-output.txt`, `measure2-output.txt`.*

## Status table

| piece | before (round 4) | now | Lean (`Sig.lean`) | release → release leaves plugged into our layers |
|---|---|---|---|---|
| near-orthogonality `ZModTailDistSigData.matrixLeMul_5` | never read (989) | plain math §3; **ours** `matrixLeMul_6_of`, `matrixLeMul_5_of` | (A) | 989 → 987 |
| ultrapower `existsDiagAct` | never read (537) | §4; **ours** `diagLim_of`, `diagOne_of`, `existsDiagAct_of` | (C) | 537 → 536 |
| ultralimit of signatures `ZModTailDistSigData.existsLimSig` | never read (1,631) | §5; **ours** `limPairConst_of`, `limBoxConst_of`, `limBal_of`, `limTail_of`, `rankH_of`, `tightH_of`, `limSig_of`, `existsLimSig_of` | (B) | 1,631 → 1,624 |
| lower bound `ZModTailDistSigData.powBoundInProof_176` (new: **flag 1**) | not seen | §6; **ours** `lowExtremal_of`, `lowGram_of`, `powBoundInProof_176_of` | (E) | 2,236 → 2,235 |
| tail signature `powBoundInProof_565` | assembly not read (3,940) | §2; **ours** `powLeNorm_of`, `powBoundInProof_565_of` | (D) | 3,940 → 3,940 (release pieces) / 3,941 (all our layers) |
| partner existence `algebraMapEqIsUnit` | P1–P7 measured, P3 read | §7; **ours** `algebraMapEqIsUnit_of` | (F) | 4,235 → 4,234 / 4,236 (all our layers) |

Every ours-theorem cites **0 release theorems under the strict check** (`#r18_direct2`: equation lemmas, projections,
instances skipped) and adds **0 beyond its statement's vocabulary** (`#r18_rows`), except `existsLimSig_of` with 3 beyond,
which are the equation lemmas `ZModTailDistSigData.H₀.eq_1`, `.fromBlocksIdentity.eq_1`, `.sig.eq_1` (`rw` unfolding
definitions; the
`*.congr_simp` lemmas that `simp` generated earlier were removed by rewriting with `rw`/`funext`).

**Method note.** Each hypothesis structure (`IndepFacts`, `DiagFacts`, `LimFacts`, `LowFacts`, `AsmFacts`, `PartnerFacts`)
has fields typed `type_of% @releaseLemma`: the field type is the release statement verbatim, elaborated, with no
reference to the release theorem (the strict check confirms). `*_release` instances plug the release lemmas in; the
`*_imp` theorems are the imported versions; `asmFacts_ours`/`partnerFacts_ours` plug our layers into each other.

## 0. Route and measurements (closures without projections)

`measurableSetEqIoc` (spectral theorem) → `algebraMapEqIsUnit` (4,235) → `powBoundInProof_565` (3,940) →
{`matrixBound_54` 3,153 (rounds 4–17), `existsLimSig` 1,631, `existsDiagAct` 537, `matrixLeMul_5` 989,
**`powBoundInProof_176` 2,236**}.

| leaf of `powBoundInProof_565` | closure | own outside the other leaves | outside the core of rounds 4–17* |
|---|---|---|---|
| `matrixBound_54` | 3,153 | 1,679 (vs the three named siblings) / 1,396 (vs all direct citations) | 0 (it is in the core) |
| `existsLimSig` | 1,631 | 151 / 92 | 231 |
| `existsDiagAct` | 537 | 159 / 11 | 239 |
| `matrixLeMul_5` | 989 | 32 / 25 | 32 |
| `powBoundInProof_176` | 2,236 | — / 304 | 596 |
| `powBoundInProof_565` total | 3,940 | 365 outside the first four | **788** |
| `algebraMapEqIsUnit` total | 4,235 | — | **1,083** |

*core = `tendstoGtValuationBound` ∪ `OnePointHzTheory.existsSubmonoidEndSub` ∪ `matrixBound_54` (3,153; the first two
alone are 1,690, against which `powBoundInProof_565` has 2,250 outside, of which 1,463 is `matrixBound_54`).

**Flag 1 (changes the picture).** The "other half" has four pieces, not three: the assembly cites
`ZModTailDistSigData.powBoundInProof_176` (every exact signature has |b′|² ≥ S²/2), and that is the largest piece outside
the core (596 of the 788).

**Flag 2 (changes the picture).** Of the 788 outside the core, almost everything is **two constructions**:
- `FiniteMassSubmoduleSystem.existsSub` (1,161; 501 outside the core): *every filtration acquires an opposite after a
  rank-preserving extension* (proved by `ultrafilterLeAtTop_2`, 1,136, all own: an ultralimit of discretized splittings).
  It is used twice: by `existsZModFix` (fixed vector → fixed opposite; 503 outside the core) and, through
  `existsExistsSubTriv`, by the Gram bound `powBoundInProof_325`/`matrixLePow_8` (513 outside the core). Their union is
  1,965: they are the same block.
- `existsSubGtCls` (486; 198 outside the core): existence of the ultraproduct of mass-1 systems.

With these two added to the core: `powBoundInProof_565` has **285** outside; `powBoundInProof_176` 95, `existsLimSig`
130, `existsDiagAct` 16; `algebraMapEqIsUnit` 580 (`measure2-output.txt`).

## 1. Setting (as round 4 §2)

M a mass-1 system with the stable GL action a (GL = `eventuallyFixingGL p`); M.F the CAT(0) cone of L²-filtrations
(pairing ⟨·,·⟩ = `conePairing`, box sum ⊞, radius |·|). X a point–hyperplane model, f_i, h_i, V′, S = `X.S` = radius of
the star. A *signature* Φ of tolerance ε [`ZModTailDistSigData X ε`]: a GL-equivariant line family H on F_p^(∞) whose
H₀ = H(e₀) imitates the star up to ε (fields `tail`, `norm`, `mean`, balance `comapBoundZeroLeOneLe`,
`hMatrixBound_5`, extremality `finsuppEqAdd`). Derived: b = box limit of the isometric orbit H(e_n) (GL-fixed),
b′ = `fromBlocksIdentity` = b ⊞ ((p+1)/2)h₀, sig = H₀ ⊞ ((p+1)/2)V′. For an exact signature (ε = 0):
⟨sig, b′⟩ = |b′|² [`matrixEqPow_9`] and |sig|² = S² [`sigEqPow`]. X^∨ the dual model, w the transposition (0 1).
*Complement datum* [`SublatticeMemMemIsComplData a`]: every GL-fixed u has, in some rank-preserving image, an opposite
splitting all images.

## 2. The tail signature `powBoundInProof_565` (assembly; ours `powBoundInProof_565_of`)

**Statement.** Given an extension j: O₀ → O₁ with a complement datum on O₀, a compatible family 𝒢 and i₀: after a
further extension i there is an **exact** signature Φ of X = 𝒢 i₀ (transported), balanced against every 𝒢 k, with
**|Φ.b′|² ≤ S²/2**.

**Proof.**
1. ε_n = 1/(n+1) → 0 along a free ultrafilter on ℕ (`hyperfilter`).
2. [`matrixBound_54`, rounds 4–17] For each n: an ε_n-dominating, ε_n-balanced ε_n-signature Φ_n of X and an
   ε_n-signature Ψ_n of X^∨ with ⟨Ψ_n.sig, Ψ_n.b′⟩ − ε_n ≤ ⟨Φ_n.sig, w·Ψ_n.b′⟩.
3. [`matrixLeMul_5`, §3] ⟨Φ_n.b′, w·Ψ_n.b′⟩ ≤ ε_n |Ψ_n.b′|.
4. [`existsDiagAct`, §4] The ultrapower T of O₁, with diagonal embedding E.i.
5. [`existsLimSig`, §5] Φ′ = ultralimit of Φ_n (moved by j), Ψ′ = ultralimit of Ψ_n: exact signatures of the
   transported X, X^∨, with b′ and sig the ultralimits, balance inherited.
6. Let w = w·Ψ′.b′; it is the ultralimit of w·Ψ_n.b′ (the action commutes with ultralimits, `srcEqLim`). Passing to the
   limit in 3 (|Ψ_n.b′| converges): ⟨Φ′.b′, w⟩ ≤ 0. Passing to the limit in 2 and using ⟨Ψ′.sig, Ψ′.b′⟩ = |Ψ′.b′|²:
   |w|² ≤ ⟨Φ′.sig, w⟩.
7. **Two-vector lemma** [private `powLeNorm`; ours `powLeNorm_of`]: if |u|² ≤ ⟨σ,u⟩, |w|² ≤ ⟨σ,w⟩ and ⟨u,w⟩ ≤ 0, then
   |u|² + |w|² ≤ |σ|². (⟨σ,u⟩ + ⟨σ,w⟩ ≤ ⟨σ, u⊞w⟩ ≤ |σ||u⊞w| and |u⊞w|² = |u|²+|w|²+2⟨u,w⟩.) With σ = Φ′.sig,
   u = Φ′.b′: |Φ′.b′|² + |Ψ′.b′|² ≤ S².
8. [`powBoundInProof_176`, §6] |Ψ′.b′|² ≥ S(X^∨)²/2 = S²/2 (S is invariant under transport and duality). Hence
   |Φ′.b′|² ≤ S²/2.

Classical content: 7 is the Hilbert-space fact that two mutually obtuse vectors in the "acute region" of σ fit in the
ball of radius |σ|; 1–5 are the standard compactness argument by ultraproducts (Łoś for closed conditions; Banach-space
ultraproducts, Heinrich 1980; metric structures, Ben Yaacov–Berenstein–Henson–Usvyatsov). The duality move — Φ for X
and Ψ for X^∨ pinned against each other through w, then the lower bound applied to the *dual* — is the framework's own.

## 3. Near-orthogonality `matrixLeMul_5` (ours `matrixLeMul_6_of`, `matrixLeMul_5_of`)

**`matrixLeMul_6`.** Φ ε-dominating, u GL-fixed ⇒ ⟨Φ.b′, u⟩ ≤ ε|u|.
1. [`lamEqFinrankIdentity`, from the complement datum] In a rank-preserving image φ, u = −n for an opposite pair
   (n, n′) splitting all images, |n| = |u|.
2. Domination at (n, n′) gives ⟨H₀, u⟩ ≤ ε|u| + Σ_s ⟨F(pt s), u⟩ ≤ ε|u|, since line and hyperplane filtrations pair
   ≤ 0 with fixed vectors [`matrixNonpos_7`].
3. H(e_n) = g_n·H₀ pairs with u as H₀ does; the half-space {x : ⟨x,u⟩ ≤ ε|u|} is closed and convex (⟨·,u⟩ is
   subadditive on ⊞ [`matrixBound_140`, again from the complement datum]), so it contains the box limit b
   [`cMembership_2`].
4. ⟨b′, u⟩ ≤ ⟨b, u⟩ + ((p+1)/2)⟨h₀, u⟩ ≤ ε|u|.

**`matrixLeMul_5`.** With w = Ψ.b′ (fixed) and u = box limit of the orbit (0 n)·w (fixed, `filterUpwardsGt`):
⟨Φ.b′, (0 1)·w⟩ ≤ ⟨Φ.b′, u⟩ [`matrixBound_99`: for fixed z the pairings with the orbit are constant from n = 1 on and
the box limit dominates eventual pairings] ≤ ε|u| ≤ ε|w| (a box limit is no longer than its first term).
Classical in kind (barycentres of isometric orbits in a CAT(0) cone; a fixed vector is a "direction at infinity" split
by its opposite). With release leaves: 987; outside the core 30; the leaves overlap entirely (no leaf owns > 43).

## 4. The ultrapower `existsDiagAct` (ours `diagLim_of`, `diagOne_of`, `existsDiagAct_of`)

1. [`existsSubGtCls`] The ultraproduct Ω = ∏_𝒰 M of mass-1 systems: subspaces are classes of sequences, rank is the
   ultralimit of ranks, ultralimits `lim` of tight sequences of filtrations.
2. [`LieFinrankCondition.subEqApp`] GL acts on Ω coordinatewise.
3. [`toRingHomEqAlgebraMap`] The diagonal M → Ω is rank-preserving and equivariant; [`eNNRealLeMetric`] mass 1.
4. [`limIdentity_11`] The map d: src → tgt passes to the ultraproducts, compatibly with ultralimits.
5. [`diagLim_of`] The diagonal image of x is the ultralimit of the constant sequence (steps agree; `filt_ext` is our
   own extensionality).
Classical: the ultrapower with its diagonal embedding (Łoś). With release leaves 536; outside the core 238, of which
the ultraproduct existence `existsSubGtCls` owns 147–198. Bookkeeping above it.

## 5. Ultralimits of signatures `existsLimSig` (ours: eight theorems)

1. **Tightness** [`tightH_of`, private `valuationPrimesGt`]: the tail of H_n(j) is that of H_n(e₀) (same rank measure,
   `rankH_of`: GL is transitive on nonzero vectors), which is ≤ tail(star) + ε_n; so the sequences are uniformly tight
   (`valuationPrimes`, uniform smallness of tails: the analogue of uniform integrability, needed so that no mass escapes).
2. **The limit signature** [`limSig_of`, private `limIdentity_14`]: Φ′.H j = ultralimit of Φ_n.H j. Equivariance:
   the action commutes with ultralimits. Tail, radius, first moment, balances, ⟨H₀, f₀+f₁⟩: truncation, distance,
   radius, moment and pairings pass to ultralimits of tight sequences (`LieFinrankCondition.tendstoGt*`, `limIdentity_7`).
   **Extremality: the Frobenius-limit star commutes with ultralimits** [`tendstoGtMatrix_25` ← `ultraUltrafilterGt`:
   uniform approximation by a fixed Frobenius level plus the Lipschitz bound of the Frobenius limit]. This is the only
   place the Frobenius-limit core enters; of its 1,338 only 148 lie outside the core.
3. b′ and sig [`existsLimSig_of`]: box limits of isometric orbits commute with ultralimits [`valuationPrimesEqLim`: the
   Cesàro means converge uniformly at rate √(B/(n+1)), a quantitative Banach–Saks], so Φ′.b = lim Φ_n.b; box sums with
   constants commute.
4. Balance against any G, the `ElimInrCondition_2` and `elimInr` bounds pass by continuity of pairings and radii.
Classical (Łoś for closed conditions; tightness as in Prokhorov). With release leaves 1,624; outside the core 225.

## 6. The lower bound `powBoundInProof_176` (ours `lowExtremal_of`, `lowGram_of`, `powBoundInProof_176_of`)

**Statement.** Every exact signature has S²/2 ≤ |b′|².
1. [`existsZModFix`] The fixed vector b acquires a fixed opposite b̄ after an extension c (c(b) ⊞ b̄ = 0, b̄ GL-fixed,
   splitting every image).
2. The **shifted values** Q_v = c(H_v) ⊞ b̄ ("H_v minus b") [`valuationSubringInProof`]: |Q_v|² = |H₀|² − |b|²
   [`valuationSubringEqPow_2`]; GL-equivariant; on the p+1 points of P¹(F_p) all pairwise pairings equal
   t = ⟨Q_{e₀}, Q_{e₁}⟩ (2-transitivity, `matrixIdentity_274`), and t ≤ 0 [`matrixNonpos_4`: the orbit of Q_{e₀} has
   box limit 0 after removing b].
3. [`lowExtremal_of`] Extremality of the exact signature plus "removing b from the star costs (p+1)²|c(b) ⊞ τ c(h₀)|²"
   [`matrixBound_34`] gives (p²+1)|Q₀|² + p(S² − 2|b′|²) ≤ |star Q|².
4. [`lowGram_of`] **Gram bound for the star** [`matrixLePow_8` = `powBoundInProof_325`]: p+1 filtrations with equal
   radii² m and common pairwise pairing t have |star|² ≤ (p²+1)m + 2pt. (Proof: split one of them, z_a, by an opposite
   [`existsExistsSubTriv`]; erasing z_a shifts the others by z_a/p [`eraseBound_2`]; then the triangle inequality for the
   Frobenius limit, |ξ(u)| ≤ Σ|u_v| [`sumBound_5`], with each |z_v ⊞ z_a/p|² = m + m/p² + 2t/p.)
5. So p(S² − 2|b′|²) ≤ 2pt ≤ 0.
The equality case (t = 0, |b′|² = S²/2) is what `appBound` (P5 of §7) turns into the partner.
Weight: outside the core 595, and with `existsSub` added to the core only 95: the weight is the opposite construction.

## 7. Partner existence `algebraMapEqIsUnit` (ours `algebraMapEqIsUnit_of`)

P1 [`logBound_8`] an extension with the shift structure σ (the shifted model is equivalent to the restricted one);
P2 [`existsNullCondition_5`] normalize the family and obtain a complement datum; P3 the tail signature (§2);
P4 [`existsZModFix`] b acquires a fixed opposite; P5 [`appBound`] the shifted family Q is a "flag" with
(p²+1)|Q₀|² ≤ |star Q|² and dist(Q₀, ((p+1)/2) c(f₁))² = S²/2, compatible with the family;
P6 [`SubDegLowFlagData.existsNullCondition_3`] Q extends to a point–hyperplane model P; P7 [`leAntisymmSqLeSq`]
the partner criterion `ExpSymCondition` from the star bound and the distance identity (star monotone under lax maps,
`matrixBound_16`; lax maps 1-Lipschitz).
Leaves (own outside the other leaves): `powBoundInProof_565` 1,202, `existsNullCondition_5` 110,
`existsNullCondition_3` 80, `leAntisymmSqLeSq` 44, `appBound` 19, `logBound_8` 7. Outside the core: `existsNullCondition_5`
680, `appBound` 646, `existsNullCondition_3` 623, `logBound_8` 255 (overlapping); 580 for the whole with `existsSub`
and `existsSubGtCls` added to the core.

## 8. Corrections to round 4

1. The other half of `powBoundInProof_565` is four pieces; the fourth, `powBoundInProof_176`, was not named.
2. It is not three independent blocks: near-orthogonality (30 outside the core) and the ultra-machinery are light.
   The real weight outside the core is the **opposite construction** `existsSub` (~500) and the ultraproduct (~200).
3. The Frobenius-limit core enters the ultralimit step only through `tendstoGtMatrix_25` (148 outside the core).

## 9. Ranked residue (smallest sub-lemmas; why)

1. **The opposite construction** `FiniteMassSubmoduleSystem.existsSub` ← `ultrafilterLeAtTop_2` (1,136, all own; ~500
   outside the core). Shared by the lower bound, the Gram bound and P4. Classical in kind: every point of a Euclidean
   building lies in an apartment with an opposite (for ℝ-filtrations: discretize, take the associated graded with its
   complement, pass to an ultralimit). Next: read `ultrafilterLeAtTop_2` and write `existsSub_of`.
2. **Partner-side constructions** (outside the core, overlapping): `existsNullCondition_5` (680), `appBound` (646),
   `existsNullCondition_3` (623), `logBound_8` (255). Not read this round.
3. Ultraproduct existence `existsSubGtCls` (~200 outside the core): classical (ultraproduct of rank lattices).
4. Gram bound's own part `eraseBound_2` (170 own; 6 outside the core): erasing a split point of a Frobenius limit.
5. Small: `rangeEqEq` (43 own), `valuationPrimesEqLim` (57 own), `matrixNonpos_7`.

No piece of the other half needs a new source: everything above the core is the ultraproduct method, a CAT(0)
two-vector inequality, the opposite construction, and a Gram bound for the Frobenius-limit star.
