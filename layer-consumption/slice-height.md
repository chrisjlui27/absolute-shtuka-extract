# Slice "height": part D of Witt vanishing + step 6 (Sernau @6b1a33c). Read only, nothing built.

## Verdict
No Leibniz-type consumption in this slice. The layer is consumed in three shapes:
 (S)  real-number equalities/inequalities (norms, distances, a probability, heights);
 (S=) *exact* norm equalities used as the equality case of Cauchy–Schwarz in a CAT(0) cone, to
      turn a scalar count into an IDENTITY OF POINTS (red ζ = red 𝓘(E); HN fibre = u ∔ m•ζ_s;
      ζ = 𝓘(E)). This is rigidity, not a product rule.
 (A)  absorption identities ζ_a(V+V') ∔ ϱ𝓘(Z) = ζ_a(V) ∔ ϱ𝓘(Z): translation by a known variable is
      invisible beside its information point. An identity in the cone, derived via (S=); it is the
      non-cancellation of ∔, not a cocycle with a carry term.
All outputs leaving the slice are real inequalities (heights ≤ …; s·(relVal T K − relVal T Y) ≤ …).
Derivatives in FractionHeight are ordinary Taylor matrices acting on integer tuples BEFORE the
layer map (digitPoint) is applied.

## Citations (every hit in slice)
Layer field → first descendants:
- New/Model/Adelic/Reduction.lean:72-74 `AdelicModel.fibre`: `filtration_ofCoeffs_add` of the special
  fibre from `A.lattice_step_mem_uIcc` (ONLY use of that field; via
  `RealFiltration.eq_coneAdd_of_step_mem_uIcc`), `norm_sq_eq := by rw [RealFiltration.norm_map,
  A.norm_sq_eq]`. Transport: fibre mod 𝔭 is again a GaussianModel. Structural (additivity F(ξ+η)=F(ξ)∔F(η)), not Leibniz.
- New/Lift/FiltrationCone/CenteredPoints.lean:117 `instance : EntropyCone G`, `(bit := by rw
  [const.norm_map, G.norm_sq_eq])`. Feeds norm_info_sq (norm² = entropy). (S=)
- New/Model/Adelic/Main.lean:101,103: construction side (existence), not consumption.
- New/Model/Adelic/LocalPairing.lean:65 `norm_sq_eq_sum` is a different lemma (sum formula for a filtration with integer jumps), not the field.
Thin tails:
- DigitHeight/ProjectionsAndTails.lean:119-130 `dist_info_truncate_le (hZ : Uniform Z) r : dist (info A Z)
  ((info A Z).truncate r) ≤ exp((2^17·log|α| + 5 − r)/2)`; cites `A.dist_truncate_sq_le` (l.129) and
  `hZ.norm_info_sq` (l.127). (S)
- ib. 140-170 `HasFullNorm.dist_truncate_le`: dist(ζ a V, truncate R) ≤ 2ϱ e^{−t}. Proof: add
  independent uniform E, condProj V (u ∔ ϱ𝓘(E)) = ζ a V (absorption), projection contracts. (S) output.
  Consumers: DigitUniformTuple.lean:247 `dist_point_truncate_le` (→ FarPencilLaw.lean:203, pencil law needs
  bounded jumps; scalar distance error Λ·D); FiltrationLiouville/OneDigit.lean:81 `dist_truncate_lt`
  → `eventually_hasStandardDigit` (ℙ(w < −2⁻²⁷) ≥ 2⁻⁴⁶, Paley–Zygmund; a dimension bound handed to
  JetDuality.Cell). (S)
Full norm (descendant of norm_info_sq):
- Lift/DigitPoint/DigitFiltration.lean:328 `structure HasFullNorm (ε := 0)`: `le_norm_sq_add :
  profileInner a a ≤ ‖limitDigitFiltration a V‖² + ε²`. An INEQUALITY with slack ε; the reverse
  bound is automatic (`norm_digitPoint_le`).
- Lift/Residue/OneDigit.lean:60-65 `norm_info_sq_eq_profileInner` (uses `uniform.norm_info_sq`); :78, :260, :509. (S=)
- Lift/FullNorm/Criterion.lean:60-93 `red_digitPoint_pi`: 𝔭.red(ζ a V) = 𝔭.red(𝓘(residues)); proof
  ends `eq_of_norm_le_of_sq_le_inner short … all` with `norm_z : ‖z‖² = profileInner a a` (l.90). (S=)
- Lift/FullNorm/Rules.lean:71-81 `inner_digitPoint_of_le`, `norm_sq_eq`, `norm_eq`; :95-103
  `digitPoint_eq_info_of_isPeriodSum` (ζ a V = 𝓘(E) by `eq_of_norm_sq_add_norm_sq_le_two_mul_inner`);
  :110-131 absorption (A); :202-214 `digitPoint_add` (b ↦ ζ b V additive & isometric); :252
  `inner_digitPoint_nonneg`; :288 `digitPoint_add_coneAdd_coneAdd_info` ("needs an argument, as ∔ is not associative"). 
- Lift/FullNorm/Interpolation.lean:116-151 `fibre_hnFiltration_eq_coneAdd`: HN fibre at s = u ∔ m•ζ s;
  l.147 `grw [le, (full s).norm_sq_eq]`, concluded by `eq_coneAdd_smul_of_dist_le near gain`. (S=)
- DigitHeight/DigitUniformTuple.lean:158-179 `hasFullNorm_weight`, `point_add`, `inner_point`,
  `norm_point_sq`; :230,:237 norm bounds (S).
- DigitHeight/OneMoreDigit.lean:165 (below). FractionHeight/OneStep.lean:239 (`norm_point_sq` inside
  `sum_pair_add_defect_le`, a law-of-cosines cancellation of real numbers) (S); FractionHeight/Jets.lean:351-354
  (`full` for charts from `norm_point_sq`, then `farFibre_eq_coneAdd`) (S=).
- DigitHeight/SmallIntegers.lean:53-148; FractionHeight/Main.lean:298: pass HasFullNorm hypotheses. (S)

## 1. OneMoreDigit
`exists_ht_taylorCoordsAt_le` (l.127-180). Two real inequalities are added by `linarith`:
 `cheap : 2·(κ·ht x) ≤ ρ² − ‖y s‖² + (κΛ)²` (l.163-166: `rw [profileNorm_sq, ← (full s).norm_sq_eq];
 exact two_mul_lipschitzHeight_le (full s).reduce_digitPoint`) and
 `long : 0 ≤ ‖y s‖² − ρ² + 2·(3·(κh + U^60/U^189))` (from `scales.exists_dist_sq_le`, the count over ℙ¹(𝔽₃)).
Exact equality or inequality? In THIS theorem the layer enters as ρ² = ‖x‖² (one direction used:
‖x‖² ≤ ρ² would not do, need ‖x‖² ≥ ρ² − loss; the other direction is free). `HasScales … 0 κ` has a
slot "loss of norm" set to 0 and HasFullNorm has an ε-slack, so the machinery tolerates an additive
loss. The step that needs exactness is upstream: `records` (l.141-143, `IsPeriodSum.red_digitPoint_eq_red_info`)
and header step 4 "As ‖𝓘(Z)‖ = ρ and ‖w‖ ≤ ‖ζ‖" — ⟪w,𝓘(Z)⟫ ≥ ρ² − 3κh with ‖𝓘(Z)‖² = ρ² exactly; a
constant c≠1 in ‖𝓘‖² = c·H would rescale ρ² on both sides (homogeneous), a non-proportional error would not cancel.
So: exact proportionality norm² = c·entropy is used; "none is lost" (header step 3) is a COMMENT; the
Lean form is `profileMass_le_inner_fibre` (Lift/Residue/OneDigit), a real inequality. Class (S)/(S=).
Induction `ht_digitPoint_window_le_pow`: h ↦ 3h + J/U³², j times: ≤ 4^j J/U³². Pure reals.
Shear present: `taylorCoordsAt s ∘ concat X Y` = (X + sY, Y) (l.196-198 `split`), and `removed`
(l.212) drops independent summands by `lipschitzHeight_le_of_independent`.

## 2. FractionHeight
TaylorCoefficients header: "The Taylor coefficients of a + ∑ G β Ψ β at a centre g/q are linear in
(a, G) (`jets`; these are ordinary jets, not Witt jets)". Lemmas are matrix identities over R:
`chart_taylorMatrix_mulVec` (l.98, Taylor shift = chart), `det_jets_ne_zero` (l.241),
`mul_jets_inr_of_interpolates` (l.218). No layer object in the file.
The layer meets them only through covariance of the digit point under invertible integer maps
(`DigitUniformTuple.point_map`/`digitPoint_linearMap`, DependsOnHeavier) and through
`fibre_hnFiltration_eq_coneAdd` (digit points at centres t are fibres of one HN filtration on ℙ¹).
Then scalar laws: pencil law, `htSubExcess_add_defect_le`, `sum_pair_add_defect_le` (OneStep:227),
main `SmallInterpolants.ht_sub_pair_le : ht ξ − b_{t₀}(ξ,η) ≤ (1 + 8n#γ)J`. No product rule is
applied to filtrations. Class (S) with (S=) at the fibre identification.

## 3. FiltrationLiouville
`liouville_inequality_filtration` (Main.lean:212-221): hypotheses are ORDER relations in the lattice of
cone points (T ≤ ζ.shift l, (T ⊔ Y) ⊓ ζ.shift(l−γ') ≤ Y, Y ⊓ ξ.shift(a+g) ≤ K, …) and real bounds;
conclusion `s * (relVal T K − relVal T Y) ≤ 3 * (γ' * (r * ν t₀)) * relVal T Y + 15 * ε`. Proof = two
uses of `residualHeight_inf_add_le` (submodularity = product formula) + `mul_relVal_le_submodularGap`.
`NearlyContains.liouville` / `.cut` (ModPrimes.lean:724, :760): `X.NearlyContains o I (j+4) (U ⊓ Z γ ⊔ U ⊓ O)`,
i.e. D·relVal(T, ·) ≤ ε(j) at almost all stages + small height. Output purely real inequalities attached
to filtrations. "Order at 0", "weight" are named shifts ξ.shift, ζ.shift supplied by jet duality (other slice). (S)

## 4. The norm
Lib/CatZero/Basic.lean:102 `toNorm : Norm X := ⟨fun x => dist x 0⟩`; inner product by law of cosines
(`inner_eq`, l.83); axioms `inner_add_inner_le : ⟪z,x⟫+⟪z,y⟫ ≤ ⟪z, x ∔ y⟫` (superadditive only) and
`inner_coneAdd_self_le`. For filtrations (Lib/ValuedLattice/RealFiltration/Metric.lean head): d(x,y)² =
2∬ relVal over level pairs; for two flags with jumps aᵢ,bᵢ in a common adapted basis = ∑(aᵢ−bᵢ)²; "Three
flags need not have one." Header of Basic: "no subtraction, the sum is not associative and the pairing
is only superadditive"; tripod example. So ‖F(bit)‖² = log 2 is a squared distance to the apex of a
CAT(0) cone (Cornut 1703.08047), Hilbert on any TWO points, not on three. No conflict with "Hilbert
layers die at level ≥ 3". NOTE: `coneAdd_comm` holds (Basic.lean:252): ∔ IS commutative; what fails is
associativity and cancellation.

## 5. Carries in this slice
- Lift/FullNorm/Rules.lean:33-56 `DependsOnFinite.exists_sqrt_entropy_add_sub_le`: "let S be the
  remainder of D + V modulo q. They differ by a rare carry"; conclusion √entropy(D+V−S) ≤ δ. Used at
  :264-268 in `inner_digitPoint_nonneg`: `dist (ζ a (D+V)) (ζ a S) ≤ 2ϱδ` via `dist_digitPoint_le_mul_sqrt_entropy`.
- Lift/Residue/OneDigit.lean:175 field "Carries out of the boxes are rare"; :274.
- DigitUniformTuple imports Lib/Probability/SmallCarry: "Taking least residues … is additive up to a carry;
  … the carry has small Shannon entropy … so such a carry moves filtrations little."
In all three the carry is a NOISE TERM made small by large boxes and bounded by √entropy through the
layer's norm; the layer does not measure the carry as a cocycle here, it is used to make the carry
invisible. The non-split digit extension appears as `IsOneDigitExtension 3 j l (ϑ(j+1)) (ϑ j)` and
Z = (X mod 3^{j+1}, Y mod 3^j) in OneMoreDigit, handled by the ℙ¹(𝔽₃) count, again as a real inequality.
