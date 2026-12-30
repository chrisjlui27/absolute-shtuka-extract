import Step6Map.SchmidtLaw

/-!
# The two image-defect rules, from the geometry's axioms (ours)

Release (`P/Framework/ArakelovDegreeBounds/MapDegreeDefects/RedBound.lean`, `LogSum.lean`):
* **E1** `globalImageDefect_eq_zero_of_leftInverse` : a left-invertible integer matrix has image defect `0`;
* **E2** `globalImageDefect_comp_add_restrictedKernel` : the composition rule for image defects.

Both rest, at every prime `ℓ`, on one fact about the local lattice system: *the zero subspace realizes to
zero*, `realize ℓ ⊥ = ⊥` (release `subEqBot`, via `xEqY_6` and the whole closed-system calculus). Here everything
is re-derived from the **axioms** (structure fields) of `ClosedSubmoduleSystem`, `MeasuredSubmoduleSystem` and
`ArithmeticGaussianGeometry`, with Mathlib only.

The mathematics.
* `pure_rank_zero` : a pure local subspace `Y` (in `C`, inside `o^ι`, and `Y ∩ π^t o^ι = π^t Y`) of local rank `0`
  is `0`. Rank `0` means `rel(Y, π o^ι) = 0` (it is finite, being at most `rel(o^ι, π o^ι) = |ι|`), so
  `Y ≤ π o^ι` by strictness; purity then gives `Y = π Y`, and by induction `Y ≤ π^n o^ι` for every `n`; the field
  `rel_eq_iSup_rel_sup_scale` turns this into `rel(Y, 0) = 0`, so `Y = 0`. The tools: `π` is monotone on `C`
  (it is a shift, an order isomorphism, after adding a small ball) and `π^a π^b o^ι = π^{a+b} o^ι`.
* `realize_bot` : the field `isPure_and_localRank_eq_rank` says `realize ℓ ⊥` is pure of rank `rank ⊥ = 0`.
* **E1 local** `realize_map_of_leftInverse` : if `s t = 1` then `realize ℓ (t S) = t (realize ℓ S)`. Over `ℚ`,
  `t S ⊆ s⁻¹S ∩ ker(1 − t s)`; realize it with the field `realize_inf_comap` and `realize ℓ ⊥ = ⊥`; over `ℤ_ℓ`,
  `x` with `s x ∈ realize S` and `x = t s x` lies in `t (realize S)`. The other inclusion is the field
  `map_realize_le`.
* **E2 local** `localDefect_mul_le` : `Δ_ℓ(s t, S) ≤ Δ_ℓ(s, t S) + Δ_ℓ(t, S)`, by the triangle inequality for `rel`
  and `rel(sX, sY) ≤ rel(X, Y)`, both from the fields `rel_inf`, `rel_add`, `rel_map`.
* Global forms by summing over primes (`d.summable` keeps the sums finite).

E2 is proved here in the **subadditive** form. The release's E2 is the exact identity
`Δ(st,S) + Δ(t, S ∩ ker st) = Δ(s, tS) + Δ(t, S)`; step 6's Schmidt law uses it only with `t` left-invertible,
where both sides reduce to `Δ(st, S) = Δ(s, tS)`, and the subadditive form plus E1 gives exactly that. The exact
identity (its kernel term needs `rel` of a map against kernels, release `relIdentity_8`) is not redone here.
-/

noncomputable section

namespace Step6Map.Own

open ArithmeticProofFramework ArithmeticGaussianGeometry SubmoduleSystem
open scoped ENNReal

universe u

/-! ## Matrix action (Mathlib only) -/

section Action
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] {_ : Module R W} {ι κ μ : Type} [Fintype ι] [Fintype κ]
set_option linter.unusedSectionVars false

theorem aa_apply (t : Matrix κ ι R) (x : ι → W) (k : κ) : arithmeticAction W t x k = ∑ i, t k i • x i := rfl

theorem aa_one [DecidableEq ι] (x : ι → W) : arithmeticAction W (1 : Matrix ι ι R) x = x := by
  funext k
  rw [aa_apply]
  simp [Matrix.one_apply]

theorem aa_mul (a : Matrix μ κ R) (b : Matrix κ ι R) (x : ι → W) :
    arithmeticAction W (a * b) x = arithmeticAction W a (arithmeticAction W b x) := by
  funext m
  simp only [aa_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem aa_sub (a b : Matrix κ ι R) (x : ι → W) :
    arithmeticAction W (a - b) x = arithmeticAction W a x - arithmeticAction W b x := by
  funext k
  simp only [aa_apply, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.sub_apply]

theorem aa_one_eq [DecidableEq ι] : arithmeticAction W (1 : Matrix ι ι R) = LinearMap.id :=
  LinearMap.ext aa_one

theorem aa_mul_eq (a : Matrix μ κ R) (b : Matrix κ ι R) :
    arithmeticAction W (a * b) = (arithmeticAction W a).comp (arithmeticAction W b) :=
  LinearMap.ext (aa_mul a b)

end Action

theorem castMul {ι κ μ : Type} [Fintype κ] (a : Matrix μ κ ℤ) (b : Matrix κ ι ℤ) :
    intMatrixCast ℚ (a * b) = intMatrixCast ℚ a * intMatrixCast ℚ b :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

theorem castOne {ι : Type} [DecidableEq ι] : intMatrixCast ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem castSub {ι κ : Type} (a b : Matrix κ ι ℤ) : intMatrixCast ℚ (a - b) = intMatrixCast ℚ a - intMatrixCast ℚ b :=
  Matrix.map_sub _ Int.cast_sub _ _

/-! ## Subspaces of a submodule system (Mathlib only) -/

section Sub
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem map_one [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A :=
  Subtype.ext (show A.1.map (arithmeticAction M.W 1) = A.1 by rw [aa_one_eq, Submodule.map_id])

theorem comap_one [DecidableEq ι] (A : M.Sub ι) : A.comap (1 : Matrix ι ι R) = A :=
  Subtype.ext (show A.1.comap (arithmeticAction M.W 1) = A.1 by rw [aa_one_eq, Submodule.comap_id])

theorem map_mul (a : Matrix μ κ R) (b : Matrix κ ι R) (A : M.Sub ι) : A.map (a * b) = (A.map b).map a :=
  Subtype.ext (show A.1.map (arithmeticAction M.W (a * b)) = (A.1.map (arithmeticAction M.W b)).map
    (arithmeticAction M.W a) by rw [aa_mul_eq, Submodule.map_comp])

theorem le_comap_map (s : Matrix κ ι R) (B : M.Sub ι) : B ≤ (B.map s).comap s :=
  fun _ hx => Submodule.mem_comap.2 (Submodule.mem_map_of_mem hx)

end Sub

/-! ## Measured systems: the calculus of `rel` from its four axioms -/

section Rel
variable {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_sup_right (A B : M.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  have h := M.rel_map 1 A B
  rwa [map_one, comap_one] at h

theorem rel_anti {A B B' : M.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  rw [← M.rel_inf A B, ← M.rel_inf A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem rel_mono {A A' : M.Sub ι} (h : A ≤ A') (B : M.Sub ι) : M.rel A B ≤ M.rel A' B := by
  have e₁ : M.rel A B = M.rel A (A' ⊓ B) := by
    rw [← M.rel_inf A B, ← M.rel_inf A (A' ⊓ B), ← inf_assoc, inf_eq_left.2 h]
  calc M.rel A B = M.rel A (A' ⊓ B) := e₁
    _ = M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := (rel_sup_right M _ _).symm
    _ ≤ M.rel A' (A ⊔ A' ⊓ B) + M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := le_add_self
    _ = M.rel A' (A' ⊓ B) := (M.rel_add le_sup_right (sup_le h inf_le_left)).symm
    _ = M.rel A' B := M.rel_inf _ _

theorem rel_triangle (A B C : M.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C :=
  calc M.rel A C ≤ M.rel A (A ⊓ B ⊓ C) := rel_anti M inf_le_right
    _ = M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ B ⊓ C) := M.rel_add inf_le_left inf_le_left
    _ = M.rel A B + M.rel (A ⊓ B) C := by rw [M.rel_inf, M.rel_inf]
    _ ≤ M.rel A B + M.rel B C := add_le_add le_rfl (rel_mono M inf_le_right C)

theorem rel_map_le (t : Matrix κ ι R) (A B : M.Sub ι) : M.rel (A.map t) (B.map t) ≤ M.rel A B := by
  calc M.rel (A.map t) (B.map t) = M.rel (A.map t ⊔ B.map t) (B.map t) := (rel_sup_right M _ _).symm
    _ = M.rel A ((B.map t).comap t) := M.rel_map t A _
    _ ≤ M.rel A B := rel_anti M (le_comap_map t B)

end Rel

/-! ## Closed systems: a pure subspace of rank zero is zero -/

section Closed
variable (T : ClosedSubmoduleSystem) {ι : Type} [Fintype ι]

theorem shift_zero (A : T.L ι) : T.shift 0 ι A = A :=
  (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])

theorem scale_scale_pow (a b : ℝ) :
    T.scale a (T.scale b (T.o.pow ι)) = T.scale (a + b) (T.o.pow ι) := by
  rw [T.scale_eq_shift_neg b ⟨_, T.pow_mem ι⟩, T.scale_eq_shift_neg a, T.scale_eq_shift_neg (a + b) ⟨_, T.pow_mem ι⟩,
    ← T.shift_add, neg_add]

theorem rel_pow_scale {φ : ℝ} (h : 0 ≤ φ) :
    T.rel (T.o.pow ι) (T.scale φ (T.o.pow ι)) = ENNReal.ofReal (φ * Fintype.card ι) := by
  have e := T.rel_shift_shift φ ι ⟨_, T.pow_mem ι⟩ (T.shift (-φ) ι ⟨_, T.pow_mem ι⟩)
  rw [← T.shift_add, add_neg_cancel, shift_zero, (T.pow_le_shift_and_rel_eq φ ι h).2] at e
  rw [T.scale_eq_shift_neg φ ⟨_, T.pow_mem ι⟩]
  exact e.symm

variable {T}

/-- `X ≤ Y` as soon as `X ≤ Y + π^n o^ι` for every `n` (strictness + the field `rel_eq_iSup_rel_sup_scale`). -/
theorem le_of_le_sup_scale {X Y : T.toSubmoduleSystem.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ n : ℕ, X ≤ Y ⊔ T.scale n (T.o.pow ι)) : X ≤ Y := by
  refine T.strict ?_
  rw [T.rel_eq_iSup_rel_sup_scale X hX Y hY]
  exact le_zero_iff.1 (iSup_le fun n =>
    (T.rel_eq_zero_of_le (sup_le (sup_le (h n) le_sup_left) le_sup_right)).le)

/-- `π^θ` is monotone on `C`: after adding a ball it is a shift, an order isomorphism. -/
theorem scale_mono (θ : ℝ) {X Y : T.toSubmoduleSystem.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) (h : X ≤ Y) :
    T.scale θ X ≤ T.scale θ Y := by
  refine le_of_le_sup_scale (T.scale_mem_C θ X hX) (T.scale_mem_C θ Y hY) fun n => ?_
  refine (le_sup_left : T.scale θ X ≤ T.scale θ X ⊔ T.scale n (T.o.pow ι)).trans ?_
  rw [T.scale_sup_scale θ n X hX, T.scale_sup_scale θ n Y hY,
    T.scale_eq_shift_neg θ ⟨_, T.sup_scale_mem_L (n - θ) X hX⟩, T.scale_eq_shift_neg θ ⟨_, T.sup_scale_mem_L (n - θ) Y hY⟩]
  exact (T.shift (-θ) ι).monotone (show (⟨_, T.sup_scale_mem_L (n - θ) X hX⟩ : T.L ι) ≤ ⟨_, T.sup_scale_mem_L (n - θ) Y hY⟩
    from sup_le_sup_right h _)

theorem pow_mem_C : T.o.pow ι ∈ T.C ι := T.L_le_C ι (T.pow_mem ι)

/-- **A pure local subspace of local rank `0` is `0`.** -/
theorem pure_rank_zero {Y : T.toSubmoduleSystem.Sub ι} (hY : T.IsPure Y) (h0 : T.localRank Y = 0) : Y = ⊥ := by
  obtain ⟨hC, hle, hpure⟩ := hY
  have h0' : (T.rel Y (T.scale 1 (T.o.pow ι))).toReal = 0 := h0
  have hfin : T.rel Y (T.scale 1 (T.o.pow ι)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((rel_mono _ hle _).trans (rel_pow_scale T zero_le_one).le)
  have hz : T.rel Y (T.scale 1 (T.o.pow ι)) = 0 := by
    rcases ENNReal.toReal_eq_zero_iff _ |>.1 h0' with h | h
    · exact h
    · exact absurd h hfin
  have h1 : Y ≤ T.scale 1 (T.o.pow ι) := T.strict hz
  have hY1 : T.scale 1 Y = Y := by rw [← hpure 1 zero_le_one, inf_eq_left.2 h1]
  have hs0 : T.scale 0 (T.o.pow ι) ∈ T.C ι := T.scale_mem_C 0 _ pow_mem_C
  have hall : ∀ n : ℕ, Y ≤ T.scale n (T.o.pow ι) := by
    intro n
    induction n with
    | zero =>
      have e : T.scale 1 (T.scale 0 (T.o.pow ι)) = T.scale 1 (T.o.pow ι) := by
        rw [scale_scale_pow, add_zero]
      have := T.scale_le 1 zero_le_one _ hs0
      rw [e] at this
      simpa using h1.trans this
    | succ n ih =>
      have := scale_mono 1 hC (T.scale_mem_C n _ pow_mem_C) ih
      rw [hY1, scale_scale_pow] at this
      simpa [add_comm] using this
  exact le_bot_iff.1 (le_of_le_sup_scale hC (T.bot_mem' ι) fun n => by rw [bot_sup_eq]; exact hall n)

end Closed

/-! ## The geometry: E1 and E2 -/

section Geometry
variable {A : ArithmeticGaussianGeometry} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (ℓ : Nat.Primes)

/-- **The zero subspace realizes to zero** (release `subEqBot`). -/
theorem realize_bot : A.realize ℓ (⊥ : A.M.Sub ι) = ⊥ := by
  refine pure_rank_zero (A.isPure_and_localRank_eq_rank ℓ ⊥).1 ?_
  rw [(A.isPure_and_localRank_eq_rank ℓ ⊥).2]
  show (A.M.rel ⊥ ⊥).toReal = 0
  rw [A.M.rel_eq_zero_of_le le_rfl, ENNReal.toReal_zero]

/-- **E1, local**: realization commutes with a left-invertible integer matrix. -/
theorem realize_map_of_leftInverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1)
    (S : A.M.Sub ι) : A.realize ℓ (S.map (intMatrixCast ℚ t)) = (A.realize ℓ S).map t := by
  classical
  refine le_antisymm ?_ (A.map_realize_le ℓ t S)
  -- over ℚ: t S ⊆ s⁻¹ S ∩ ker (1 − t s)
  have hQ : S.map (intMatrixCast ℚ t) ≤
      ((⊤ : A.M.Sub κ) ⊓ S.comap (intMatrixCast ℚ s)) ⊓ (⊥ : A.M.Sub κ).comap (intMatrixCast ℚ (1 - t * s)) := by
    rintro y ⟨x, hx, rfl⟩
    have hst : arithmeticAction A.M.W (intMatrixCast ℚ s) (arithmeticAction A.M.W (intMatrixCast ℚ t) x) = x := by
      rw [← aa_mul, ← castMul, h, castOne, aa_one]
    refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨trivial, ?_⟩, ?_⟩
    · exact Submodule.mem_comap.2 (by rw [hst]; exact hx)
    · refine Submodule.mem_comap.2 ((Submodule.mem_bot ℚ).2 ?_)
      rw [castSub, castOne, castMul, aa_sub, aa_one, aa_mul, hst, sub_self]
  have hR := (A.realize ℓ).monotone hQ
  rw [A.realize_inf_comap ℓ (1 - t * s), A.realize_inf_comap ℓ s, realize_bot] at hR
  refine hR.trans ?_
  -- over ℤ_ℓ: s x ∈ realize S and x = t s x put x in t (realize S)
  rintro x hx
  have hx₂' : @arithmeticAction ℤ _ (A.pl ℓ).T.W _ (A.pl ℓ).T.mod _ _ _ (1 - t * s) x = 0 := hx.2
  rw [aa_sub, aa_one, aa_mul, sub_eq_zero] at hx₂'
  exact ⟨_, hx.1.2, hx₂'.symm⟩

/-- E1, local defect form. -/
theorem localDefect_eq_zero_of_leftInverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1)
    (S : A.M.Sub ι) : A.localImageDefectENNReal ℓ t S = 0 := by
  show (A.pl ℓ).T.rel _ _ = 0
  rw [realize_map_of_leftInverse ℓ h S]
  exact (A.pl ℓ).T.rel_eq_zero_of_le le_rfl

/-- **E1** (release `globalImageDefect_eq_zero_of_leftInverse`). -/
theorem globalDefect_eq_zero_of_leftInverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1)
    (S : A.M.Sub ι) : A.globalImageDefect t S = 0 := by
  show ∑' ℓ : Nat.Primes, Real.log ℓ * ((A.pl ℓ).T.rel _ _).toReal = 0
  refine (tsum_congr fun ℓ => ?_).trans tsum_zero
  rw [realize_map_of_leftInverse ℓ h S, (A.pl ℓ).T.rel_eq_zero_of_le le_rfl, ENNReal.toReal_zero, mul_zero]

/-- **E2, local, subadditive form**: `Δ_ℓ(s t, S) ≤ Δ_ℓ(s, t S) + Δ_ℓ(t, S)`. -/
theorem localDefect_mul_le (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localImageDefectENNReal ℓ (s * t) S ≤
      A.localImageDefectENNReal ℓ s (S.map (intMatrixCast ℚ t)) + A.localImageDefectENNReal ℓ t S := by
  show (A.pl ℓ).T.rel (A.realize ℓ (S.map (intMatrixCast ℚ (s * t)))) ((A.realize ℓ S).map (s * t)) ≤
    (A.pl ℓ).T.rel (A.realize ℓ ((S.map (intMatrixCast ℚ t)).map (intMatrixCast ℚ s)))
      ((A.realize ℓ (S.map (intMatrixCast ℚ t))).map s) +
    (A.pl ℓ).T.rel (A.realize ℓ (S.map (intMatrixCast ℚ t))) ((A.realize ℓ S).map t)
  rw [castMul, map_mul, map_mul]
  exact (rel_triangle _ _ _ _).trans (add_le_add le_rfl (rel_map_le _ s _ _))

/-- A finite weighted sum over primes, read in `ℝ`. -/
theorem tsum_toReal {x : Nat.Primes → ℝ≥0∞} (hx : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * x ℓ ≠ ∞) :
    ∑' ℓ : Nat.Primes, Real.log ℓ * (x ℓ).toReal = (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * x ℓ).toReal := by
  rw [ENNReal.tsum_toReal_eq (fun ℓ => ENNReal.ne_top_of_tsum_ne_top hx ℓ)]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

/-- **E2, subadditive form** (the inequality half of release `globalImageDefect_comp_add_restrictedKernel`). -/
theorem globalDefect_mul_le (d : ArakelovDegree A) {S : A.M.Sub ι} (hS : A.IsStepGenerated S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    A.globalImageDefect (s * t) S ≤ A.globalImageDefect s (rationalImage t S) + A.globalImageDefect t S := by
  have hg := d.summable s (rationalImage t S) (SubmoduleSystem.GeneratedBy.map _ hS)
  have hh := d.summable t S hS
  have hle : A.globalImageDefectENNReal (s * t) S ≤
      A.globalImageDefectENNReal s (rationalImage t S) + A.globalImageDefectENNReal t S := by
    show ∑' ℓ : Nat.Primes, _ ≤ (∑' ℓ : Nat.Primes, _) + ∑' ℓ : Nat.Primes, _
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun ℓ => ?_
    rw [← mul_add]
    gcongr
    exact localDefect_mul_le ℓ s t S
  have hf : A.globalImageDefectENNReal (s * t) S ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hg, hh⟩) hle
  show ∑' ℓ : Nat.Primes, Real.log ℓ * (A.localImageDefectENNReal ℓ (s * t) S).toReal ≤
    ∑' ℓ : Nat.Primes, Real.log ℓ * (A.localImageDefectENNReal ℓ s (rationalImage t S)).toReal +
      ∑' ℓ : Nat.Primes, Real.log ℓ * (A.localImageDefectENNReal ℓ t S).toReal
  rw [tsum_toReal (x := fun ℓ => A.localImageDefectENNReal ℓ (s * t) S) hf,
    tsum_toReal (x := fun ℓ => A.localImageDefectENNReal ℓ s (rationalImage t S)) hg,
    tsum_toReal (x := fun ℓ => A.localImageDefectENNReal ℓ t S) hh]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hg, hh⟩) hle).trans_eq (ENNReal.toReal_add hg hh)

end Geometry

end Step6Map.Own
