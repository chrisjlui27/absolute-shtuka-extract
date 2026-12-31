import OwnAbc.S09DualOb

/-!
# Step 9, duality part 14: the rank function `ν_B(U) = min {J | U ≲ GHZ_J ⊗ B}`

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §10.

`ν_B` is monotone under restrictions, subadditive on sums (`F + G ≼ F ⊕ G ≲ GHZ_J ⊗ B ⊕ GHZ_J' ⊗ B
≼ GHZ_{J+J'} ⊗ B`), zero at `0`, and respects `≲` between integral tensors after tensoring with any `U`.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Dual
open Finset ArithmeticProofFramework

variable {V : Type} {X Y W : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (W v)]

theorem tensorPower_smul (n : ℕ) (c : ℚ) (S : (∀ v, X v) → ℚ) (z : ∀ v, Fin n → X v) :
    tensorPower n (fun x => c * S x) z = c ^ n * tensorPower n S z := by
  unfold tensorPower
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

/-- Scaling the left side keeps `≲`. -/
theorem mem_smul_left {O : MemConstMaxMaxData} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (c : ℚ)
    (h : MemExpCondition O S T) : MemExpCondition O (fun x => c * S x) T := by
  intro η hη
  obtain ⟨n₀, hn₀, H⟩ := h η hη
  refine ⟨n₀, hn₀, fun C hC n hn θ => ?_⟩
  obtain ⟨J, hJ, A, hh, Z, hZ⟩ := H C hC n hn (θ * (c : ℝ) ^ n)
  refine ⟨J, hJ, A, hh, Z, fun x => ?_⟩
  have := hZ x
  rw [tensorPower_smul]
  push_cast
  convert this using 3
  ring

theorem exists_clear (S : (∀ v, X v) → ℚ) : ∃ q : ℕ, 0 < q ∧ Integral (fun x => (q : ℚ) * S x) := by
  refine ⟨∏ x, (S x).den, prod_pos fun x _ => Rat.den_pos _, fun x => ?_⟩
  obtain ⟨k, hk⟩ : (S x).den ∣ ∏ y, (S y).den := dvd_prod_of_mem (fun y => (S y).den) (mem_univ x)
  refine ⟨(S x).num * k, ?_⟩
  rw [hk]
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

theorem integral_nat_mul {S : (∀ v, X v) → ℚ} (hS : Integral S) (k : ℕ) : Integral (fun x => (k : ℚ) * S x) :=
  fun x => by
    obtain ⟨m, hm⟩ := hS x
    exact ⟨k * m, by show (k : ℚ) * S x = _; rw [hm]; push_cast; ring⟩

/-- A restriction followed by `≲`. -/
theorem mem_of_rs_mem [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, W v) → ℚ}
    (hU : Integral U) (h : IsRationalTensorRestriction S T) (h' : MemExpCondition memC T U) :
    MemExpCondition memC S U := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨q, hq, hqT⟩ := exists_clear T
  exact mem_trans hU (mem_of_restr hqT (rs_trans h (rs_smul' v₀ (by positivity) T))) (mem_smul_left q h')

theorem mem_zero_left (T : (∀ v, Y v) → ℚ) : MemExpCondition memC (0 : (∀ v, X v) → ℚ) T := by
  intro η hη
  refine ⟨fun C => 1 * C ^ 3, mem_memC 1, fun C hC n hn θ =>
    ⟨0, by rw [Nat.cast_zero]; positivity, Fin.elim0, Fin.elim0, 0, fun x => ?_⟩⟩
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ C ^ 3 := one_le_pow₀ hC
    exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  have : tensorPower n (0 : (∀ v, X v) → ℚ) x = 0 := by
    unfold tensorPower
    exact prod_eq_zero (mem_univ ⟨0, hn1⟩) rfl
  simp only [this, Rat.cast_zero, mul_zero, univ_eq_empty, sum_empty, sub_zero, Pi.zero_apply,
    Int.cast_zero, abs_zero]
  positivity

/-- Only `0` is `≲` the zero tensor. -/
theorem eq_zero_of_mem_zero {F : (∀ v, X v) → ℚ} {Z : (∀ v, Y v) → ℚ} (hZ : ∀ y, Z y = 0)
    (h : MemExpCondition memC F Z) : F = 0 := by
  by_contra hF
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hF
  obtain ⟨n₀, -, H⟩ := h 1 one_pos
  set n : ℕ := ⌈n₀ 1⌉₊ + 1 with hn_def
  have hn : n₀ 1 ≤ n := by
    have := Nat.le_ceil (n₀ 1)
    rw [hn_def]; push_cast; linarith
  set xx : ∀ v, Fin n → X v := fun v _ => x v
  have hP : tensorPower n F xx = F x ^ n := by simp [tensorPower, xx]
  have hP0 : (tensorPower n F xx : ℝ) ≠ 0 := by rw [hP]; exact_mod_cast pow_ne_zero _ hx
  obtain ⟨J, -, A, hh, Zi, hZi⟩ := H 1 le_rfl n hn (1 / (2 * (tensorPower n F xx : ℝ)))
  have e1 : ∀ j, (cardInProof_7 (A j) (tensorPower n Z) xx : ℝ) = 0 := fun j => by
    rw [cardInProof_7_eq]
    refine sum_eq_zero fun y _ => ?_
    have : tensorPower n Z y = 0 := prod_eq_zero (mem_univ ⟨0, by omega⟩) (hZ _)
    simp [this]
  have h2 := hZi xx
  simp only [e1, zero_div, sum_const_zero, sub_zero] at h2
  have e2 : 1 / (2 * (tensorPower n F xx : ℝ)) * (tensorPower n F xx : ℝ) = 1 / 2 := by
    field_simp
  rw [e2] at h2
  have h3 : Real.exp (-1 * n) < 1 / 2 := by
    have h4 : Real.exp (-1 * n) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      linarith)
    linarith [Real.exp_neg_one_lt_half]
  have hk : (Zi xx : ℝ) ≤ 0 ∨ 1 ≤ (Zi xx : ℝ) := by
    rcases le_or_gt (Zi xx) 0 with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  rw [abs_le] at h2
  rcases hk with hk | hk <;> linarith [h2.1, h2.2]

/-- The GHZ tensor on `J` letters. -/
abbrev ghz (V : Type) [Fintype V] (J : ℕ) : (V → Fin J) → ℚ := equalityTensor (A := Fin J) (univ : Finset V)

theorem integral_ghz (J : ℕ) : Integral (ghz V J) := fun z => by
  unfold ghz equalityTensor
  split_ifs
  exacts [⟨1, by simp⟩, ⟨0, by simp⟩]

/-- The rank function. -/
def nu (B : (∀ v, Y v) → ℚ) (U : Ob V) : ℝ :=
  (sInf {J : ℕ | MemExpCondition memC (X := fun _ => U.X) U.f (tensorKroneckerProduct (ghz V J) B)} : ℕ)

theorem nu_le {B : (∀ v, Y v) → ℚ} {U : Ob V} {J : ℕ}
    (h : MemExpCondition memC (X := fun _ => U.X) U.f (tensorKroneckerProduct (ghz V J) B)) : nu B U ≤ J :=
  Nat.cast_le.2 (Nat.sInf_le h)

theorem nu_spec [Nonempty V] {B : (∀ v, Y v) → ℚ} (hB : Integral B) {t : ∀ v, Y v} (hBt : B t ≠ 0) (U : Ob V) :
    ∃ J : ℕ, nu B U = J ∧
      MemExpCondition memC (X := fun _ => U.X) U.f (tensorKroneckerProduct (ghz V J) B) :=
  ⟨_, rfl, Nat.sInf_mem (s := {J : ℕ | MemExpCondition memC (X := fun _ => U.X) U.f
    (tensorKroneckerProduct (ghz V J) B)})
    ⟨Fintype.card (∀ _ : V, U.X),
      mem_of_restr (integral_kron (integral_ghz _) hB) (rs_ghz (X := fun _ => U.X) U.f le_rfl hBt)⟩⟩

theorem kron_ghz_zero [Nonempty V] (B : (∀ v, Y v) → ℚ) (y : ∀ v, Fin 0 × Y v) :
    tensorKroneckerProduct (ghz V 0) B y = 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact (y v₀).1.elim0

theorem nu_mono [Nonempty V] {B : (∀ v, Y v) → ℚ} (hB : Integral B) {t : ∀ v, Y v} (hBt : B t ≠ 0)
    (S T : Ob V) (h : S.Rs T) : nu B S ≤ nu B T := by
  obtain ⟨J, e, hT⟩ := nu_spec hB hBt T
  rw [e]
  exact nu_le (mem_of_rs_mem (integral_kron (integral_ghz _) hB) h hT)

theorem nu_zero {B : (∀ v, Y v) → ℚ} (A : Type) [Fintype A] : nu B (ob (V := V) (0 : (V → A) → ℚ)) = 0 :=
  le_antisymm ((nu_le (mem_zero_left (X := fun _ => A) _)).trans_eq Nat.cast_zero) (Nat.cast_nonneg _)

theorem ghz_kron_ne [Nonempty V] {B : (∀ v, Y v) → ℚ} {t : ∀ v, Y v} (hBt : B t ≠ 0) (K : ℕ) (hK : 0 < K) :
    tensorKroneckerProduct (ghz V K) B ≠ 0 := fun h0 => by
  have := congrFun h0 (fun v => ((⟨0, hK⟩ : Fin K), t v))
  simp [tensorKroneckerProduct, ghz, equalityTensor, hBt] at this

theorem clear_two {A : Type} [Fintype A] (F G : (V → A) → ℚ) : ∃ q : ℕ, 0 < q ∧
    Integral (X := fun _ => A) (fun x => (q : ℚ) * F x) ∧ Integral (X := fun _ => A) (fun x => (q : ℚ) * G x) := by
  obtain ⟨q₁, hq₁, hF₁⟩ := exists_clear (X := fun _ => A) F
  obtain ⟨q₂, hq₂, hG₂⟩ := exists_clear (X := fun _ => A) G
  refine ⟨q₂ * q₁, by positivity, fun x => ?_, fun x => ?_⟩
  · obtain ⟨m, hm⟩ := integral_nat_mul hF₁ q₂ x
    exact ⟨m, by rw [← hm]; push_cast; ring⟩
  · obtain ⟨m, hm⟩ := integral_nat_mul hG₂ q₁ x
    exact ⟨m, by rw [← hm]; push_cast; ring⟩

theorem nu_add_pos [Nonempty V] {B : (∀ v, Y v) → ℚ} (hB : Integral B) {t : ∀ v, Y v} (hBt : B t ≠ 0)
    {A : Type} [Fintype A] (F G : (V → A) → ℚ) {J J' : ℕ} (hJ : 0 < J) (hJ' : 0 < J')
    (hF : MemExpCondition memC (X := fun _ => A) F (tensorKroneckerProduct (ghz V J) B))
    (hG : MemExpCondition memC (X := fun _ => A) G (tensorKroneckerProduct (ghz V J') B)) :
    MemExpCondition memC (X := fun _ => A) (F + G) (tensorKroneckerProduct (ghz V (J + J')) B) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨q, hq0, hqF, hqG⟩ := clear_two F G
  have hint := fun K => integral_kron (integral_ghz (V := V) K) hB
  have r1 : IsRationalTensorRestriction (X := fun _ => A) (F + G)
      ((fun x => (q : ℚ) * F x) + (fun x => (q : ℚ) * G x)) := by
    have e4 : (F + G) = fun x => (q : ℚ)⁻¹ * (((fun x => (q : ℚ) * F x) + (fun x => (q : ℚ) * G x)) x) := by
      funext x; simp only [Pi.add_apply]; field_simp
    rw [e4]
    exact rs_smul v₀ _ _
  have m1 := mem_dsum (hint J) (hint J') (ghz_kron_ne hBt J hJ) (ghz_kron_ne hBt J' hJ') hqG
    (mem_smul_left q hF) (mem_smul_left q hG)
  have m2 := mem_trans (hint (J + J')) m1 (mem_of_restr (hint (J + J')) (rs_dsum_ghz J J' B))
  exact mem_of_rs_mem (hint (J + J')) (rs_trans r1 (rs_add_dsum _ _)) m2

theorem nu_add [Nonempty V] {B : (∀ v, Y v) → ℚ} (hB : Integral B) {t : ∀ v, Y v} (hBt : B t ≠ 0)
    {A : Type} [Fintype A] (F G : (V → A) → ℚ) : nu B (ob (F + G)) ≤ nu B (ob F) + nu B (ob G) := by
  obtain ⟨J, e, hF⟩ := nu_spec hB hBt (ob F)
  obtain ⟨J', e', hG⟩ := nu_spec hB hBt (ob G)
  rw [e, e']
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst hJ
    have h0 : F = 0 := eq_zero_of_mem_zero (kron_ghz_zero B) hF
    have e3 : F + G = G := by rw [h0, zero_add]
    rw [e3, e']
    simp
  rcases Nat.eq_zero_or_pos J' with hJ' | hJ'
  · subst hJ'
    have h0 : G = 0 := eq_zero_of_mem_zero (kron_ghz_zero B) hG
    have e3 : F + G = F := by rw [h0, add_zero]
    rw [e3, e]
    simp
  exact (nu_le (nu_add_pos hB hBt F G hJ hJ' hF hG)).trans_eq (by push_cast; ring)

/-- **`ν_B` is monotone, subadditive and zero at zero.** -/
theorem pt_nu [Nonempty V] {B : (∀ v, Y v) → ℚ} (hB : Integral B) {t : ∀ v, Y v} (hBt : B t ≠ 0) :
    Pt (nu (V := V) B) :=
  ⟨nu_mono hB hBt, fun A _ F G => nu_add hB hBt F G, fun A _ => nu_zero A⟩

/-- `ν_B` respects `≲` between integral tensors, after tensoring with any `U`. -/
theorem nu_rel [Nonempty V] {B : (∀ v, Y v) → ℚ} (hB : Integral B) {t : ∀ v, Y v} (hBt : B t ≠ 0)
    {S T : Ob V} (hT : Integral (X := fun _ => T.X) T.f)
    (h : MemExpCondition memC (X := fun _ => S.X) (Y := fun _ => T.X) S.f T.f) (U : Ob V) :
    nu B (S * U) ≤ nu B (T * U) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨J, e, hTU⟩ := nu_spec hB hBt (T * U)
  rw [e]
  obtain ⟨q, hq, hqU⟩ := exists_clear (X := fun _ => U.X) U.f
  have hint := integral_kron (integral_ghz (V := V) J) hB
  have a : IsRationalTensorRestriction (X := fun _ => (S * U).X) (S * U).f
      (tensorKroneckerProduct (X := fun _ => S.X) (Y := fun _ => U.X) S.f (fun x => (q : ℚ) * U.f x)) :=
    rs_kron (rs_refl _) (rs_smul' v₀ (by positivity) _)
  have b := mem_kron hT hqU h
  have c : MemExpCondition memC (tensorKroneckerProduct (X := fun _ => T.X) (Y := fun _ => U.X) T.f
      (fun x => (q : ℚ) * U.f x)) (tensorKroneckerProduct (ghz V J) B) := by
    have := mem_smul_left q hTU
    convert this using 1
    funext x
    simp only [tensorKroneckerProduct, Ob.mul_f]
    ring
  exact nu_le (mem_of_rs_mem hint a (mem_trans hint b c))

theorem tp_succ (m : ℕ) (S : (∀ v, X v) → ℚ) (s : ∀ v, Fin (m + 1) → X v) :
    tensorPower (m + 1) S s = S (fun v => s v 0) * tensorPower m S (fun v => Fin.tail (s v)) := by
  unfold tensorPower
  rw [Fin.prod_univ_succ]
  rfl

/-- The power object. -/
abbrev obPow (m : ℕ) (S : Ob V) : Ob V := ob (tensorPower (X := fun _ => S.X) m S.f)

/-- **One more power step**: `ν_{T^{m+1}}(S^{m+1}·T·W) ≤ ν_{T^m}(S^m·S·W)`. -/
theorem nu_step [Nonempty V] {S T : Ob V} (hT : Integral (X := fun _ => T.X) T.f) (h0 : T.f ≠ 0) (m : ℕ)
    (W : Ob V) :
    nu (tensorPower (X := fun _ => T.X) (m + 1) T.f) (obPow (m + 1) S * (T * W)) ≤
      nu (tensorPower (X := fun _ => T.X) m T.f) (obPow m S * (S * W)) := by
  obtain ⟨y, hy⟩ := tensorPower_ne_zero (Y := fun _ => T.X) h0 m
  obtain ⟨J, e, h⟩ := nu_spec (integral_pow hT m) hy (obPow m S * (S * W))
  rw [e]
  apply nu_le
  have hint := integral_kron (integral_ghz (V := V) J) (integral_pow hT (m + 1))
  have k := mem_kron (integral_kron (integral_ghz J) (integral_pow hT m)) hT h
  have r1 : IsRationalTensorRestriction (X := fun _ => (obPow (m + 1) S * (T * W)).X)
      (obPow (m + 1) S * (T * W)).f
      (tensorKroneckerProduct (X := fun _ => (obPow m S * (S * W)).X) (Y := fun _ => T.X)
        (obPow m S * (S * W)).f T.f) :=
    rs_reindex (fun _ (p : (Fin (m + 1) → S.X) × (T.X × W.X)) => ((Fin.tail p.1, (p.1 0, p.2.2)), p.2.1))
      fun x => by
      show tensorPower (X := fun _ => S.X) (m + 1) S.f _ * (T.f _ * W.f _) =
        (tensorPower (X := fun _ => S.X) m S.f _ * (S.f _ * W.f _)) * T.f _
      rw [tp_succ]
      ring
  have r2 : IsRationalTensorRestriction
      (tensorKroneckerProduct (tensorKroneckerProduct (ghz V J) (tensorPower (X := fun _ => T.X) m T.f)) T.f)
      (tensorKroneckerProduct (ghz V J) (tensorPower (X := fun _ => T.X) (m + 1) T.f)) :=
    rs_reindex (fun _ p => (p.1.1, Fin.cons p.2 p.1.2)) fun x => by
      simp only [tensorKroneckerProduct, tp_succ, Fin.cons_zero, Fin.tail_cons]
      ring
  exact mem_of_rs_mem hint r1 (mem_trans hint k (mem_of_restr hint r2))

end OwnAbc.Step9.Dual
