import OwnAbc.S03Tau
import OwnAbc.S03Ideal

/-!
# Step 3, E1: the wiring, and counting lattice points in a simplex

Status: **ours** (Mathlib + release *definitions*). `step3-math.md`, §4' and §8.

**Counting.** For positive weights `w_1, …, w_k` and `T > 0`, the simplex `{β ∈ ℕ^k : Σ w_i β_i < T}` has at least
`T^k / (k! ∏ w_i)` points. Induction on `k`: slicing by the last coordinate `j` (with `w j < T`) gives
`Σ_j (T − w j)^(k−1) / ((k−1)! ∏' w)`, and `T^k ≤ k w Σ_j (T − w j)^(k−1)` by telescoping
`T^k = Σ_j (a_j^k − a_{j+1}^k)` with `a_j = max(T − w j, 0)` and `a^k − b^k ≤ k a^(k−1) (a − b)`.

**Wiring** (`e1_of`): E1 from the norm statement E1b (`InfiniteMvPolynomialCondition_2`) and the Taylor map
(`PrimeMvPolynomialCondition_13`). Take `U` = the `K`-span of the `D_I Q` with `wt I ≤ c`, the box exponents
`(γ + 1) p^(m − level)`, and `J = I(c + δ, Q)`. Every coefficient of `τ Q'` (`Q' ∈ U`) at a `y`-monomial of weight
`≤ δ p^m` is a `D_β Q'`, hence in `J`. E1b gives `R ∈ J^ρ`, `ρ` = the number of such monomials, of weight
`≤ γ p^m ∏ (box exponents)`, and counting turns `∏ (box exponents)` into `k! e^k ρ`.
-/

noncomputable section

namespace OwnAbc.Step3
open MvPolynomial Finsupp OwnAbc.WittWeight OwnAbc.WittTaylor
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittCoordinateVanishing

section Count

theorem pow_sub_pow_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (n : ℕ) :
    a ^ (n + 1) - b ^ (n + 1) ≤ (n + 1) * a ^ n * (a - b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : 0 ≤ a := hb.trans hab
    have e : a ^ (n + 2) - b ^ (n + 2) = a * (a ^ (n + 1) - b ^ (n + 1)) + b ^ (n + 1) * (a - b) := by ring
    have h1 : b ^ (n + 1) ≤ a ^ (n + 1) := pow_le_pow_left₀ hb hab _
    have h2 := mul_le_mul_of_nonneg_left ih ha
    have h3 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hab)
    rw [e]
    calc a * (a ^ (n + 1) - b ^ (n + 1)) + b ^ (n + 1) * (a - b)
        ≤ a * ((n + 1) * a ^ n * (a - b)) + a ^ (n + 1) * (a - b) := add_le_add h2 h3
      _ = ((n + 1 : ℕ) + 1 : ℝ) * a ^ (n + 1) * (a - b) := by push_cast; ring

/-- **Slices**: `T^(n+1) ≤ (n+1) w Σ_{j : w j < T} (T − w j)^n`. -/
theorem pow_le_sum_slices {w T : ℝ} (hw : 0 < w) (hT : 0 < T) (n : ℕ) :
    T ^ (n + 1) ≤ (n + 1) * w * ∑ j ∈ Finset.range ⌈T / w⌉₊, (T - w * j) ^ n := by
  set J := ⌈T / w⌉₊
  set a : ℕ → ℝ := fun j => max (T - w * j) 0
  have ha0 : a 0 = T := by simp [a, hT.le]
  have haJ : a J = 0 := by
    have : T / w ≤ J := Nat.le_ceil _
    have : T ≤ w * J := by rwa [div_le_iff₀ hw, mul_comm] at this
    simp only [a]; exact max_eq_right (by linarith)
  have htel : T ^ (n + 1) = ∑ j ∈ Finset.range J, (a j ^ (n + 1) - a (j + 1) ^ (n + 1)) := by
    rw [Finset.sum_range_sub' (fun j => a j ^ (n + 1)), ha0, haJ, zero_pow (Nat.succ_ne_zero n), sub_zero]
  rw [htel, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjJ : (j : ℝ) < T / w := Nat.lt_ceil.1 (Finset.mem_range.1 hj)
  have hpos : 0 < T - w * j := by rw [lt_div_iff₀ hw] at hjJ; linarith
  have haj : a j = T - w * j := max_eq_left hpos.le
  have hb0 : 0 ≤ a (j + 1) := le_max_right _ _
  have hba : a (j + 1) ≤ a j := by
    simp only [a]; push_cast
    exact max_le_max (by nlinarith) le_rfl
  have hdiff : a j - a (j + 1) ≤ w := by
    rw [haj]
    have : T - w * ((j + 1 : ℕ) : ℝ) ≤ a (j + 1) := le_max_left _ _
    push_cast at this; linarith
  calc a j ^ (n + 1) - a (j + 1) ^ (n + 1) ≤ (n + 1) * a j ^ n * (a j - a (j + 1)) := pow_sub_pow_le hb0 hba n
    _ ≤ (n + 1) * a j ^ n * w := mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = (n + 1) * w * (T - w * j) ^ n := by rw [haj]; ring

variable {σ : Type} (w : σ → ℝ)

/-- **Lattice points in a simplex**, on the coordinates in `s`. -/
theorem exists_simplex_points (hw : ∀ v, 0 < w v) (s : Finset σ) :
    ∀ T : ℝ, 0 < T → ∃ F : Finset (σ →₀ ℕ), (∀ β ∈ F, ↑β.support ⊆ (s : Set σ) ∧ weight w β < T) ∧
      T ^ s.card ≤ s.card.factorial * (∏ v ∈ s, w v) * F.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro T hT
    refine ⟨{0}, fun β hβ => ?_, by simp⟩
    rw [Finset.mem_singleton.1 hβ]; simp [hT]
  | insert v s hv ih =>
    intro T hT
    set J := ⌈T / w v⌉₊
    have hpos : ∀ j ∈ Finset.range J, 0 < T - w v * j := fun j hj => by
      have hjJ : (j : ℝ) < T / w v := Nat.lt_ceil.1 (Finset.mem_range.1 hj)
      rw [lt_div_iff₀ (hw v)] at hjJ; linarith
    choose! F hF hcard using fun j : ℕ => fun hj : j ∈ Finset.range J => ih (T - w v * j) (hpos j hj)
    set G : Finset (Σ _ : ℕ, σ →₀ ℕ) := (Finset.range J).sigma F
    let f : (Σ _ : ℕ, σ →₀ ℕ) → σ →₀ ℕ := fun x => x.2 + Finsupp.single v x.1
    have hfv : ∀ x ∈ G, x.2 v = 0 := fun x hx => by
      rw [Finset.mem_sigma] at hx
      by_contra h
      exact hv ((hF x.1 hx.1 x.2 hx.2).1 (Finsupp.mem_support_iff.2 h))
    have hinj : Set.InjOn f G := by
      intro x hx y hy hxy
      have hxv := congrArg (fun β => β v) hxy
      simp only [f, Finsupp.add_apply, Finsupp.single_eq_same, hfv x hx, hfv y hy, zero_add] at hxv
      have h2 : x.2 = y.2 := by
        have := hxy; simp only [f] at this; rw [hxv] at this; exact add_right_cancel this
      exact Sigma.ext hxv (heq_of_eq h2)
    refine ⟨G.image f, fun β hβ => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hβ
      have hx' := Finset.mem_sigma.1 hx
      obtain ⟨hs, hwt⟩ := hF x.1 hx'.1 x.2 hx'.2
      refine ⟨fun t ht => ?_, ?_⟩
      · rcases Finset.mem_union.1 (Finsupp.support_add ht) with h | h
        · exact Finset.mem_insert_of_mem (hs h)
        · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]; exact Finset.mem_insert_self _ _
      · simp only [f, map_add, weight_single, nsmul_eq_mul]
        linarith
    · rw [Finset.card_image_of_injOn hinj, Finset.card_sigma, Finset.card_insert_of_notMem hv,
        Finset.prod_insert hv, Nat.factorial_succ]
      have hP : 0 ≤ ∏ v ∈ s, w v := Finset.prod_nonneg fun v _ => (hw v).le
      have hsl := pow_le_sum_slices (hw v) hT s.card
      calc T ^ (s.card + 1) ≤ (s.card + 1) * w v * ∑ j ∈ Finset.range J, (T - w v * j) ^ s.card := hsl
        _ ≤ (s.card + 1) * w v * ∑ j ∈ Finset.range J,
              (s.card.factorial * (∏ v ∈ s, w v) * (F j).card : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => hcard j hj) ?_
          have := (hw v).le; positivity
        _ = ((s.card + 1) * s.card.factorial : ℕ) * (w v * ∏ v ∈ s, w v) *
              ((∑ j ∈ Finset.range J, (F j).card : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]; push_cast; ring

/-- Finitely many exponents of bounded weight. -/
theorem finite_weight_le [Finite σ] (hw : ∀ v, 0 < w v) (T : ℝ) : {β : σ →₀ ℕ | weight w β ≤ T}.Finite := by
  classical
  have := Fintype.ofFinite σ
  let b : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => ⌈T / w v⌉₊
  refine (Set.finite_Iic b).subset fun β hβ v => ?_
  show β v ≤ ⌈T / w v⌉₊
  have hle : (β v : ℝ) * w v ≤ weight w β := by
    rw [weight_apply, Finsupp.sum]
    by_cases h : v ∈ β.support
    · rw [← Finset.add_sum_erase _ _ h, nsmul_eq_mul]
      have : 0 ≤ ∑ x ∈ β.support.erase v, β x • w x :=
        Finset.sum_nonneg fun x _ => nsmul_nonneg (hw x).le _
      linarith
    · rw [Finsupp.notMem_support_iff.1 h]; simp only [Nat.cast_zero, zero_mul]
      exact Finset.sum_nonneg fun x _ => nsmul_nonneg (hw x).le _
  have : (β v : ℝ) ≤ T / w v := by rw [le_div_iff₀ (hw v)]; exact hle.trans hβ
  exact Nat.cast_le.1 (this.trans (Nat.le_ceil _))

/-- **Counting**: `T^k ≤ k! (∏ w) · #{β : wt β < T}`. -/
theorem count_simplex [Fintype σ] (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 < T) :
    T ^ Fintype.card σ ≤ (Fintype.card σ).factorial * (∏ v, w v) * {β : σ →₀ ℕ | weight w β < T}.ncard := by
  obtain ⟨F, hF, hc⟩ := exists_simplex_points w hw Finset.univ T hT
  rw [Finset.card_univ] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun v _ => (hw v).le)))
  have hfin := (finite_weight_le w hw T).subset fun β (hβ : weight w β < T) => hβ.le
  rw [← Set.ncard_coe_finset]
  exact_mod_cast Set.ncard_le_ncard (fun β hβ => (hF β hβ).2) hfin

end Count

section Wiring
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} {dep : ι → ℕ} (K : Type) [Field K]

theorem weight_cast {σ : Type} (w : σ → ℕ) (β : σ →₀ ℕ) :
    ((weight w β : ℕ) : ℝ) = weight (fun v => (w v : ℝ)) β := by
  rw [weight_apply, weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [smul_eq_mul, nsmul_eq_mul]; push_cast; ring

/-- The digit weight `p^level` is `p^m` times the release's weight, at length `m + 1`. -/
theorem weight_eq_pow {r m : ℕ} (a : ProjectiveVarietiesCondition (depInProof r (m + 1))) :
    ((weight (fun v : elimInr (depInProof r (m + 1)) => p ^ v.1.2) a : ℕ) : ℝ) = (p : ℝ) ^ m * asIdealEqP p 1 a := by
  have h := wt_eq (p := p) (dep := depInProof r (m + 1)) (fun _ => 1) a
  have hw : wN (p := p) (dep := depInProof r (m + 1)) (fun _ => 1) = fun v => p ^ v.1.2 := by
    funext v; simp [wN]
  rw [hw] at h
  rw [← h, asIdealEqP_eq]
  unfold wt
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  simp only [wW, Pi.one_apply, one_mul]
  have hd : depInProof r (m + 1) v.1.1 = m + 1 := rfl
  rw [hd, pow_succ]
  field_simp
  push_cast; ring

theorem finite_asIdealEqP {r n : ℕ} (c : ℝ) :
    {I : ProjectiveVarietiesCondition (depInProof r n) | asIdealEqP p 1 I ≤ c}.Finite := by
  have hw : ∀ v : elimInr (depInProof r n), 0 < (1 : Fin r → ℝ) v.1.1 * natDegreeBound p v := fun v => by
    simp only [Pi.one_apply, one_mul]; unfold natDegreeBound
    have : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
    positivity
  exact finite_weight_le _ hw c

/-- **E1 from E1b and the Taylor map** (`ArithmeticCondition_67`). -/
theorem e1_of : ArithmeticCondition_67 := by
  intro hdet hshift p _ K _ _ r m S Q c γ δ e hS hQ hδ hδγ he hR0
  classical
  obtain ⟨τ, hτ, hcoeff⟩ := hshift p K r (m + 1) S hS
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hpm : 0 < p ^ m := pow_pos hp0 m
  have hpmR : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast hpm
  set w : elimInr (depInProof r (m + 1)) → ℕ := fun v => p ^ v.1.2
  set f : {v // v ∉ S} ↪ elimInr (depInProof r (m + 1)) := Function.Embedding.subtype (· ∉ S) with hf
  set ex : {v // v ∉ S} → ℕ := fun v => (γ + 1) * p ^ (m - v.1.1.2)
  set U : Submodule K (idealMvPowerSeries K (depInProof r (m + 1))) :=
    Submodule.span K ((fun I => D p K I Q) '' {I | asIdealEqP p 1 I ≤ c})
  have hUI : ∀ Q' ∈ U, Q' ∈ idealDep p c Q := fun Q' hQ' =>
    (Submodule.span_le (p := (idealDep p c Q).restrictScalars K)).2
      (by rintro _ ⟨I, hI, rfl⟩; exact Ideal.subset_span ⟨I, hI, rfl⟩) hQ'
  have hUw : ∀ Q' ∈ U, ∀ a ∈ Q'.support, asIdealEqP p 1 a ≤ γ := fun Q' hQ' =>
    (Submodule.span_le (p := submoduleDep p (depInProof r (m + 1)) K 1 γ)).2 (by
      rintro _ ⟨I, -, rfl⟩
      have h := D_mem p (depInProof r (m + 1)) K 1 (fun _ => zero_le_one) γ Q
        ((mem_submoduleDep_iff p _ K 1 γ Q).1 hQ) I
      rw [SetLike.mem_coe, mem_submoduleDep_iff, mem_polyF]
      intro a ha
      have := (mem_polyF _ _ _).1 h a ha
      have h0 := asIdealEqP_nonneg (p := p) 1 (fun _ => zero_le_one) I
      rw [asIdealEqP_eq] at h0
      linarith) hQ' |> fun h a ha => by
        have := (mem_polyF _ _ _).1 ((mem_submoduleDep_iff p _ K 1 γ Q').1 h) a ha
        rwa [← asIdealEqP_eq] at this
  have hrange : (Set.range f)ᶜ = S := by
    ext v; simp [hf]
  have hbox : ∀ v, ex v * w (f v) = (γ + 1) * p ^ m := fun v => by
    have hv : v.1.1.2 ≤ m := Nat.lt_succ_iff.1 v.1.2
    show (γ + 1) * p ^ (m - v.1.1.2) * p ^ v.1.1.2 = (γ + 1) * p ^ m
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hv]
  have hfd : MvPolynomialSubmoduleShiftData w f τ U ex (γ * p ^ m) ((γ + 1) * p ^ m) := by
    refine ⟨hτ, Submodule.fg_span ((finite_asIdealEqP c).image _), fun Q' hQ' a ha => ?_, ?_, fun v => ?_, ?_⟩
    · have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m : ℕ) : ℝ) := by
        rw [weight_eq_pow, Nat.cast_mul, Nat.cast_pow, mul_comm (γ : ℝ)]
        exact mul_le_mul_of_nonneg_left (hUw Q' hQ' a ha) hpmR.le
      exact_mod_cast h3
    · exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self γ) hpm
    · exact hbox v
    · obtain ⟨R, hR, hR0, hRS⟩ := hR0
      refine ⟨R, ?_, hR0, by rwa [hrange]⟩
      refine (Ideal.span_le.2 ?_) hR
      rintro _ ⟨I, hI, rfl⟩
      exact Ideal.subset_span (Submodule.subset_span ⟨I, hI, rfl⟩)
  have hlt : δ * p ^ m < (γ + 1) * p ^ m := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hδγ) hpm
  have hJ : ∀ Q' ∈ U, ∀ β, weight (w ∘ f) β ≤ δ * p ^ m → (τ Q').coeff β ∈ idealDep p (c + δ) Q := by
    intro Q' hQ' β hβ
    rw [hcoeff]
    have hD := D_mem_Iω (p := p) K 1 (fun _ => zero_le_one) (hUI Q' hQ') (β.mapDomain Subtype.val)
    refine Iω_mono (p := p) K 1 ?_ Q hD
    have h2 : weight (w ∘ f) β = weight w (β.mapDomain Subtype.val) := (weight_mapDomain _ w β).symm
    have h3 : ((weight (w ∘ f) β : ℕ) : ℝ) ≤ ((δ * p ^ m : ℕ) : ℝ) := by exact_mod_cast hβ
    rw [h2, weight_eq_pow, Nat.cast_mul, Nat.cast_pow, mul_comm (δ : ℝ)] at h3
    linarith [le_of_mul_le_mul_left h3 hpmR]
  obtain ⟨R, hR0, hRS, hRJ, hRw⟩ :=
    hdet (elimInr (depInProof r (m + 1))) {v // v ∉ S} K w f τ U ex _ _ (δ * p ^ m) (idealDep p (c + δ) Q) hfd hlt hJ
  set A : Set ({v // v ∉ S} →₀ ℕ) := {β | weight (w ∘ f) β ≤ δ * p ^ m} with hA
  set k := Fintype.card {v // v ∉ S}
  have hk : Sᶜ.ncard = k := by
    rw [← Nat.card_coe_set_eq]; exact Nat.card_eq_fintype_card
  set wr : {v // v ∉ S} → ℝ := fun v => (((w ∘ f) v : ℕ) : ℝ) with hwr
  have hwr0 : ∀ v, 0 < wr v := fun v => by
    show (0 : ℝ) < ((p ^ v.1.1.2 : ℕ) : ℝ)
    exact_mod_cast pow_pos hp0 _
  set T : ℝ := ((δ * p ^ m : ℕ) : ℝ) with hTdef
  have hT : 0 < T := by rw [hTdef]; exact_mod_cast Nat.mul_pos hδ hpm
  have hAT : A = {β | weight wr β ≤ T} := by
    ext β
    simp only [hA, Set.mem_setOf_eq, hTdef, hwr, ← weight_cast, Nat.cast_le]
  have hfin : A.Finite := hAT ▸ finite_weight_le wr hwr0 T
  have hsub : {β : {v // v ∉ S} →₀ ℕ | weight wr β < T} ⊆ A := fun β hβ => hAT ▸ (le_of_lt hβ : weight wr β ≤ T)
  have hcount := count_simplex wr hwr0 hT
  have hρ : (({β : {v // v ∉ S} →₀ ℕ | weight wr β < T}).ncard : ℝ) ≤ A.ncard := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  have hP : 0 < ∏ v, wr v := Finset.prod_pos fun v _ => hwr0 v
  have hprod : ((∏ v, ex v : ℕ) : ℝ) * ∏ v, wr v = (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k := by
    have h : (∏ v, ex v) * ∏ v, (w ∘ f) v = ((γ + 1) * p ^ m) ^ k := by
      rw [← Finset.prod_mul_distrib]
      simp only [Function.comp_apply]
      rw [Finset.prod_congr rfl fun v _ => hbox v, Finset.prod_const, Finset.card_univ]
    simp only [hwr]
    rw [← Nat.cast_prod, ← Nat.cast_mul, h, Nat.cast_pow]
  have hge : (((γ + 1) * p ^ m : ℕ) : ℝ) ≤ e * T := by
    have h : (γ + 1) * p ^ m ≤ e * (δ * p ^ m) := by
      calc (γ + 1) * p ^ m ≤ e * δ * p ^ m := Nat.mul_le_mul_right _ he
        _ = e * (δ * p ^ m) := by ring
    rw [hTdef]; exact_mod_cast h
  have h1 : T ^ k ≤ A.ncard * (k.factorial * ∏ v, wr v) := by
    refine hcount.trans ?_
    rw [mul_comm (A.ncard : ℝ)]
    exact mul_le_mul_of_nonneg_left hρ (mul_nonneg (by positivity) hP.le)
  have hmain : ((∏ v, ex v : ℕ) : ℝ) ≤ k.factorial * e ^ k * A.ncard := by
    refine le_of_mul_le_mul_right ?_ hP
    rw [hprod]
    calc (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k ≤ (e * T) ^ k := pow_le_pow_left₀ (by positivity) hge k
      _ = e ^ k * T ^ k := mul_pow _ _ _
      _ ≤ e ^ k * (A.ncard * (k.factorial * ∏ v, wr v)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k.factorial * e ^ k * A.ncard * ∏ v, wr v := by ring
  refine ⟨A.ncard, R, (Set.ncard_pos hfin).2 ⟨0, by simp [hA]⟩, hR0, by rwa [hrange] at hRS, hRJ, ?_⟩
  intro a ha
  have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m * ∏ v, ex v : ℕ) : ℝ) := by exact_mod_cast hRw a ha
  rw [weight_eq_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at h3
  show asIdealEqP p 1 a ≤ ((γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * A.ncard : ℕ) : ℝ)
  rw [hk]
  push_cast
  refine le_of_mul_le_mul_left ?_ hpmR
  calc (p : ℝ) ^ m * asIdealEqP p 1 a ≤ γ * p ^ m * ((∏ v, ex v : ℕ) : ℝ) := h3
    _ ≤ γ * p ^ m * (k.factorial * e ^ k * A.ncard) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = (p : ℝ) ^ m * (γ * k.factorial * e ^ k * A.ncard) := by ring

end Wiring

end OwnAbc.Step3
