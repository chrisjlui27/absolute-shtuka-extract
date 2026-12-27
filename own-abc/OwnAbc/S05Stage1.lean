import OwnAbc.S05Encoding

/-!
# Step 5b, part 2: the Taylor split of the factor evaluations (stage 1)

Status: **ours** (Mathlib + release *definitions*).

For a factor `u = u_{v,e}`, write `(a, b) = σ + ρ` with `σ = ψ(sig v (e+1))` and `ρ` the place carrier in one slot.
Taylor along Witt addition gives `P(a, b) = Σ_I (D_I P)(σ) · ρ^I`. Terms with `wt I < 1` are divisible by
`u₀^(p^m G)` (the vanishing hypothesis), terms with `1 ≤ wt I ≤ N` lie in the place-carrier ideal, and terms with
`wt I > N` vanish.
-/

noncomputable section

namespace OwnAbc.Stage1
open MvPolynomial OwnAbc.WittWeight OwnAbc.WittTaylor OwnAbc.Encoding
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.RationalAbc
open Arithmetic (submoduleInProof_15 null)

variable {p : ℕ} [hp : Fact p.Prime]

section Products
variable {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

theorem W_mul_le (a b : ℝ) :
    submoduleDep p dep K 1 a * submoduleDep p dep K 1 b ≤ submoduleDep p dep K 1 (a + b) := by
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  rw [mem_submoduleDep_iff] at hx hy ⊢
  exact (polyFil _ K _).mul_mem hx hy

theorem W_mono {a b : ℝ} (h : a ≤ b) : submoduleDep p dep K 1 a ≤ submoduleDep p dep K 1 b := by
  intro x hx
  rw [mem_submoduleDep_iff] at hx ⊢
  exact (polyFil _ K _).mono h hx

theorem mul_mem_mul_W (M : Submodule K (idealMvPowerSeries K dep)) {a b : ℝ} {x y : idealMvPowerSeries K dep}
    (hx : x ∈ M * submoduleDep p dep K 1 a) (hy : y ∈ submoduleDep p dep K 1 b) :
    x * y ∈ M * submoduleDep p dep K 1 (a + b) := by
  have := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at this
  exact mul_le_mul' le_rfl (W_mul_le a b) this

theorem mem_mul_mono {M M' W W' : Submodule K (idealMvPowerSeries K dep)} (hM : M ≤ M') (hW : W ≤ W')
    {x : idealMvPowerSeries K dep} (hx : x ∈ M * W) : x ∈ M' * W' := mul_le_mul' hM hW hx

theorem eq_zero_of_mem_neg {w : elimInr dep → ℝ} (hw : ∀ v, 0 ≤ w v) {γ : ℝ} (hγ : γ < 0)
    {P : idealMvPowerSeries K dep} (hP : P ∈ polyF w γ) : P = 0 := by
  by_contra h
  obtain ⟨s, hs⟩ := support_nonempty.2 h
  have := (mem_polyF _ _ P).1 hP s hs
  have h0 : 0 ≤ wt w s := Finsupp.sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _) (hw t)
  linarith

theorem wW_nonneg (v : elimInr dep) : 0 ≤ wW p dep 1 v := by
  unfold wW; simp only [Pi.one_apply, one_mul]; exact natDegreeBound_nonneg p _ _

theorem wt_nonneg (I : elimInr dep →₀ ℕ) : 0 ≤ wt (wW p dep 1) I :=
  Finsupp.sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _) (wW_nonneg t)

theorem monomial_mem (I : elimInr dep →₀ ℕ) (c : K) : monomial I c ∈ polyF (wW p dep 1) (wt (wW p dep 1) I) :=
  (mem_polyF _ _ _).2 fun s hs => by rw [Finset.mem_singleton.1 (support_monomial_subset hs)]

end Products

section GrpOver
variable {ι : Type} (K : Type) [Field K] (m : ℕ)

theorem grpOver_X (l : ι) :
    grpOver p (fun _ : ι => m + 1) K (X l) = X ⟨(l, 0), Nat.succ_pos m⟩ ^ p ^ m := by
  simp [grpOver, aevalIdentity_coeff]

end GrpOver

section Split
variable (K : Type) [Field K] (r m : ℕ)

/-- Move a monomial in the slot-`i₀` Witt digits to the place-carrier digits. -/
def toPlace (v : Fin 3) : elimInr (depInProof 2 (m + 1)) → elimInr (fun _ : Fin 3 => m + 1) :=
  fun w => ⟨(v, w.1.2), w.2⟩

theorem wt_toPlace (v : Fin 3) (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    wt (wW p (fun _ : Fin 3 => m + 1) 1) (Finsupp.mapDomain (toPlace m v) I) = wt (wW p (depInProof 2 (m + 1)) 1) I := by
  unfold wt
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring)]
  rfl

/-- Powers of the place carrier sitting in one slot are evaluations of the place carrier. -/
theorem single_mem_S (v : Fin 3) (k : ℕ) (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1)))
    (h1 : 1 ≤ wt (wW p (depInProof 2 (m + 1)) 1) I) (hk : wt (wW p (depInProof 2 (m + 1)) 1) I ≤ k) :
    ev K (depInProof 2 (m + 1)) (Pi.single ((![0, 1, 0] : Fin 3 → Fin 2) v) (placeCarrier p K r m v) :
        Pt p (Fin 2) (RE K r m)) (monomial I 1) ∈
      submoduleInProof_15 p K (m + 1) k (placeCarrier p K r m) := by
  classical
  set i₀ := (![0, 1, 0] : Fin 3 → Fin 2) v
  set y : Pt p (Fin 2) (RE K r m) := Pi.single i₀ (placeCarrier p K r m v)
  rcases Classical.em (∀ w ∈ I.support, w.1.1 = i₀) with hsupp | hsupp
  · set J := Finsupp.mapDomain (toPlace m v) I
    refine ⟨monomial J 1, ⟨?_, ?_⟩, ?_⟩
    · show monomial J 1 ∈ submoduleDep_3 p _ K 1 1
      rw [submoduleDep_3_def, mem_restrictSupport_iff]; intro s hs
      rw [Finset.mem_singleton.1 (support_monomial_subset hs)]
      show 1 ≤ asIdealEqP p 1 J
      rw [asIdealEqP_eq, wt_toPlace]; exact h1
    · show monomial J 1 ∈ submoduleDep p _ K 1 k
      unfold submoduleDep; rw [mem_restrictSupport_iff]; intro s hs
      rw [Finset.mem_singleton.1 (support_monomial_subset hs)]
      show asIdealEqP p 1 J ≤ k
      rw [asIdealEqP_eq, wt_toPlace]; exact hk
    · simp only [AlgHom.toLinearMap_apply, ev_def, aeval_monomial, map_one, one_mul]
      rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      refine Finset.prod_congr rfl fun w hw => ?_
      have : y w.1.1 = placeCarrier p K r m v := by rw [hsupp w hw]; exact Pi.single_eq_same _ _
      show (placeCarrier p K r m v).coeff w.1.2 ^ I w = (y w.1.1).coeff w.1.2 ^ I w
      rw [this]
  · push_neg at hsupp
    obtain ⟨w, hw, hne⟩ := hsupp
    have : ev K (depInProof 2 (m + 1)) y (monomial I 1) = 0 := by
      simp only [ev_def, aeval_monomial, map_one, one_mul]
      refine Finset.prod_eq_zero hw ?_
      have hy : y w.1.1 = 0 := Pi.single_eq_of_ne hne _
      show (y w.1.1).coeff w.1.2 ^ I w = 0
      rw [hy, WittVector.zero_coeff, zero_pow (Finsupp.mem_support_iff.1 hw)]
    rw [this]; exact zero_mem _

/-- **Taylor split** (our version of the factor-evaluation step). -/
theorem taylor_split (v : Fin 3) (e : Fin r) (N k G : ℕ) (g : ℝ) (P : idealMvPowerSeries K (depInProof 2 (m + 1)))
    (hk : (r + 2) ^ 3 * (N + 1) ≤ k) (hP : P ∈ submoduleDep p _ K 1 N)
    (h122 : P ∈ submoduleInProof_122 p K m v ((e : ℕ) + 1) g) (hG : (G : ℝ) + ((e : ℝ) + m + 2) ≤ g) :
    mvPolynomialInProof_118 p K r m P ∈
      (Submodule.span K {grpOver p _ K (X (.inr (.inr (v, e)))) ^ G} ⊔
        submoduleInProof_15 p K (m + 1) k (placeCarrier p K r m)) * submoduleDep p _ K 1 k := by
  classical
  set i₀ := (![0, 1, 0] : Fin 3 → Fin 2) v
  set y : Pt p (Fin 2) (RE K r m) := Pi.single i₀ (placeCarrier p K r m v)
  set x := Pt.map (ψ p K r m v e : _ →+* RE K r m) (sigInProof p K m v ((e : ℕ) + 1))
  have hU : grpOver p (fun _ : EncodingVar r => m + 1) K (X (.inr (.inr (v, e)))) ^ G =
      (X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ : RE K r m) ^ (p ^ m * G) := by
    rw [grpOver_X, ← pow_mul]
  rw [hU, Encoding.split p K r m v e P, ev_add_eq_sum p _ K x y P]
  refine Submodule.sum_mem _ fun I _ => ?_
  rw [mem_submoduleDep_iff] at hP
  have hD := D_mem p _ K 1 (fun _ => zero_le_one) _ P hP I
  set Q := ev K _ (sigInProof p K m v ((e : ℕ) + 1)) (D p K I P)
  have hx : ev K _ x (D p K I P) = ψ p K r m v e Q := ev_map K (ψ p K r m v e) _ _
  rw [hx]
  have hwI := wt_nonneg (p := p) I
  have hr0 : (0 : ℝ) ≤ (r : ℝ) ^ 2 + 1 := by positivity
  have he : (e : ℝ) + 2 ≤ r + 1 := by
    have h1 : (e : ℕ) + 1 ≤ r := e.2
    have h2 : ((e : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast h1
    linarith
  have hkR : ((r : ℝ) ^ 2 + 1) * ((r : ℝ) + 1) * N ≤ k := by
    have : ((r + 2) ^ 3 * (N + 1) : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [sq_nonneg (r : ℝ), (Nat.cast_nonneg N : (0 : ℝ) ≤ N), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  -- weight of `Q` and of `ψ Q`
  have hQ : Q ∈ polyF (wW p (depInProof 3 (m + 1)) 1) ((((e : ℕ) + 1 : ℕ) + 1 : ℝ) * (N - wt (wW p _ 1) I)) :=
    ev_mem K (Φ3 p K m) (fun c => C_mem_polyF _ c) 1 _ (by positivity) _
      (fun l => by simpa using sigInProof_digits p K m v ((e : ℕ) + 1) l) hD
  have hψQ := ψ_mem p K r m v e hQ
  -- weight of `ρ^I`
  have hy : ev K _ y (monomial I 1) ∈ polyF (wW p (fun _ : EncodingVar r => m + 1) 1)
      (((r : ℝ) ^ 2 + 1) * wt (wW p _ 1) I) := by
    refine ev_mem K (ΦE p K r m) (fun c => C_mem_polyF _ c) 1 _ hr0 y (fun l => ?_) (monomial_mem I 1)
    have h := placeCarrier_digits p K r m v
    by_cases hl : l = i₀
    · subst hl; simpa [y] using h
    · rw [show y l = 0 from Pi.single_eq_of_ne hl _]; exact zero_mem' _ _
  have hcast : ((((e : ℕ) + 1 : ℕ) + 1 : ℕ) : ℝ) = (e : ℝ) + 2 := by push_cast; ring
  push_cast at hQ hψQ
  by_cases hI : wt (wW p (depInProof 2 (m + 1)) 1) I < 1
  · -- divisible by `u₀^(p^m G)`
    have hvan : Q ∈ submoduleInProof_101 p K m (g - (((e : ℕ) + 1 : ℕ) + m + 1) * asIdealEqP p 1 I) := by
      have := h122
      simp only [submoduleInProof_122, Submodule.mem_iInf, Submodule.mem_comap] at this
      exact this I
    have hGs : (G : ℝ) ≤ g - (((e : ℕ) + 1 : ℕ) + m + 1) * asIdealEqP p 1 I := by
      rw [asIdealEqP_eq]; push_cast
      have : ((e : ℝ) + 1 + m + 1) * wt (wW p (depInProof 2 (m + 1)) 1) I ≤ (e : ℝ) + m + 2 := by
        have h0 : (0 : ℝ) ≤ (e : ℝ) + 1 + m + 1 := by positivity
        nlinarith
      linarith
    have hspan := ψ_mem_span p K r m v e G hGs hvan hQ
    have hprod := mul_mem_mul_W _ hspan ((mem_submoduleDep_iff _ _ _ _ _ _).2 hy)
    refine mem_mul_mono le_sup_left (W_mono ?_) hprod
    have h1 : ((e : ℝ) + 1 + 1) * (N - wt (wW p (depInProof 2 (m + 1)) 1) I) + wt (wW p _ 1) I ≤ ((r : ℝ) + 1) * N := by
      nlinarith
    nlinarith
  · push_neg at hI
    by_cases hIN : wt (wW p (depInProof 2 (m + 1)) 1) I ≤ N
    · have hNk : N ≤ k := le_trans (le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_left _ (by positivity))) hk
      have hS := single_mem_S K r m v k I hI (hIN.trans (by exact_mod_cast hNk))
      have hA : ψ p K r m v e Q ∈ submoduleDep p _ K 1 k := by
        rw [mem_submoduleDep_iff]
        refine (polyFil _ K _).mono ?_ hψQ
        have : ((e : ℝ) + 1 + 1) * (N - wt (wW p (depInProof 2 (m + 1)) 1) I) ≤ ((r : ℝ) + 1) * N := by nlinarith
        nlinarith
      rw [mul_comm (ψ p K r m v e Q)]
      exact mem_mul_mono le_sup_right le_rfl (Submodule.mul_mem_mul hS hA)
    · push_neg at hIN
      have h0 : D p K I P = 0 := eq_zero_of_mem_neg (fun v => wW_nonneg v) (by linarith) hD
      have hQ0 : Q = 0 := by simp only [Q, h0, map_zero]
      rw [hQ0, map_zero, zero_mul]; exact zero_mem _

end Split

section Stage1
variable (K : Type) [Field K] (r m : ℕ)

theorem wt_lin {σ : Type*} (w₁ w₂ : σ → ℝ) (a b : ℝ) (s : σ →₀ ℕ) :
    wt (fun v => a * w₁ v + b * w₂ v) s = a * wt w₁ s + b * wt w₂ s := by
  unfold wt; simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `118` (renaming `a, b` into the encoding variables) preserves weights. -/
theorem rename_mem (τ : EncodingVar r → ℝ) {γ : ℝ} {P : idealMvPowerSeries K (depInProof 2 (m + 1))}
    (hP : P ∈ submoduleDep p _ K (fun i => τ (.inl i)) γ) :
    mvPolynomialInProof_118 p K r m P ∈ submoduleDep p _ K τ γ := by
  rw [mem_submoduleDep_iff] at hP ⊢
  have := ev_mem K (polyFil _ K (wW p (fun _ : EncodingVar r => m + 1) τ)) (fun c => C_mem_polyF _ c) _ 1 zero_le_one
    (fun i => WE p K r m (.inl i)) (fun i => by
      simpa using aevalIdentity_digitsIn p (fun _ : EncodingVar r => m + 1) K τ (.inl i)) hP
  rw [one_mul] at this; exact this

theorem rename_mem_one {γ : ℝ} {P : idealMvPowerSeries K (depInProof 2 (m + 1))}
    (hP : P ∈ submoduleDep p _ K 1 γ) : mvPolynomialInProof_118 p K r m P ∈ submoduleDep p _ K 1 γ :=
  rename_mem K r m 1 hP

/-- The two-variable inequality behind the `τ`-weight of stage 1. -/
theorem tau_ineq {ta tb A B N D : ℝ} (hta : 0 ≤ ta ∧ ta ≤ 1 / 4) (htb : 0 ≤ tb ∧ tb ≤ 1 / 4) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : A + B ≤ N) (hA' : A ≤ N - D) (hB' : B ≤ N - D) (hDN : 2 * D ≤ N) :
    ta * A + tb * B ≤ (ta + tb) * D + (N - 2 * D) / 4 := by
  rcases le_total D A with h1 | h1 <;> rcases le_total D B with h2 | h2
  · nlinarith [mul_le_mul_of_nonneg_left h1 hta.1, mul_nonneg (sub_nonneg.2 hta.2) (sub_nonneg.2 h1),
      mul_nonneg (sub_nonneg.2 htb.2) (sub_nonneg.2 h2)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hta.2) (sub_nonneg.2 h1), mul_nonneg htb.1 (sub_nonneg.2 h2)]
  · nlinarith [mul_nonneg (sub_nonneg.2 htb.2) (sub_nonneg.2 h2), mul_nonneg hta.1 (sub_nonneg.2 h1)]
  · nlinarith [mul_nonneg hta.1 (sub_nonneg.2 h1), mul_nonneg htb.1 (sub_nonneg.2 h2)]

theorem tau_mem (D N κ : ℕ) (τ : EncodingVar r → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (hDN : 2 * D ≤ N)
    {P : idealMvPowerSeries K (depInProof 2 (m + 1))} (hN : P ∈ submoduleDep p _ K 1 N)
    (hi : ∀ i : Fin 2, P ∈ submoduleDep p _ K (valuationLtOne_2 {i}) ((N : ℝ) - D)) :
    P ∈ submoduleDep p _ K (fun i => τ (.inl i)) (stageDegreeBound D N κ τ 0) := by
  have h0 := hi 0
  have h1 := hi 1
  rw [mem_submoduleDep_iff, mem_polyF] at hN h0 h1 ⊢
  intro s hs
  have hsplit : wW p (depInProof 2 (m + 1)) (fun i => τ (.inl i)) =
      fun v => τ (.inl 0) * wW p _ (valuationLtOne_2 {0}) v + τ (.inl 1) * wW p _ (valuationLtOne_2 {1}) v := by
    funext v; unfold wW valuationLtOne_2
    rcases Fin.exists_fin_two.1 ⟨v.1.1, rfl⟩ with h | h <;> simp [h]
  have hone : wW p (depInProof 2 (m + 1)) 1 =
      fun v => 1 * wW p _ (valuationLtOne_2 {0}) v + 1 * wW p _ (valuationLtOne_2 {1}) v := by
    funext v; unfold wW valuationLtOne_2
    rcases Fin.exists_fin_two.1 ⟨v.1.1, rfl⟩ with h | h <;> simp [h]
  have hN' := hN s hs
  rw [hone, wt_lin] at hN'
  rw [hsplit, wt_lin]
  have hnn : ∀ i : Fin 2, 0 ≤ wt (wW p (depInProof 2 (m + 1)) (valuationLtOne_2 {i})) s := fun i =>
    Finsupp.sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _) (by
      unfold wW valuationLtOne_2; split_ifs <;> simp [natDegreeBound_nonneg p _ t])
  have hDN' : (2 * D : ℝ) ≤ N := by exact_mod_cast hDN
  simp only [stageDegreeBound]
  exact tau_ineq (hτ _) (hτ _) (hnn 0) (hnn 1) (by linarith) (h0 s hs) (h1 s hs) hDN'

end Stage1

section Stage1Main
variable (K : Type) [Field K] (r m : ℕ)

theorem mem_span_one_mul {ι : Type} {dep : ι → ℕ} {k : ℝ} {x : idealMvPowerSeries K dep}
    (hx : x ∈ submoduleDep p dep K 1 k) : x ∈ Submodule.span K {(1 : idealMvPowerSeries K dep)} * submoduleDep p dep K 1 k := by
  have := Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_singleton (1 : idealMvPowerSeries K dep))) hx
  rwa [one_mul] at this

/-- **Stage 1** (our version of the local-resolution step). -/
theorem stage1 (D N κ k : ℕ) (τ : EncodingVar r → ℝ) (hm : 1 ≤ m) (hDN : 2 * D ≤ N) (hk : minSize r N κ ≤ k)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (P : idealMvPowerSeries K (depInProof 2 (m + 1)))
    (hP : P ∈ submoduleInProof_171 p K r m D N) :
    mvPolynomialInProof_118 p K r m P ∈ submoduleInProof_89 p K r m D N κ k τ 1 := by
  simp only [submoduleInProof_171, Submodule.mem_inf, Submodule.mem_iInf] at hP
  obtain ⟨⟨hN, hi⟩, h122⟩ := hP
  have hk3 : (r + 2) ^ 3 * (N + 1) ≤ k := le_trans (by unfold minSize; omega) hk
  have hNk : N ≤ k := le_trans (le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_left _ (by positivity))) hk3
  have hW : mvPolynomialInProof_118 p K r m P ∈ submoduleDep p _ K 1 k :=
    W_mono (by exact_mod_cast hNk) (rename_mem_one K r m hN)
  unfold submoduleInProof_89 null
  refine Submodule.mem_sup_right ⟨⟨hW, ?_⟩, ?_⟩
  · exact rename_mem K r m τ (tau_mem K r m D N κ τ hτ hDN hN hi)
  · rw [SetLike.mem_coe, Submodule.mem_iInf]
    intro f
    rcases f with ⟨v, e⟩ | i
    · simp only [stageFactor, stageMultiplicity, map_X]
      by_cases hG : (e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) = 0
      · rw [hG, pow_zero]
        exact mem_mul_mono le_sup_left le_rfl (mem_mul_mono le_sup_left le_rfl (mem_span_one_mul K hW))
      · have hlt : 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) < (e : ℕ) * D := by omega
        have he1 : 1 ≤ (e : ℕ) := by
          rcases Nat.eq_zero_or_pos (e : ℕ) with h | h
          · rw [h, zero_mul] at hlt; omega
          · exact h
        have hr : (e : ℕ) + 1 ≤ r := e.2
        have h1 := h122 v ((e : ℕ) + 1) (by omega) hr
        have hsplit := taylor_split K r m v e N k _ _ P hk3 hN h1 (by
          rw [Nat.cast_sub hlt.le]
          push_cast
          have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
          have he' : (1 : ℝ) ≤ (e : ℕ) := by exact_mod_cast he1
          nlinarith [mul_le_mul he' hm' zero_le_one (by linarith)])
        exact mem_mul_mono le_sup_left le_rfl hsplit
    · simp only [stageFactor, stageMultiplicity, pow_zero]
      exact mem_mul_mono le_sup_left le_rfl (mem_mul_mono le_sup_left le_rfl (mem_span_one_mul K hW))

end Stage1Main

end OwnAbc.Stage1
