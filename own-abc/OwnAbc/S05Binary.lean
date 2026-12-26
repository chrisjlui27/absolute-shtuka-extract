import Mathlib

/-!
# Step 5b, part 3: a lemma on binary forms

Status: **ours** (Mathlib only).

Let `F, h` be binary forms of degrees `d, δ`, with every monomial of `F` divisible by `X₁^a`, and let `ν ≤ a` be the
least `X₁`-exponent occurring in `h`. If `M + δ ≤ d + ν + 1`, then `F ∈ h · Hom_{d-δ} + X₁^M · Hom_{d-M}`.

Proof: triangularity. Clear the monomials `X₀^(d-j) X₁^j` of `F` one at a time, `j = a, …, M-1`, by subtracting
`h · X₀^(d-δ-(j-ν)) X₁^(j-ν)` (whose lowest `X₁`-term is a nonzero multiple of `X₀^(d-j) X₁^j`); what remains is
divisible by `X₁^M`.
-/

noncomputable section

namespace OwnAbc.Binary
open MvPolynomial

variable {K : Type*} [Field K]

/-- The target space `h · Hom_{d-δ} + X₁^M · Hom_{d-M}`. -/
def T (h : MvPolynomial (Fin 2) K) (d δ M : ℕ) : Submodule K (MvPolynomial (Fin 2) K) :=
  (homogeneousSubmodule (Fin 2) K (d - δ)).map (LinearMap.mulLeft K h) ⊔
    (homogeneousSubmodule (Fin 2) K (d - M)).map (LinearMap.mulLeft K (X 1 ^ M))

theorem deg_two (s : Fin 2 →₀ ℕ) : s.degree = s 0 + s 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem sum_eq_of_mem {φ : MvPolynomial (Fin 2) K} {n : ℕ} (hφ : φ.IsHomogeneous n) {s : Fin 2 →₀ ℕ}
    (hs : s ∈ φ.support) : s 0 + s 1 = n := by
  rw [← deg_two]
  by_contra h
  exact (mem_support_iff.1 hs) (hφ.coeff_eq_zero h)

theorem ext_two {s t : Fin 2 →₀ ℕ} (h0 : s 0 = t 0) (h1 : s 1 = t 1) : s = t := by
  ext i; fin_cases i <;> assumption

/-- The base case: every monomial divisible by `X₁^M`. -/
theorem base {F : MvPolynomial (Fin 2) K} {d M : ℕ} (hF : F.IsHomogeneous d) (hM : ∀ s ∈ F.support, M ≤ s 1) :
    ∃ B : MvPolynomial (Fin 2) K, B.IsHomogeneous (d - M) ∧ F = X 1 ^ M * B := by
  classical
  refine ⟨∑ s ∈ F.support, monomial (s - Finsupp.single 1 M) (F.coeff s), ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun s hs => isHomogeneous_monomial _ ?_
    rw [deg_two]
    have := sum_eq_of_mem hF hs
    have h1 := hM s hs
    simp only [Finsupp.tsub_apply, Finsupp.single_apply]
    simp; omega
  · rw [Finset.mul_sum]
    conv_lhs => rw [F.as_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (hM s hs))]

theorem binary_split {F h : MvPolynomial (Fin 2) K} {d δ a M : ℕ} (hF : F.IsHomogeneous d)
    (hFa : ∀ s ∈ F.support, a ≤ s 1) (hh : h.IsHomogeneous δ) (s₀ : Fin 2 →₀ ℕ) (hs₀ : s₀ ∈ h.support)
    (hmin : ∀ s ∈ h.support, s₀ 1 ≤ s 1) (ha : s₀ 1 ≤ a) (hδd : δ ≤ d) (hMd : M ≤ d)
    (hM : M + δ ≤ d + s₀ 1 + 1) : F ∈ T h d δ M := by
  classical
  set ν := s₀ 1
  have hs₀sum := sum_eq_of_mem hh hs₀
  have hc₀ : h.coeff s₀ ≠ 0 := mem_support_iff.1 hs₀
  suffices key : ∀ n, ∀ F : MvPolynomial (Fin 2) K, F.IsHomogeneous d → (∀ s ∈ F.support, a ≤ s 1 ∧ M - n ≤ s 1) →
      F ∈ T h d δ M by
    exact key M F hF fun s hs => ⟨hFa s hs, by omega⟩
  intro n
  induction n with
  | zero =>
    intro F hF hs
    obtain ⟨B, hB, rfl⟩ := base hF fun s h' => by simpa using (hs s h').2
    exact Submodule.mem_sup_right ⟨B, hB, rfl⟩
  | succ n ih =>
    intro F hF hs
    by_cases hcase : M - n ≤ a
    · exact ih F hF fun s h' => ⟨(hs s h').1, le_trans hcase (hs s h').1⟩
    push_neg at hcase
    set j := M - n - 1 with hj
    have hjM : j + 1 = M - n := by omega
    have hνj : ν ≤ j := by omega
    set t : Fin 2 →₀ ℕ := Finsupp.single 0 (d - δ - (j - ν)) + Finsupp.single 1 (j - ν)
    set sj : Fin 2 →₀ ℕ := Finsupp.single 0 (d - j) + Finsupp.single 1 j
    set c := F.coeff sj
    set G := h * monomial t (c / h.coeff s₀)
    have ht0 : t 0 = d - δ - (j - ν) := by simp [t]
    have ht1 : t 1 = j - ν := by simp [t]
    have hdegt : t.degree = d - δ := by rw [deg_two, ht0, ht1]; omega
    have hG : G ∈ T h d δ M := Submodule.mem_sup_left ⟨_, isHomogeneous_monomial _ hdegt, rfl⟩
    have hGhom : G.IsHomogeneous d := by
      have := hh.mul (isHomogeneous_monomial (c / h.coeff s₀) hdegt)
      rwa [show δ + (d - δ) = d by omega] at this
    have hcoeffG : ∀ s, G.coeff s ≠ 0 → t ≤ s ∧ j ≤ s 1 := by
      intro s hs
      rw [coeff_mul_monomial'] at hs
      split_ifs at hs with hts
      · refine ⟨hts, ?_⟩
        have h1 := hmin (s - t) (mem_support_iff.2 (left_ne_zero_of_mul hs))
        have := hts 1
        simp only [Finsupp.tsub_apply] at h1
        omega
      · exact absurd rfl hs
    have hsj : G.coeff sj = c := by
      have htsj : t ≤ sj := by
        intro i; fin_cases i
        · simp [t, sj]; omega
        · simp [t, sj]
      have hdiff : sj - t = s₀ := ext_two (by simp [t, sj]; omega) (by simp [t, sj]; omega)
      rw [coeff_mul_monomial', if_pos htsj, hdiff]
      field_simp
    have hF' : (F - G).IsHomogeneous d := hF.sub hGhom
    have hrest : F - G ∈ T h d δ M := by
      refine ih (F - G) hF' fun s hs' => ?_
      have hs'' := mem_support_iff.1 hs'
      rw [coeff_sub] at hs''
      have hsum := sum_eq_of_mem hF' hs'
      have hj1 : j ≤ s 1 ∧ a ≤ s 1 := by
        by_cases hFs : F.coeff s = 0
        · rw [hFs, zero_sub, neg_ne_zero] at hs''
          have := (hcoeffG s hs'').2
          exact ⟨this, by omega⟩
        · have := hs s (mem_support_iff.2 hFs)
          exact ⟨by omega, this.1⟩
      refine ⟨hj1.2, ?_⟩
      by_contra hlt
      have hs1 : s 1 = j := by omega
      have hseq : s = sj := ext_two (by simp [sj]; omega) (by simp [sj, hs1])
      rw [hseq, hsj, sub_self] at hs''
      exact hs'' rfl
    have := add_mem hrest hG
    rwa [sub_add_cancel] at this

theorem le_of_mem_support_X_pow_mul {a : ℕ} {G : MvPolynomial (Fin 2) K} {s : Fin 2 →₀ ℕ}
    (hs : s ∈ (X 1 ^ a * G).support) : a ≤ s 1 := by
  classical
  have := mem_support_iff.1 hs
  rw [X_pow_eq_monomial, coeff_monomial_mul'] at this
  split_ifs at this with h
  · simpa using h 1
  · exact absurd rfl this

/-- The split for `ℓ = X₁`, with the least `X₁`-exponent of `h` found automatically. -/
theorem split_X1 {F h : MvPolynomial (Fin 2) K} {d δ a M : ℕ} (hF : F.IsHomogeneous d)
    (hFa : ∀ s ∈ F.support, a ≤ s 1) (hh : h.IsHomogeneous δ) (h0 : h ≠ 0) (hδa : δ ≤ a) (hδd : δ ≤ d)
    (hMd : M ≤ d) (hM : M + δ ≤ d + 1) :
    ∃ A B : MvPolynomial (Fin 2) K, A.IsHomogeneous (d - δ) ∧ B.IsHomogeneous (d - M) ∧ F = h * A + X 1 ^ M * B := by
  obtain ⟨s₀, hs₀, hmin⟩ := Finset.exists_min_image h.support (fun s => s 1) (support_nonempty.2 h0)
  have hsum := sum_eq_of_mem hh hs₀
  have hmem := binary_split hF hFa hh s₀ hs₀ hmin (by omega) hδd hMd (by omega)
  obtain ⟨y, ⟨A, hA, rfl⟩, z, ⟨B, hB, rfl⟩, hyz⟩ := Submodule.mem_sup.1 hmem
  exact ⟨A, B, hA, hB, hyz.symm⟩

/-- The certificate form `(X₁ (X₀ + X₁))^(2κ+1)`. -/
abbrev cert (κ : ℕ) : MvPolynomial (Fin 2) K := (X 1 * (X 0 + X 1)) ^ (2 * κ + 1)

theorem cert_hom (κ : ℕ) : (cert (K := K) κ).IsHomogeneous (4 * κ + 2) := by
  have h1 : (X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) K).IsHomogeneous 2 :=
    (isHomogeneous_X K 1).mul ((isHomogeneous_X K 0).add (isHomogeneous_X K 1))
  have := h1.pow (2 * κ + 1)
  rwa [show 2 * (2 * κ + 1) = 4 * κ + 2 by ring] at this

/-- **Certificate split.** For `ℓ ∈ {X₁, X₀ + X₁}` and `h ≠ 0` homogeneous of degree `δ ≤ κ`:
`(X₁(X₀+X₁))^(2κ+1) = h · A + ℓ^(3κ+2) · B` with `A, B` homogeneous of degrees `4κ+2-δ`, `κ`. -/
theorem cert_split (κ δ : ℕ) {h : MvPolynomial (Fin 2) K} (hh : h.IsHomogeneous δ) (h0 : h ≠ 0) (hδ : δ ≤ κ)
    (i : Fin 2) : ∃ A B : MvPolynomial (Fin 2) K, A.IsHomogeneous (4 * κ + 2 - δ) ∧
      B.IsHomogeneous (4 * κ + 2 - (3 * κ + 2)) ∧
      cert κ = h * A + (![X 1, X 0 + X 1] : Fin 2 → MvPolynomial (Fin 2) K) i ^ (3 * κ + 2) * B := by
  have hd : cert (K := K) κ = X 1 ^ (2 * κ + 1) * (X 0 + X 1) ^ (2 * κ + 1) := by rw [cert, mul_pow]
  fin_cases i
  · obtain ⟨A, B, hA, hB, hAB⟩ := split_X1 (cert_hom κ) (fun s hs => le_of_mem_support_X_pow_mul (by rwa [hd] at hs))
      hh h0 (a := 2 * κ + 1) (M := 3 * κ + 2) (by omega) (by omega) (by omega) (by omega)
    exact ⟨A, B, hA, hB, by simpa using hAB⟩
  · -- change coordinates `X₁ ↦ X₁ - X₀`
    let φ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := aeval ![X 0, X 1 - X 0]
    let ψ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := aeval ![X 0, X 0 + X 1]
    have hψφ : ψ.comp φ = AlgHom.id K _ := by
      apply algHom_ext; intro j; fin_cases j <;> simp [φ, ψ]
    have hφψ : φ.comp ψ = AlgHom.id K _ := by
      apply algHom_ext; intro j; fin_cases j <;> simp [φ, ψ]
    have hlin : ∀ j, ((![X 0, X 1 - X 0] : Fin 2 → MvPolynomial (Fin 2) K) j).IsHomogeneous 1 := by
      intro j; fin_cases j
      · exact isHomogeneous_X K 0
      · exact (isHomogeneous_X K 1).sub (isHomogeneous_X K 0)
    have hlin' : ∀ j, ((![X 0, X 0 + X 1] : Fin 2 → MvPolynomial (Fin 2) K) j).IsHomogeneous 1 := by
      intro j; fin_cases j
      · exact isHomogeneous_X K 0
      · exact (isHomogeneous_X K 0).add (isHomogeneous_X K 1)
    have hφF : φ (cert κ) = X 1 ^ (2 * κ + 1) * (X 1 - X 0) ^ (2 * κ + 1) := by
      simp [φ, cert, mul_pow, mul_comm]
    have hφFhom : (φ (cert κ)).IsHomogeneous (4 * κ + 2) := by
      have := (cert_hom (K := K) κ).aeval _ hlin; rwa [one_mul] at this
    have hφh : (φ h).IsHomogeneous δ := by have := hh.aeval _ hlin; rwa [one_mul] at this
    have hφh0 : φ h ≠ 0 := fun hz => h0 (by
      have := congrArg ψ hz; rw [map_zero] at this
      rw [← this]; exact (congrArg (fun f => f h) hψφ).symm)
    obtain ⟨A, B, hA, hB, hAB⟩ := split_X1 hφFhom (fun s hs => le_of_mem_support_X_pow_mul (by rwa [hφF] at hs))
      hφh hφh0 (a := 2 * κ + 1) (M := 3 * κ + 2) (by omega) (by omega) (by omega) (by omega)
    refine ⟨ψ A, ψ B, by have := hA.aeval _ hlin'; rwa [one_mul] at this,
      by have := hB.aeval _ hlin'; rwa [one_mul] at this, ?_⟩
    have := congrArg ψ hAB
    rw [show ψ (φ (cert κ)) = cert κ from congrArg (fun f => f (cert κ)) hψφ, map_add, map_mul, map_mul,
      show ψ (φ h) = h from congrArg (fun f => f h) hψφ, map_pow] at this
    simpa [ψ] using this

end OwnAbc.Binary
