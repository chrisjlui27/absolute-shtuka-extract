import ExplicitCone.Imports

/-!
# The explicit half of step 3: tropical log volumes obey Hadamard's bound

Sernau's step 3 (`Gaussian.Main`, `LocalLogVolumeFamily`) needs a log volume `J` of integer matrices
with labelled columns and local log volumes `Δ_p ≤ J` at the primes such that

  `0 ≤ ∑_{p ∈ P} log p · (J - Δ_p)(v) ≤ log |det v_I|` for a maximal minor `v_I`,

which with Hadamard's inequality is the bound `≤ ∑_j log ∑_i |v j i|` of the source. Its head says
what this is "without the profiles": `J` is the maximum of `∑_{i ∈ I} βᵢ` over the nonzero maximal
minors `v_I`, and `Δ_p` that of `∑_{i ∈ I} βᵢ - ord_p (det v_I)`.

This file proves that this tropical (valuated-matroid) pair is an explicit solution of the bound,
for integer matrices over `ℚ`, and that the bound survives averaging over any finite family of
label vectors. So labels drawn from any explicit random source give an explicit pair as well; the
bound is not where the construction of the cone needs choice. What fails for explicit random labels
is invariance under local permutations (see the memo, §4).

Minors are indexed by injections `f : Fin r → κ`, the ordered choices of `r` columns.
-/

open Finset

namespace ExplicitCone

variable {r : ℕ} {κ : Type} [Fintype κ]

/-- The maximal minor of `v` on the columns `f`. -/
def minor (v : Matrix (Fin r) κ ℤ) (f : Fin r ↪ κ) : ℤ := (v.submatrix id f).det

/-- The column choices with a nonzero minor (the bases of the column matroid). -/
noncomputable def bases (v : Matrix (Fin r) κ ℤ) : Finset (Fin r ↪ κ) :=
  Finset.univ.filter fun f => minor v f ≠ 0

/-- Label weight of a column choice. -/
def labelSum (β : κ → ℝ) (f : Fin r ↪ κ) : ℝ := ∑ i, β (f i)

/-- The tropical global log volume: `J(v, β) = max_{f basis} ∑ β (f i)`. -/
noncomputable def tropJ (v : Matrix (Fin r) κ ℤ) (hv : (bases v).Nonempty) (β : κ → ℝ) : ℝ :=
  (bases v).sup' hv (labelSum β)

/-- The tropical local log volume at `p`: `Δ_p(v, β) = max_{f basis} (∑ β (f i) - ord_p det v_f)`. -/
noncomputable def tropΔ (p : ℕ) (v : Matrix (Fin r) κ ℤ) (hv : (bases v).Nonempty) (β : κ → ℝ) :
    ℝ :=
  (bases v).sup' hv fun f => labelSum β f - (padicValInt p (minor v f) : ℝ)

theorem tropΔ_le_tropJ (p : ℕ) (v : Matrix (Fin r) κ ℤ) (hv : (bases v).Nonempty) (β : κ → ℝ) :
    tropΔ p v hv β ≤ tropJ v hv β := by
  refine Finset.sup'_le _ _ fun f hf => ?_
  have h1 : labelSum β f ≤ tropJ v hv β := Finset.le_sup' (labelSum β) hf
  have h2 : (0 : ℝ) ≤ padicValInt p (minor v f) := Nat.cast_nonneg _
  linarith

/-- A basis attaining `J`. -/
theorem exists_argmax (v : Matrix (Fin r) κ ℤ) (hv : (bases v).Nonempty) (β : κ → ℝ) :
    ∃ f ∈ bases v, tropJ v hv β = labelSum β f := by
  obtain ⟨f, hf, h⟩ := Finset.exists_mem_eq_sup' hv (labelSum β)
  exact ⟨f, hf, h⟩

/-- At a basis `f` attaining `J`, the local loss is at most the order of the minor. -/
theorem loss_le_ord (p : ℕ) (v : Matrix (Fin r) κ ℤ) (hv : (bases v).Nonempty) (β : κ → ℝ)
    {f : Fin r ↪ κ} (hf : f ∈ bases v) (hJ : tropJ v hv β = labelSum β f) :
    tropJ v hv β - tropΔ p v hv β ≤ padicValInt p (minor v f) := by
  have : labelSum β f - (padicValInt p (minor v f) : ℝ) ≤ tropΔ p v hv β :=
    Finset.le_sup' (fun f => labelSum β f - (padicValInt p (minor v f) : ℝ)) hf
  linarith

/-- **The product formula for ℤ, one-sided:** `∑_{p ∈ P} ord_p n · log p ≤ log |n|` for `n ≠ 0`
and any finite set `P` of primes. -/
theorem sum_padicValInt_mul_log_le {n : ℤ} (hn : n ≠ 0) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ P, (padicValInt p n : ℝ) * Real.log p ≤ Real.log |(n : ℝ)| := by
  set N := n.natAbs with hNdef
  have hN : N ≠ 0 := Int.natAbs_ne_zero.2 hn
  set f : ℕ → ℝ := fun p => (N.factorization p : ℝ) * Real.log p with hf
  -- `log |n| = ∑_{p ∈ primeFactors} (factorization p) log p`.
  have key : Real.log |(n : ℝ)| = ∑ p ∈ N.primeFactors, f p := by
    have h1 : |(n : ℝ)| = ((N : ℕ) : ℝ) := by
      rw [hNdef, Nat.cast_natAbs, Int.cast_abs]
    have h2 : (N : ℝ) = ∏ p ∈ N.primeFactors, ((p : ℝ) ^ N.factorization p) := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN]
      rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
      simp [Nat.cast_pow]
    rw [h1, h2, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Real.log_pow]
    · intro p hp
      have : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_mem_primeFactors hp
      positivity
  rw [key]
  have hterm : ∀ p ∈ P, (padicValInt p n : ℝ) * Real.log p = f p := by
    intro p hp
    have : Fact p.Prime := ⟨hP p hp⟩
    simp only [hf, padicValInt, hNdef, Nat.factorization_def _ (hP p hp)]
  rw [Finset.sum_congr rfl hterm]
  have hnonneg : ∀ p ∈ N.primeFactors, 0 ≤ f p := by
    intro p hp
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    have : 0 ≤ Real.log p := Real.log_nonneg h1
    simp only [hf]
    positivity
  calc ∑ p ∈ P, f p = ∑ p ∈ P ∩ N.primeFactors, f p := by
        refine (Finset.sum_subset Finset.inter_subset_left fun p hpP hpn => ?_).symm
        have hnot : p ∉ N.primeFactors := fun h => hpn (Finset.mem_inter.2 ⟨hpP, h⟩)
        have : N.factorization p = 0 := by
          rw [← Nat.support_factorization] at hnot
          exact Finsupp.notMem_support_iff.1 hnot
        simp [hf, this]
    _ ≤ ∑ p ∈ N.primeFactors, f p :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun p hp _ => hnonneg p hp

/-- **Hadamard's bound for the tropical pair.** For every finite set `P` of primes there is a basis
`f` (one attaining `J`, independent of `P`) with
`0 ≤ ∑_{p ∈ P} log p · (J - Δ_p) ≤ log |det v_f|`. -/
theorem tropical_product_formula (v : Matrix (Fin r) κ ℤ) (hv : (bases v).Nonempty) (β : κ → ℝ) :
    ∃ f ∈ bases v, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      0 ≤ ∑ p ∈ P, Real.log p * (tropJ v hv β - tropΔ p v hv β) ∧
      ∑ p ∈ P, Real.log p * (tropJ v hv β - tropΔ p v hv β) ≤
        Real.log |((minor v f : ℤ) : ℝ)| := by
  obtain ⟨f, hf, hJ⟩ := exists_argmax v hv β
  refine ⟨f, hf, fun P hP => ⟨?_, ?_⟩⟩
  · refine Finset.sum_nonneg fun p hp => ?_
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).one_le
    have := tropΔ_le_tropJ p v hv β
    have : 0 ≤ Real.log p := Real.log_nonneg h1
    nlinarith
  · have hne : minor v f ≠ 0 := (Finset.mem_filter.1 hf).2
    calc ∑ p ∈ P, Real.log p * (tropJ v hv β - tropΔ p v hv β)
        ≤ ∑ p ∈ P, (padicValInt p (minor v f) : ℝ) * Real.log p := by
          refine Finset.sum_le_sum fun p hp => ?_
          have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).one_le
          have hl : 0 ≤ Real.log p := Real.log_nonneg h1
          have := loss_le_ord p v hv β hf hJ
          nlinarith
      _ ≤ _ := sum_padicValInt_mul_log_le hne P hP

/-- **Random labels.** Average the pair over any finite family of label vectors `β ω` with
probability weights `w ω`. The averaged pair `E J`, `E Δ_p` still satisfies
`0 ≤ ∑ log p · (E J - E Δ_p) ≤ max_f log |det v_f|`. So any explicit random labelling, Gaussian
or not, gives an explicit solution of Hadamard's bound. -/
theorem averaged_product_formula {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) (v : Matrix (Fin r) κ ℤ) (hv : (bases v).Nonempty) (β : Ω → κ → ℝ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    0 ≤ ∑ p ∈ P, Real.log p *
        ((∑ ω, w ω * tropJ v hv (β ω)) - ∑ ω, w ω * tropΔ p v hv (β ω)) ∧
    ∑ p ∈ P, Real.log p *
        ((∑ ω, w ω * tropJ v hv (β ω)) - ∑ ω, w ω * tropΔ p v hv (β ω)) ≤
      (bases v).sup' hv fun f => Real.log |((minor v f : ℤ) : ℝ)| := by
  -- Rewrite the left side as the average of the pointwise losses.
  have swap : ∑ p ∈ P, Real.log p *
      ((∑ ω, w ω * tropJ v hv (β ω)) - ∑ ω, w ω * tropΔ p v hv (β ω)) =
      ∑ ω, w ω * ∑ p ∈ P, Real.log p * (tropJ v hv (β ω) - tropΔ p v hv (β ω)) := by
    simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← mul_sub]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun p _ => by ring
  rw [swap]
  constructor
  · refine Finset.sum_nonneg fun ω _ => mul_nonneg (hw ω) ?_
    obtain ⟨f, _, h⟩ := tropical_product_formula v hv (β ω)
    exact (h P hP).1
  · calc ∑ ω, w ω * ∑ p ∈ P, Real.log p * (tropJ v hv (β ω) - tropΔ p v hv (β ω))
        ≤ ∑ ω, w ω * (bases v).sup' hv (fun f => Real.log |((minor v f : ℤ) : ℝ)|) := by
          refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hw ω)
          obtain ⟨f, hf, h⟩ := tropical_product_formula v hv (β ω)
          exact (h P hP).2.trans (Finset.le_sup' (fun f => Real.log |((minor v f : ℤ) : ℝ)|) hf)
      _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]

end ExplicitCone
