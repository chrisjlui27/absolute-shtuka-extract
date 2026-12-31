import OwnAbc.S09RerCoarse

/-!
# Step 9, rerouting part 10: truncation

Status: **ours** (Mathlib + release *definitions*). Memo §11 ("Truncation").

Expand every cell's `D^k E^{⊗k}` first by the number `s` of letters `0` (`Ysig`), then by key (`cellSum`). For
`A ≥ 1`:
* *high* (`Σ s ≥ A`): the contraction is `D^{k g²} 2^A` times an integer (`hi_div`);
* *bad* (`Σ s < A ≤ Σ τ`): `λ^A · Σ |contraction| ≤ (Σ_ℓ λ^{[ℓ = 1]} mass ℓ)^{k g²}` for any `λ ≥ 1` (`bad_le`);
* *good* (`Σ s < A`, `Σ τ < A`): a sum of grid contractions of key networks (`decomp`).
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Rer
open Finset

namespace RData
variable {u : ℕ} (d : RData u) {k g : ℕ}

/-- Number of letters `a` in a word. -/
def cnt (a : Fin (d.J + 2)) (ω : Fin k → Fin (d.J + 2)) : ℕ := (univ.filter fun t => ω t = a).card

/-- The words with `s` letters `0`. -/
def Ysig (s : ℕ) (w : Fin 4 → Fin k → Fin (2 ^ u)) : ℤ :=
  ∑ ω ∈ univ.filter (fun ω : Fin k → Fin (d.J + 2) => d.cnt 0 ω = s), ∏ t, d.letF (ω t) (fun l => w l t)

/-- The words of one key. -/
def cellSum (K : ℕ × ℕ × (Fin 4 → ℕ)) (w : Fin 4 → Fin k → Fin (2 ^ u)) : ℤ :=
  ∑ ω ∈ univ.filter (fun ω : Fin k → Fin (d.J + 2) => d.key ω = K), ∏ t, d.letF (ω t) (fun l => w l t)

/-- All keys. -/
def keys (k : ℕ) : Finset (ℕ × ℕ × (Fin 4 → ℕ)) := univ.image (d.key (k := k))

/-- The keys with `s` letters `0`. -/
def keysS (k s : ℕ) : Finset (ℕ × ℕ × (Fin 4 → ℕ)) := (d.keys k).filter fun K => K.1 = s

theorem full_eq (w : Fin 4 → Fin k → Fin (2 ^ u)) :
    ∑ ω : Fin k → Fin (d.J + 2), ∏ t, d.letF (ω t) (fun l => w l t) = ∑ s ∈ range (k + 1), d.Ysig s w := by
  unfold Ysig
  rw [Finset.sum_fiberwise_of_maps_to (g := d.cnt 0) (fun ω _ => by
    simp only [mem_range]; exact Nat.lt_succ_of_le ((card_le_univ _).trans (by simp)))]

theorem Ysig_eq (s : ℕ) (w : Fin 4 → Fin k → Fin (2 ^ u)) :
    d.Ysig s w = ∑ K ∈ d.keysS k s, d.cellSum K w := by
  unfold Ysig cellSum keysS keys
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun ω : Fin k → Fin (d.J + 2) => d.cnt 0 ω = s))
    (t := (univ.image (d.key (k := k))).filter fun K => K.1 = s) (g := d.key) (fun ω hω => by
      simp only [mem_filter, mem_univ, true_and] at hω
      simp only [mem_filter, mem_image, mem_univ, true_and]
      exact ⟨⟨ω, rfl⟩, hω⟩)]
  refine sum_congr rfl fun K hK => ?_
  simp only [mem_filter, mem_image, mem_univ, true_and] at hK
  rw [Finset.filter_filter]
  refine Finset.sum_congr (Finset.filter_congr fun ω _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩) fun _ _ => rfl
  rw [← hK.2, ← h]; rfl

/-- **Decomposition.** -/
theorem decomp (A : ℕ) (bd₀ bd₁ : Bool × Fin g → (Fin k → Fin (2 ^ u))) :
    GC (fun _ (w : Fin 4 → Fin k → Fin (2 ^ u)) => ∑ ω : Fin k → Fin (d.J + 2), ∏ t, d.letF (ω t) (fun l => w l t))
      bd₀ bd₁ =
      (∑ sv ∈ (Fintype.piFinset fun _ : Fin g × Fin g => range (k + 1)).filter (fun sv => A ≤ ∑ c, sv c),
        GC (fun c => d.Ysig (sv c)) bd₀ bd₁) +
      (∑ sv ∈ (Fintype.piFinset fun _ : Fin g × Fin g => range (k + 1)).filter (fun sv => ∑ c, sv c < A),
        ∑ Kv ∈ (Fintype.piFinset fun c => d.keysS k (sv c)).filter (fun Kv => A ≤ ∑ c, (Kv c).2.1),
          GC (fun c => d.cellSum (Kv c)) bd₀ bd₁) +
      (∑ sv ∈ (Fintype.piFinset fun _ : Fin g × Fin g => range (k + 1)).filter (fun sv => ∑ c, sv c < A),
        ∑ Kv ∈ (Fintype.piFinset fun c => d.keysS k (sv c)).filter (fun Kv => ∑ c, (Kv c).2.1 < A),
          GC (fun c => d.cellSum (Kv c)) bd₀ bd₁) := by
  simp only [d.full_eq]
  rw [GC_sum (fun _ => range (k + 1)) (fun _ s w => d.Ysig s w)]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun sv => A ≤ ∑ c, sv c), add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr (Finset.filter_congr fun _ _ => not_le) fun sv _ => ?_
  simp only [d.Ysig_eq]
  rw [GC_sum (fun c => d.keysS k (sv c)) (fun _ K w => d.cellSum K w)]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun Kv => A ≤ ∑ c, (Kv c).2.1)]
  congr 1
  exact Finset.sum_congr (Finset.filter_congr fun _ _ => not_le) fun _ _ => rfl

/-- **The high part** is `D^{k g²} 2^A` times an integer. -/
theorem hi_div (A : ℕ) (bd₀ bd₁ : Bool × Fin g → (Fin k → Fin (2 ^ u))) :
    ∃ I : ℤ, (∑ sv ∈ (Fintype.piFinset fun _ : Fin g × Fin g => range (k + 1)).filter (fun sv => A ≤ ∑ c, sv c),
        GC (fun c => d.Ysig (sv c)) bd₀ bd₁) = (d.D : ℤ) ^ (k * (g * g)) * 2 ^ A * I := by
  choose I hI using fun s : ℕ => d.div_sigma (k := k) s
  refine ⟨∑ sv ∈ (Fintype.piFinset fun _ : Fin g × Fin g => range (k + 1)).filter (fun sv => A ≤ ∑ c, sv c),
    2 ^ (∑ c, sv c - A) * GC (fun c => I (sv c)) bd₀ bd₁, ?_⟩
  rw [Finset.mul_sum]
  refine sum_congr rfl fun sv hsv => ?_
  have hA : A ≤ ∑ c, sv c := (mem_filter.1 hsv).2
  have : (fun c => d.Ysig (sv c)) = fun c w => ((d.D : ℤ) ^ k * 2 ^ sv c) * I (sv c) w := by
    funext c w; exact hI (sv c) w
  rw [this, GC_smul, prod_mul_distrib, prod_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum, ← pow_mul]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hA
  rw [hm, Nat.add_sub_cancel_left, pow_add]
  ring

/-- Mass of a key's words. -/
theorem mass_cellSum (K : ℕ × ℕ × (Fin 4 → ℕ)) :
    ∑ w : Fin 4 → Fin k → Fin (2 ^ u), |d.cellSum K w| ≤
      ∑ ω ∈ univ.filter (fun ω : Fin k → Fin (d.J + 2) => d.key ω = K), ∏ t, mass (d.letF (ω t)) := by
  calc ∑ w : Fin 4 → Fin k → Fin (2 ^ u), |d.cellSum K w|
      ≤ ∑ w : Fin 4 → Fin k → Fin (2 ^ u), ∑ ω ∈ univ.filter (fun ω : Fin k → Fin (d.J + 2) => d.key ω = K),
          |∏ t, d.letF (ω t) (fun l => w l t)| := sum_le_sum fun w _ => abs_sum_le_sum_abs _ _
    _ = _ := by
        rw [Finset.sum_comm]
        exact sum_congr rfl fun ω _ => mass_word _

theorem mass_nonneg (f : (Fin 4 → Fin (2 ^ u)) → ℤ) : 0 ≤ mass f := sum_nonneg fun _ _ => abs_nonneg _

set_option maxHeartbeats 1000000 in
/-- **The bad part.** -/
theorem bad_le (A lam : ℕ) (hlam : 1 ≤ lam) (hg : 1 ≤ g) (bd₀ bd₁ : Bool × Fin g → (Fin k → Fin (2 ^ u))) :
    (lam : ℤ) ^ A * ∑ sv ∈ (Fintype.piFinset fun _ : Fin g × Fin g => range (k + 1)).filter (fun sv => ∑ c, sv c < A),
        ∑ Kv ∈ (Fintype.piFinset fun c => d.keysS k (sv c)).filter (fun Kv => A ≤ ∑ c, (Kv c).2.1),
          |GC (fun c => d.cellSum (Kv c)) bd₀ bd₁| ≤
      (∑ ℓ : Fin (d.J + 2), (if ℓ = 1 then (lam : ℤ) else 1) * mass (d.letF ℓ)) ^ (k * (g * g)) := by
  have hlam0 : (0 : ℤ) ≤ lam := by positivity
  -- per key weight
  set Fk : (ℕ × ℕ × (Fin 4 → ℕ)) → ℤ := fun K => (lam : ℤ) ^ K.2.1 *
    ∑ w : Fin 4 → Fin k → Fin (2 ^ u), |d.cellSum K w| with hFk
  have hFk0 : ∀ K, 0 ≤ Fk K := fun K => mul_nonneg (pow_nonneg hlam0 _) (sum_nonneg fun _ _ => abs_nonneg _)
  have step1 : ∀ sv : Fin g × Fin g → ℕ, ∀ Kv ∈ (Fintype.piFinset fun c => d.keysS k (sv c)).filter (fun Kv => A ≤ ∑ c, (Kv c).2.1),
      (lam : ℤ) ^ A * |GC (fun c => d.cellSum (Kv c)) bd₀ bd₁| ≤ ∏ c, Fk (Kv c) := by
    intro sv Kv hKv
    have hA : A ≤ ∑ c, (Kv c).2.1 := (mem_filter.1 hKv).2
    calc (lam : ℤ) ^ A * |GC (fun c => d.cellSum (Kv c)) bd₀ bd₁|
        ≤ (lam : ℤ) ^ (∑ c, (Kv c).2.1) * ∏ c, ∑ w, |d.cellSum (Kv c) w| :=
          mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast hlam) hA) (abs_GC_le hg _ _ _) (abs_nonneg _)
            (pow_nonneg hlam0 _)
      _ = ∏ c, Fk (Kv c) := by
          rw [← Finset.prod_pow_eq_pow_sum, ← prod_mul_distrib]
  clear_value Fk
  calc (lam : ℤ) ^ A * ∑ sv ∈ (Fintype.piFinset fun _ : Fin g × Fin g => range (k + 1)).filter
          (fun sv => ∑ c, sv c < A),
        ∑ Kv ∈ (Fintype.piFinset fun c => d.keysS k (sv c)).filter (fun Kv => A ≤ ∑ c, (Kv c).2.1),
          |GC (fun c => d.cellSum (Kv c)) bd₀ bd₁|
      = ∑ sv ∈ (Fintype.piFinset fun _ : Fin g × Fin g => range (k + 1)).filter (fun sv => ∑ c, sv c < A),
          ∑ Kv ∈ (Fintype.piFinset fun c => d.keysS k (sv c)).filter (fun Kv => A ≤ ∑ c, (Kv c).2.1),
            (lam : ℤ) ^ A * |GC (fun c => d.cellSum (Kv c)) bd₀ bd₁| := by simp only [Finset.mul_sum]
    _ ≤ ∑ sv ∈ (Fintype.piFinset fun _ : Fin g × Fin g => range (k + 1)).filter (fun sv => ∑ c, sv c < A),
          ∑ Kv ∈ (Fintype.piFinset fun c => d.keysS k (sv c)).filter (fun Kv => A ≤ ∑ c, (Kv c).2.1),
            ∏ c, Fk (Kv c) := sum_le_sum fun sv _ => sum_le_sum fun Kv hKv => step1 sv Kv hKv
    _ ≤ ∑ sv ∈ (Fintype.piFinset fun _ : Fin g × Fin g => range (k + 1)).filter (fun sv => ∑ c, sv c < A),
          ∑ Kv ∈ Fintype.piFinset fun c => d.keysS k (sv c), ∏ c, Fk (Kv c) :=
        sum_le_sum fun sv _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ => prod_nonneg fun _ _ => hFk0 _
    _ ≤ ∑ sv ∈ Fintype.piFinset fun _ : Fin g × Fin g => range (k + 1),
          ∑ Kv ∈ Fintype.piFinset fun c => d.keysS k (sv c), ∏ c, Fk (Kv c) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => hFk0 _
    _ = ∏ _c : Fin g × Fin g, ∑ s ∈ range (k + 1), ∑ K ∈ d.keysS k s, Fk K := by
        rw [Finset.prod_univ_sum]
        refine sum_congr rfl fun sv _ => ?_
        rw [Finset.prod_univ_sum]
    _ ≤ ∏ _c : Fin g × Fin g, ∑ ω : Fin k → Fin (d.J + 2),
          (lam : ℤ) ^ (d.cnt 1 ω) * ∏ t, mass (d.letF (ω t)) := by
        refine prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hFk0 _) fun _ _ => ?_
        -- regroup the keys
        have hk : ∑ s ∈ range (k + 1), ∑ K ∈ d.keysS k s, Fk K = ∑ K ∈ d.keys k, Fk K := by
          unfold keysS
          rw [Finset.sum_fiberwise_of_maps_to (g := fun K : ℕ × ℕ × (Fin 4 → ℕ) => K.1) (fun K hK => by
            simp only [keys, mem_image, mem_univ, true_and] at hK
            obtain ⟨ω, rfl⟩ := hK
            simp only [mem_range, key]
            exact Nat.lt_succ_of_le ((card_le_univ _).trans (by simp)))]
        rw [hk]
        calc ∑ K ∈ d.keys k, Fk K
            ≤ ∑ K ∈ d.keys k, (lam : ℤ) ^ K.2.1 *
                ∑ ω ∈ univ.filter (fun ω : Fin k → Fin (d.J + 2) => d.key ω = K), ∏ t, mass (d.letF (ω t)) :=
              sum_le_sum fun K _ => by
                rw [hFk]; exact mul_le_mul_of_nonneg_left (d.mass_cellSum K) (pow_nonneg hlam0 _)
          _ = ∑ K ∈ d.keys k, ∑ ω ∈ univ.filter (fun ω : Fin k → Fin (d.J + 2) => d.key ω = K),
                (lam : ℤ) ^ (d.cnt 1 ω) * ∏ t, mass (d.letF (ω t)) := by
              refine sum_congr rfl fun K _ => ?_
              rw [Finset.mul_sum]
              refine sum_congr rfl fun ω hω => ?_
              rw [(mem_filter.1 hω).2.symm]; rfl
          _ = _ := by
              unfold keys
              rw [Finset.sum_fiberwise_of_maps_to (g := d.key) (fun ω _ => mem_image_of_mem _ (mem_univ ω))]
    _ = _ := by
        rw [prod_const, card_univ, Fintype.card_prod, Fintype.card_fin]
        conv_rhs => rw [pow_mul]
        congr 1
        rw [← Fin.prod_const k, Fintype.prod_sum (fun (_ : Fin k) ℓ => (if ℓ = 1 then (lam : ℤ) else 1) * mass (d.letF ℓ))]
        refine sum_congr rfl fun ω _ => ?_
        rw [prod_mul_distrib]
        congr 1
        unfold cnt
        rw [Finset.prod_ite, prod_const, prod_const_one, mul_one]

end RData

end OwnAbc.Step9.Rer
