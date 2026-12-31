import OwnAbc.S09RerCyc

/-!
# Step 9, rerouting part 5: one cell

Status: **ours** (Mathlib + release *definitions*). Memo §11 ("Cell tensors").

A cell holds `k` copies of the crossing. Each copy is `D·E = L₂ + L₁ + Σ_j co_j sq_j`, so `D^k E^{⊗k}` is the sum over
words `ω : Fin k → letters` (letter `0` = `L₂`, `1` = `L₁`, `j + 2` = table `j`) of the products. Words are grouped
by their *key*: the number `σ` of letters `0`, the number `τ` of letters `1`, and the bit counts of the four sides.

* `cellC`: the words of one key, as one cycle network with `λ` label bits more per side (`val_cellC`);
* `bits_key`: the total bits of a key are `2uk + 2u(σ + τ)` (a table costs `2u`, any other letter `4u`);
* `zero_fiber`: the words with a given set of letters `0` sum to `∏_{S} L₂ · ∏_{Sᶜ} (L₁ + L₀)`, so the words with
  `σ` letters `0` sum to `D^k 2^σ` times an integer (`div_sigma`);
* `l1_tau`: the words with `τ` letters `1` have `ℓ¹` mass at most `C(k, τ) (eD)^τ (bD)^{k-τ}`.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Rer
open Finset

namespace RData
variable {u : ℕ} (d : RData u)

/-- Bits of a letter. -/
def nbL : Fin (d.J + 2) → Fin 4 → ℕ := Fin.cases (nbP u) (Fin.cases (nbP u) fun j => nbT u (d.p j))

/-- The tensor of a letter. -/
def letF : Fin (d.J + 2) → (Fin 4 → Fin (2 ^ u)) → ℤ :=
  Fin.cases d.nL2 (Fin.cases d.nL1 fun j x => (d.co j : ℤ) * d.sq j x)

/-- The cycle network of a letter. -/
def letC : ∀ ℓ : Fin (d.J + 2), CycM (Fin (2 ^ u)) (d.nbL ℓ) :=
  Fin.cases (motive := fun ℓ => CycM (Fin (2 ^ u)) (d.nbL ℓ)) (pathC d.nL2)
    (Fin.cases (motive := fun ℓ => CycM (Fin (2 ^ u)) (d.nbL ℓ.succ)) (pathC d.nL1)
      fun j => tabC (d.co j) (d.tb j))

theorem val_letC (ℓ : Fin (d.J + 2)) (w : Fin 4 → Fin (2 ^ u)) : (d.letC ℓ).val w = d.letF ℓ w := by
  refine Fin.cases ?_ (fun ℓ => ?_) ℓ
  · exact val_pathC _ w
  · refine Fin.cases ?_ (fun j => ?_) ℓ
    · exact val_pathC _ w
    · exact val_tabC _ _ w

theorem sum_letF (w : Fin 4 → Fin (2 ^ u)) : ∑ ℓ, d.letF ℓ w = d.D * crossE w := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, d.split]
  show d.nL2 w + (d.nL1 w + ∑ j, (d.co j : ℤ) * d.sq j w) = _
  unfold nL0; ring

theorem letC_bd (H : ℝ) (h1 : 1 ≤ H) (h2 : ∀ x, |(d.nL2 x : ℝ)| ≤ H) (h1' : ∀ x, |(d.nL1 x : ℝ)| ≤ H)
    (hco : ∀ j, (d.co j : ℝ) ≤ H) (ℓ : Fin (d.J + 2)) : (d.letC ℓ).Bd H := by
  refine Fin.cases ?_ (fun ℓ => ?_) ℓ
  · exact pathC_bd _ H h1 h2
  · refine Fin.cases ?_ (fun j => ?_) ℓ
    · exact pathC_bd _ H h1 h1'
    · refine tabC_bd _ _ H h1 ?_
      have := hco j
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      exact this

/-- Total bits of a letter: `4u` for letters `0, 1`, `2u` for a table. -/
theorem sum_nbL (ℓ : Fin (d.J + 2)) : ∑ i, d.nbL ℓ i = if ℓ = 0 ∨ ℓ = 1 then 4 * u else 2 * u := by
  refine Fin.cases ?_ (fun ℓ => ?_) ℓ
  · simp only [true_or, if_true]
    show ∑ i, nbP u i = _
    simp [Fin.sum_univ_four, nbP]; ring
  · refine Fin.cases ?_ (fun j => ?_) ℓ
    · have : (1 : Fin (d.J + 2)) = Fin.succ 0 := rfl
      rw [if_pos (Or.inr this.symm)]
      show ∑ i, nbP u i = _
      simp [Fin.sum_univ_four, nbP]; ring
    · rw [if_neg]
      · show ∑ i, nbT u (d.p j) i = _
        simp only [Fin.sum_univ_four, nbT]
        simp
        have := d.hp j
        omega
      · rintro (h | h)
        · exact Fin.succ_ne_zero _ h
        · have := congrArg Fin.val h
          simp [Fin.val_succ] at this

/-! ### Words -/

variable {k : ℕ}

/-- The word network. -/
def wC (ω : Fin k → Fin (d.J + 2)) : CycM (Fin k → Fin (2 ^ u)) (fun i => ∑ t, d.nbL (ω t) i) :=
  CycM.prodK fun t => d.letC (ω t)

theorem val_wC (ω : Fin k → Fin (d.J + 2)) (w : Fin 4 → Fin k → Fin (2 ^ u)) :
    (d.wC ω).val w = ∏ t, d.letF (ω t) (fun l => w l t) := by
  rw [wC, CycM.val_prodK]
  exact prod_congr rfl fun t _ => d.val_letC _ _

/-- The key of a word. -/
def key (ω : Fin k → Fin (d.J + 2)) : ℕ × ℕ × (Fin 4 → ℕ) :=
  ((univ.filter fun t => ω t = 0).card, (univ.filter fun t => ω t = 1).card, fun i => ∑ t, d.nbL (ω t) i)

theorem bits_key (ω : Fin k → Fin (d.J + 2)) :
    ∑ i, (d.key ω).2.2 i = 2 * u * k + 2 * u * ((d.key ω).1 + (d.key ω).2.1) := by
  simp only [key]
  rw [Finset.sum_comm]
  simp only [d.sum_nbL]
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun t _ h0 h1 => by
    rw [h0] at h1; exact absurd (congrArg Fin.val h1) (by simp))]
  rw [Finset.sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, ← Finset.filter_or]
  have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
    (fun t => ω t = 0 ∨ ω t = 1)
  simp only [card_univ, Fintype.card_fin] at hc
  nlinarith [hc]

/-- The words of one key, as one cycle network. -/
def cellC (K : ℕ × ℕ × (Fin 4 → ℕ)) {lam : ℕ} (enc : {ω : Fin k → Fin (d.J + 2) // d.key ω = K} ↪ (Fin lam → Bool)) :
    CycM (Fin k → Fin (2 ^ u)) (fun i => K.2.2 i + lam) :=
  CycM.sumLab enc fun ω => (d.wC ω.1).reindex fun i => finCongr (congrArg (fun K => K.2.2 i) ω.2).symm

theorem val_cellC (K : ℕ × ℕ × (Fin 4 → ℕ)) {lam : ℕ}
    (enc : {ω : Fin k → Fin (d.J + 2) // d.key ω = K} ↪ (Fin lam → Bool)) (w : Fin 4 → Fin k → Fin (2 ^ u)) :
    (d.cellC K enc).val w = ∑ ω ∈ univ.filter (fun ω => d.key ω = K), ∏ t, d.letF (ω t) (fun l => w l t) := by
  rw [cellC, CycM.val_sumLab]
  simp only [CycM.val_reindex, val_wC]
  exact (Finset.sum_subtype (p := fun ω => d.key ω = K) (univ.filter fun ω => d.key ω = K)
    (fun ω => by simp) (fun ω => ∏ t, d.letF (ω t) (fun l => w l t))).symm

theorem cellC_bd (K : ℕ × ℕ × (Fin 4 → ℕ)) {lam : ℕ}
    (enc : {ω : Fin k → Fin (d.J + 2) // d.key ω = K} ↪ (Fin lam → Bool)) (H : ℝ) (h1 : 1 ≤ H)
    (h2 : ∀ x, |(d.nL2 x : ℝ)| ≤ H) (h1' : ∀ x, |(d.nL1 x : ℝ)| ≤ H) (hco : ∀ j, (d.co j : ℝ) ≤ H) :
    (d.cellC K enc).Bd (H ^ k) :=
  CycM.Bd.sumLab enc (by positivity) fun ω =>
    CycM.Bd.reindex _ (CycM.Bd.prodK fun t => d.letC_bd H h1 h2 h1' hco _)

/-- An encoding of the words of a key, once `(J+2)^k ≤ 2^λ`. -/
theorem exists_enc (K : ℕ × ℕ × (Fin 4 → ℕ)) {lam : ℕ} (hlam : (d.J + 2) ^ k ≤ 2 ^ lam) :
    Nonempty ({ω : Fin k → Fin (d.J + 2) // d.key ω = K} ↪ (Fin lam → Bool)) := by
  apply Function.Embedding.nonempty_of_card_le
  calc Fintype.card {ω : Fin k → Fin (d.J + 2) // d.key ω = K} ≤ Fintype.card (Fin k → Fin (d.J + 2)) :=
        Fintype.card_subtype_le _
    _ = (d.J + 2) ^ k := by simp
    _ ≤ 2 ^ lam := hlam
    _ = Fintype.card (Fin lam → Bool) := by simp

/-! ### The words with a given set of letters `0` -/

/-- Words split by the set of their letters `a`. -/
theorem letter_fiber (a : Fin (d.J + 2)) (S : Finset (Fin k)) (f : Fin k → Fin (d.J + 2) → ℤ) :
    ∑ ω ∈ univ.filter (fun ω : Fin k → Fin (d.J + 2) => univ.filter (fun t => ω t = a) = S), ∏ t, f t (ω t) =
      ∏ t, if t ∈ S then f t a else ∑ ℓ ∈ univ.filter (fun ℓ => ℓ ≠ a), f t ℓ := by
  rw [Finset.sum_filter]
  have h : ∀ ω : Fin k → Fin (d.J + 2), (if univ.filter (fun t => ω t = a) = S then ∏ t, f t (ω t) else 0) =
      ∏ t, (if t ∈ S then (if ω t = a then f t (ω t) else 0) else (if ω t ≠ a then f t (ω t) else 0)) := by
    intro ω
    by_cases hS : univ.filter (fun t => ω t = a) = S
    · rw [if_pos hS]
      refine prod_congr rfl fun t _ => ?_
      by_cases ht : t ∈ S
      · rw [if_pos ht, if_pos]
        rw [← hS] at ht; simpa using ht
      · rw [if_neg ht, if_pos]
        rw [← hS] at ht; simpa using ht
    · rw [if_neg hS]
      symm
      obtain ⟨t, ht⟩ : ∃ t, ¬ (ω t = a ↔ t ∈ S) := by
        by_contra hc
        push Not at hc
        exact hS (Finset.ext fun t => by simpa using hc t)
      refine prod_eq_zero (mem_univ t) ?_
      by_cases hs : t ∈ S
      · rw [if_pos hs, if_neg]; exact fun h => ht ⟨fun _ => hs, fun _ => h⟩
      · rw [if_neg hs, if_neg]; push Not; by_contra h; exact ht ⟨fun h' => absurd h' h, fun h' => absurd h' hs⟩
  simp only [h]
  rw [← Fintype.prod_sum (fun t ℓ => if t ∈ S then (if ℓ = a then f t ℓ else 0) else (if ℓ ≠ a then f t ℓ else 0))]
  refine prod_congr rfl fun t _ => ?_
  split_ifs with ht
  · rw [Fintype.sum_eq_single a (fun ℓ hℓ => if_neg hℓ), if_pos rfl]
  · rw [Finset.sum_filter]

/-- The words with `σ` letters `0` sum to `D^k 2^σ` times an integer. -/
theorem div_sigma (σ : ℕ) : ∃ I : (Fin 4 → Fin k → Fin (2 ^ u)) → ℤ, ∀ w,
    ∑ ω ∈ univ.filter (fun ω : Fin k → Fin (d.J + 2) => (univ.filter fun t => ω t = 0).card = σ),
      ∏ t, d.letF (ω t) (fun l => w l t) = (d.D : ℤ) ^ k * 2 ^ σ * I w := by
  have hX : ∀ x, ∑ ℓ ∈ univ.filter (fun ℓ : Fin (d.J + 2) => ℓ ≠ 0), d.letF ℓ x = d.D * (crossE x - 2 * d.Z x) := by
    intro x
    have := d.sum_letF x
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun ℓ : Fin (d.J + 2) => ℓ ≠ 0)] at this
    have h0 : ∑ ℓ ∈ univ.filter (fun ℓ : Fin (d.J + 2) => ¬ ℓ ≠ 0), d.letF ℓ x = d.nL2 x := by
      rw [Finset.sum_eq_single 0]
      · rfl
      · intro b hb hb0; simp at hb; exact absurd hb hb0
      · intro h; simp at h
    rw [h0] at this
    unfold nL2 at this
    linarith
  refine ⟨fun w => ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = σ),
    ∏ t, if t ∈ S then d.Z (fun l => w l t) else (crossE (fun l => w l t) - 2 * d.Z (fun l => w l t)), fun w => ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω : Fin k → Fin (d.J + 2) => univ.filter fun t => ω t = 0)
    (t := univ.filter (fun S : Finset (Fin k) => S.card = σ)) (fun ω hω => by simpa using hω)]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hS' : S.card = σ := by simpa using hS
  rw [Finset.filter_filter]
  have : univ.filter (fun ω : Fin k → Fin (d.J + 2) => (univ.filter fun t => ω t = 0).card = σ ∧
      univ.filter (fun t => ω t = 0) = S) = univ.filter (fun ω => univ.filter (fun t => ω t = 0) = S) := by
    refine Finset.filter_congr fun ω _ => ⟨fun h => h.2, fun h => ⟨by rw [h, hS'], h⟩⟩
  rw [this, d.letter_fiber 0 S (fun t ℓ => d.letF ℓ (fun l => w l t))]
  simp only [hX]
  have hl0 : ∀ x, d.letF 0 x = 2 * d.D * d.Z x := fun x => rfl
  simp only [hl0]
  rw [← hS']
  calc ∏ t, (if t ∈ S then 2 * (d.D : ℤ) * d.Z (fun l => w l t)
        else d.D * (crossE (fun l => w l t) - 2 * d.Z (fun l => w l t)))
      = ∏ t, ((d.D : ℤ) * ((if t ∈ S then 2 else 1) *
          (if t ∈ S then d.Z (fun l => w l t) else (crossE (fun l => w l t) - 2 * d.Z (fun l => w l t))))) := by
        refine prod_congr rfl fun t _ => ?_
        split_ifs <;> ring
    _ = (d.D : ℤ) ^ k * 2 ^ S.card * ∏ t, (if t ∈ S then d.Z (fun l => w l t)
          else (crossE (fun l => w l t) - 2 * d.Z (fun l => w l t))) := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Finset.prod_ite,
          prod_const, prod_const_one, mul_one, mul_assoc]
        congr 2
        simp

/-! ### Mass -/

/-- The `ℓ¹` mass of a four-leg integer tensor. -/
def mass (f : (Fin 4 → Fin (2 ^ u)) → ℤ) : ℤ := ∑ x, |f x|

/-- The mass of a word is the product of the masses of its letters. -/
theorem mass_word (f : Fin k → (Fin 4 → Fin (2 ^ u)) → ℤ) :
    ∑ w : Fin 4 → Fin k → Fin (2 ^ u), |∏ t, f t (fun l => w l t)| = ∏ t, mass (f t) := by
  unfold mass
  simp only [abs_prod]
  rw [Fintype.prod_sum (fun t x => |f t x|)]
  exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun w => rfl

/-- The words with `τ` letters `1` have total mass `C(k, τ) m₁^τ m^{k−τ}`. -/
theorem mass_tau (τ : ℕ) :
    ∑ ω ∈ univ.filter (fun ω : Fin k → Fin (d.J + 2) => (univ.filter fun t => ω t = 1).card = τ),
      ∏ t, mass (d.letF (ω t)) =
      (k.choose τ : ℤ) * mass (d.letF 1) ^ τ * (∑ ℓ ∈ univ.filter (fun ℓ => ℓ ≠ 1), mass (d.letF ℓ)) ^ (k - τ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω : Fin k → Fin (d.J + 2) => univ.filter fun t => ω t = 1)
    (t := univ.filter (fun S : Finset (Fin k) => S.card = τ)) (fun ω hω => by simpa using hω)]
  have : ∀ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = τ),
      ∑ ω ∈ univ.filter (fun ω : Fin k → Fin (d.J + 2) => (univ.filter fun t => ω t = 1).card = τ) with
        (univ.filter fun t => ω t = 1) = S, ∏ t, mass (d.letF (ω t)) =
      mass (d.letF 1) ^ τ * (∑ ℓ ∈ univ.filter (fun ℓ => ℓ ≠ 1), mass (d.letF ℓ)) ^ (k - τ) := by
    intro S hS
    have hS' : S.card = τ := by simpa using hS
    rw [Finset.filter_filter]
    have e : univ.filter (fun ω : Fin k → Fin (d.J + 2) => (univ.filter fun t => ω t = 1).card = τ ∧
        univ.filter (fun t => ω t = 1) = S) = univ.filter (fun ω => univ.filter (fun t => ω t = 1) = S) :=
      Finset.filter_congr fun ω _ => ⟨fun h => h.2, fun h => ⟨by rw [h, hS'], h⟩⟩
    rw [e, d.letter_fiber 1 S (fun t ℓ => mass (d.letF ℓ)), Finset.prod_ite, prod_const, prod_const]
    congr 1
    · simp [hS']
    · congr 1
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      simp [hS']
  rw [Finset.sum_congr rfl this, sum_const, nsmul_eq_mul]
  have hc : (univ.filter fun S : Finset (Fin k) => S.card = τ) = powersetCard τ univ := by
    ext S; simp [mem_powersetCard]
  rw [hc, card_powersetCard, card_univ, Fintype.card_fin]
  ring

end RData

end OwnAbc.Step9.Rer
