import Mathlib

/-!
# Step 9, routing part 2: an expander on `𝔽₂^(a·a)` with `4^a` generators

Status: **ours** (Mathlib only). Memo `research/own-existence/step9-math.md` §6.

Characters `χ ξ u = (−1)^{ξ·u}` on `𝔽₂^k`. For `f = 1_S`,
`Σ_u f u f (u + g) = 2^{−k} Σ_ξ f̂(ξ)² χ ξ g` (expand and use `Σ_ξ χ ξ w = 2^k [w = 0]`). If every nontrivial
character has `Σ_p χ ξ (g p) ≤ D/2`, then the number of cut edges of `S` in the Cayley graph is
`≥ D |S| |Sᶜ| / 2^k ≥ D · min(|S|, |Sᶜ|) / 2`.

The generators are the rank-one matrices `u vᵀ` (`u, v ∈ 𝔽₂^a`) on `𝔽₂^(a·a)`: for `ξ ≠ 0`,
`Σ_{u,v} (−1)^{uᵀ ξ v} = 2^a · #{u | ξᵀu = 0} ≤ 4^a / 2`. Unit matrices are rank one, so they span.
-/

noncomputable section

namespace OwnAbc.Step9.Expander
open Finset

variable {k : ℕ}

abbrev V (k : ℕ) := Fin k → ZMod 2

def dot (ξ u : V k) : ZMod 2 := ∑ i, ξ i * u i

/-- The character `χ ξ u = (−1)^{ξ·u}`. -/
def χ (ξ u : V k) : ℝ := if dot ξ u = 0 then 1 else -1

theorem dot_add_right (ξ u v : V k) : dot ξ (u + v) = dot ξ u + dot ξ v := by
  simp [dot, mul_add, sum_add_distrib]

theorem dot_comm (ξ u : V k) : dot ξ u = dot u ξ := by simp [dot, mul_comm]

theorem z2_add (x y : ZMod 2) : (x + y = 0 ↔ (x = 0 ↔ y = 0)) := by
  revert x y; decide

theorem χ_add (ξ u v : V k) : χ ξ (u + v) = χ ξ u * χ ξ v := by
  simp only [χ, dot_add_right]
  have := z2_add (dot ξ u) (dot ξ v)
  by_cases h1 : dot ξ u = 0 <;> by_cases h2 : dot ξ v = 0 <;> simp_all

theorem χ_comm (ξ u : V k) : χ ξ u = χ u ξ := by simp only [χ, dot_comm]

theorem χ_zero_left (u : V k) : χ 0 u = 1 := by simp [χ, dot]

theorem χ_sq (ξ u : V k) : χ ξ u * χ ξ u = 1 := by unfold χ; split_ifs <;> norm_num

/-- Orthogonality: `Σ_u χ ξ u = 2^k [ξ = 0]`. -/
theorem sum_χ (ξ : V k) : ∑ u, χ ξ u = if ξ = 0 then (2 : ℝ) ^ k else 0 := by
  split_ifs with h
  · subst h; simp [χ_zero_left]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    have hflip : ∀ u, χ ξ (u + Pi.single i 1) = - χ ξ u := fun u => by
      rw [χ_add]
      have : χ ξ (Pi.single i 1) = -1 := by
        have hi' : ξ i ≠ 0 := hi
        simp only [χ, dot, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
        simp [hi']
      rw [this]; ring
    have := Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : ZMod 2) : V k)) (χ ξ)
    simp only [Equiv.coe_addRight, hflip, sum_neg_distrib] at this
    linarith

theorem sum_χ' (w : V k) : ∑ ξ, χ ξ w = if w = 0 then (2 : ℝ) ^ k else 0 := by
  simp_rw [χ_comm _ w]; exact sum_χ w

theorem self_add_self (u : V k) : u + u = 0 := funext fun i => by
  have : ∀ x : ZMod 2, x + x = 0 := by decide
  exact this (u i)

/-- The Fourier transform. -/
def hat (f : V k → ℝ) (ξ : V k) : ℝ := ∑ u, f u * χ ξ u

theorem add_add_eq_zero (u v g : V k) : u + v + g = 0 ↔ v = u + g := by
  have h : ∀ x y z : ZMod 2, x + y + z = 0 ↔ y = x + z := by decide
  simp only [funext_iff, Pi.add_apply, Pi.zero_apply, h]

/-- Autocorrelation in Fourier terms. -/
theorem autocorr (f : V k → ℝ) (g : V k) :
    ∑ ξ, hat f ξ ^ 2 * χ ξ g = (2 : ℝ) ^ k * ∑ u, f u * f (u + g) := by
  calc ∑ ξ, hat f ξ ^ 2 * χ ξ g = ∑ ξ, ∑ u, ∑ v, f u * f v * χ ξ (u + v + g) := by
        refine sum_congr rfl fun ξ _ => ?_
        rw [hat, sq, sum_mul_sum, sum_mul]
        refine sum_congr rfl fun u _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun v _ => ?_
        rw [χ_add, χ_add]; ring
    _ = ∑ u, ∑ v, ∑ ξ, f u * f v * χ ξ (u + v + g) := by
        rw [sum_comm]; exact sum_congr rfl fun u _ => sum_comm
    _ = ∑ u, ∑ v, f u * f v * (if v = u + g then (2 : ℝ) ^ k else 0) := by
        simp_rw [← mul_sum, sum_χ', add_add_eq_zero]
    _ = ∑ u, f u * f (u + g) * 2 ^ k := by
        refine sum_congr rfl fun u _ => ?_
        simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
    _ = (2 : ℝ) ^ k * ∑ u, f u * f (u + g) := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem χ_zero_right (ξ : V k) : χ ξ 0 = 1 := by simp [χ, dot]

theorem hat_zero (f : V k → ℝ) : hat f 0 = ∑ u, f u := by simp [hat, χ_zero_left]

/-- **Expansion from small character sums.** -/
theorem cut_ge {D : ℕ} (g : Fin D → V k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, χ ξ (g p) ≤ D) (S : V k → Prop)
    [DecidablePred S] :
    D * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{q : V k × Fin D | ¬ (S q.1 ↔ S (q.1 + g q.2))} := by
  let f : V k → ℝ := fun u => if S u then 1 else 0
  set s : ℝ := ((#{u | S u} : ℕ) : ℝ)
  set N : ℝ := (2 : ℝ) ^ k
  have hN : (0 : ℝ) < N := by positivity
  have hsf : ∑ u, f u = s := by simp [f, s, sum_boole]
  have hff : ∀ u, f u * f u = f u := fun u => by simp only [f]; split_ifs <;> norm_num
  have hshift : ∀ h : V k, ∑ u, f (u + h) = s := fun h => by
    rw [← hsf]; exact Equiv.sum_comp (Equiv.addRight h) f
  -- the cut count as a sum of squares
  have hcut : (#{q : V k × Fin D | ¬ (S q.1 ↔ S (q.1 + g q.2))} : ℝ) =
      ∑ p, (2 * s - 2 * ∑ u, f u * f (u + g p)) := by
    rw [← sum_boole, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun p _ => ?_
    have : ∀ u, (if ¬ (S u ↔ S (u + g p)) then (1 : ℝ) else 0) = f u * f u + f (u + g p) * f (u + g p) - 2 * (f u * f (u + g p)) :=
      fun u => by simp only [f]; by_cases h1 : S u <;> by_cases h2 : S (u + g p) <;> simp [h1, h2] <;> norm_num
    simp only [this, sum_sub_distrib, sum_add_distrib, hff, hsf, hshift, ← mul_sum]
    ring
  -- the Fourier bound on the autocorrelations
  have hpars : ∑ ξ, hat f ξ ^ 2 = N * s := by
    have := autocorr f 0
    simp only [χ_zero_right, mul_one, add_zero, hff, hsf] at this
    exact this
  have hA : N * ∑ p, ∑ u, f u * f (u + g p) ≤ s ^ 2 * D + (N * s - s ^ 2) * (D / 2) := by
    have : N * ∑ p, ∑ u, f u * f (u + g p) = ∑ ξ, hat f ξ ^ 2 * ∑ p, χ ξ (g p) := by
      rw [mul_sum, sum_congr rfl fun p _ => (autocorr f (g p)).symm, sum_comm]
      exact sum_congr rfl fun ξ _ => (mul_sum ..).symm
    rw [this, ← add_sum_erase _ _ (mem_univ 0), hat_zero, hsf]
    have h0 : ∑ p, χ 0 (g p) = D := by simp [χ_zero_left]
    rw [h0]
    have hrest : ∑ ξ ∈ univ.erase 0, hat f ξ ^ 2 * ∑ p, χ ξ (g p) ≤ ∑ ξ ∈ univ.erase 0, hat f ξ ^ 2 * (D / 2) :=
      sum_le_sum fun ξ hξ => mul_le_mul_of_nonneg_left (by linarith [hg ξ (ne_of_mem_erase hξ)]) (sq_nonneg _)
    have hsum : ∑ ξ ∈ univ.erase 0, hat f ξ ^ 2 = N * s - s ^ 2 := by
      rw [← hpars, ← add_sum_erase _ _ (mem_univ 0), hat_zero, hsf]; ring
    rw [← sum_mul, hsum] at hrest
    linarith
  have hcut' : N * (#{q : V k × Fin D | ¬ (S q.1 ↔ S (q.1 + g q.2))} : ℝ) ≥ D * s * (N - s) := by
    rw [hcut, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    set X := ∑ p, ∑ u, f u * f (u + g p)
    have e2 : ∑ x, 2 * ∑ u, f u * f (u + g x) = 2 * X := (mul_sum ..).symm
    rw [e2]
    have : N * (2 * (D * s) - 2 * X) - D * s * (N - s) = 2 * (s ^ 2 * D + (N * s - s ^ 2) * (D / 2) - N * X) := by
      ring
    linarith
  -- `s (N − s) ≥ N · min(s, N − s) / 2`
  have hc : (#{u | ¬ S u} : ℝ) = N - s := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (V k))) (p := S)
    have hu : (univ : Finset (V k)).card = 2 ^ k := by simp
    rw [hu] at h
    have h' : s + (#{u | ¬ S u} : ℝ) = N := by simp only [s, N]; exact_mod_cast h
    linarith
  have hs0 : 0 ≤ s := by positivity
  have hsN : s ≤ N := by linarith [show (0 : ℝ) ≤ #{u | ¬ S u} by positivity]
  have key : (D : ℝ) * min s (N - s) * N ≤ 2 * (N * (#{q : V k × Fin D | ¬ (S q.1 ↔ S (q.1 + g q.2))} : ℝ)) := by
    have hD : (0 : ℝ) ≤ D := by positivity
    rcases le_total s (N - s) with h | h
    · rw [min_eq_left h]; nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hD hs0)]
    · rw [min_eq_right h]; nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hD (sub_nonneg.2 hsN))]
  have : (D : ℝ) * min s (N - s) ≤ 2 * (#{q : V k × Fin D | ¬ (S q.1 ↔ S (q.1 + g q.2))} : ℝ) := by
    nlinarith
  rw [← hc] at this
  have h' : ((D * min #{u | S u} #{u | ¬ S u} : ℕ) : ℝ) ≤ ((2 * #{q : V k × Fin D | ¬ (S q.1 ↔ S (q.1 + g q.2))} : ℕ) : ℝ) := by
    push_cast; exact this
  exact_mod_cast h'

/-! ### The rank-one generators -/

/-- `u vᵀ`, flattened to `𝔽₂^(a·a)`. -/
def gen (a : ℕ) (q : V a × V a) : V (a * a) := fun s => q.1 (finProdFinEquiv.symm s).1 * q.2 (finProdFinEquiv.symm s).2

/-- The linear map `u ↦ ξᵀ u` (columns of the matrix `ξ`). -/
def wmap {a : ℕ} (ξ : V (a * a)) (u : V a) : V a := fun j => ∑ i, ξ (finProdFinEquiv (i, j)) * u i

theorem dot_gen {a : ℕ} (ξ : V (a * a)) (u v : V a) : dot ξ (gen a (u, v)) = dot (wmap ξ u) v := by
  simp only [dot, gen, wmap]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [Equiv.symm_apply_apply]
  ring

theorem wmap_add {a : ℕ} (ξ : V (a * a)) (u u' : V a) : wmap ξ (u + u') = wmap ξ u + wmap ξ u' := funext fun j => by
  simp [wmap, mul_add, sum_add_distrib]

theorem sum_χ_gen {a : ℕ} (ξ : V (a * a)) (hξ : ξ ≠ 0) :
    2 * ∑ q : V a × V a, χ ξ (gen a q) ≤ (4 : ℝ) ^ a := by
  have hrow : ∀ u, ∑ v, χ ξ (gen a (u, v)) = if wmap ξ u = 0 then (2 : ℝ) ^ a else 0 := fun u => by
    simp only [χ, dot_gen]; exact sum_χ (wmap ξ u)
  rw [Fintype.sum_prod_type]
  simp_rw [hrow]
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hξ
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective s
  let e : V a := Pi.single i 1
  have he : wmap ξ e ≠ 0 := fun h => by
    have := congrFun h j
    simp only [wmap, e, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true,
      Pi.zero_apply] at this
    exact hs this
  -- `u ↦ u + e` sends the kernel into its complement
  have hpair : ∀ u, (if wmap ξ u = 0 then (1 : ℝ) else 0) + (if wmap ξ (u + e) = 0 then 1 else 0) ≤ 1 := fun u => by
    rw [wmap_add]
    by_cases h1 : wmap ξ u = 0
    · simp [h1, he]
    · split_ifs <;> norm_num
  have hshift : ∑ u, (if wmap ξ (u + e) = 0 then (1 : ℝ) else 0) = ∑ u, if wmap ξ u = 0 then (1 : ℝ) else 0 :=
    Equiv.sum_comp (Equiv.addRight e) fun u => if wmap ξ u = 0 then (1 : ℝ) else 0
  have hsum := sum_le_sum fun u (_ : u ∈ univ) => hpair u
  rw [sum_add_distrib, hshift, sum_const, card_univ] at hsum
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul, mul_one] at hsum
  have : ∑ u, (if wmap ξ u = 0 then (2 : ℝ) ^ a else 0) = 2 ^ a * ∑ u, if wmap ξ u = 0 then (1 : ℝ) else 0 := by
    rw [mul_sum]; exact sum_congr rfl fun u _ => by split_ifs <;> simp
  rw [this, show (4 : ℝ) ^ a = 2 ^ a * 2 ^ a by rw [← mul_pow]; norm_num]
  push_cast at hsum
  nlinarith [show (0 : ℝ) < 2 ^ a by positivity]

theorem card_gen (a : ℕ) : Fintype.card (V a × V a) = 4 ^ a := by
  simp [Fintype.card_prod, Fintype.card_fun, ← mul_pow]

/-- **The expander.** `4^a` rank-one generators of `𝔽₂^(a·a)`: they span, and every set of vertices has at least
`4^a · min(|S|, |Sᶜ|) / 2` cut edges. -/
theorem expander (a : ℕ) : ∃ g : Fin (4 ^ a) → V (a * a), Submodule.span (ZMod 2) (Set.range g) = ⊤ ∧
    ∀ (S : V (a * a) → Prop) [DecidablePred S],
      4 ^ a * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p : V (a * a) × Fin (4 ^ a) | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  let q : Fin (4 ^ a) ≃ V a × V a := (Fintype.equivFinOfCardEq (card_gen a)).symm
  have hsum : ∀ ξ : V (a * a), ξ ≠ 0 → 2 * ∑ p, χ ξ (gen a (q p)) ≤ ((4 ^ a : ℕ) : ℝ) := fun ξ hξ => by
    rw [Equiv.sum_comp q (fun r => χ ξ (gen a r))]
    exact_mod_cast sum_χ_gen ξ hξ
  refine ⟨fun p => gen a (q p), ?_, fun S _ => cut_ge (D := 4 ^ a) (fun p => gen a (q p)) hsum S⟩
  · refine eq_top_iff.2 ((Pi.basisFun (ZMod 2) (Fin (a * a))).span_eq.symm.le.trans (Submodule.span_mono ?_))
    rintro _ ⟨s, rfl⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective s
    refine ⟨q.symm (Pi.single i 1, Pi.single j 1), ?_⟩
    simp only [Equiv.apply_symm_apply, Pi.basisFun_apply]
    funext t
    obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective t
    simp only [gen, Equiv.symm_apply_apply, Pi.single_apply, finProdFinEquiv.injective.eq_iff, Prod.ext_iff]
    split_ifs <;> simp_all

end OwnAbc.Step9.Expander
