import Mathlib

/-!
# LawPerPrime: one law per prime is forced (round 3, slug `law-per-prime`)

Memo: `research/adeles-mod-primes/round3/law-per-prime/law-per-prime-memo.md`.

Combinatorial cores of the memo:

* `coupled_cost_ge` : the two-prime gadget for an arbitrary coupling rule.  If a coupling `Pi`
  of the laws at `p` and `q` puts no mass on `A × B` (cheap at `p` × cheap at `q`), it pays at
  least `min Kp Kq`.  (`Kp = M log p` untruncated, so the meter is `+∞`; `Kp = k_p log p`
  truncated, so the meter is height-shaped.)
* `product_coupling_marginals`, `product_coupling_cost` : the product coupling has the given
  marginals and its cost is the sum of the local costs (sufficiency of "one law per prime").
* `leg_coupling_marginals` : a coupling that forces one leg to agree (`πX x = πY y`) still
  realizes ANY pair of laws with equal leg-marginal.  So a non-product support rule such as
  "same `a`-index at every prime" is invisible to the meter: the literal claim "finite ⇔ product"
  is false; the right condition is "couples every realizable pair".
* `sq_sum_le`, `load_bound`, `triangle_mass_le` : on the digit support `a + b + c = n - 1` of
  `𝔽_ℓ[t]/t^n` a uniform-marginal law puts mass `≤ (2n+1)/(3n)`, so the truncated local meter is
  `σ^tr_ℓ(ℤ/ℓ) ≥ (ℓ-1)/(3ℓ)`; this exceeds `1/4` for `ℓ ≥ 5`.
-/

open Finset BigOperators

namespace LawPerPrime

/-! ## 1. The gadget for an arbitrary coupling -/

/-- **Two-prime gadget, any coupling.**  `Pi` is a probability on `X × Y` (cells at `p`, cells at
`q`); local costs are `≥ 0`, at least `Kp` off the cheap set `A`, at least `Kq` off `B`.  If the
coupling rule forbids `A × B`, every admissible coupling pays `≥ min Kp Kq`. -/
theorem coupled_cost_ge {X Y : Type*} [Fintype X] [Fintype Y]
    (Pi : X → Y → ℝ) (h0 : ∀ x y, 0 ≤ Pi x y) (h1 : ∑ x, ∑ y, Pi x y = 1)
    (cp : X → ℝ) (cq : Y → ℝ) (A : X → Prop) (B : Y → Prop) (Kp Kq : ℝ)
    (hcp0 : ∀ x, 0 ≤ cp x) (hcq0 : ∀ y, 0 ≤ cq y)
    (hcp : ∀ x, ¬ A x → Kp ≤ cp x) (hcq : ∀ y, ¬ B y → Kq ≤ cq y)
    (hR : ∀ x y, A x → B y → Pi x y = 0) :
    min Kp Kq ≤ ∑ x, ∑ y, Pi x y * (cp x + cq y) := by
  have hpt : ∀ x y, Pi x y * min Kp Kq ≤ Pi x y * (cp x + cq y) := by
    intro x y
    by_cases hA : A x
    · by_cases hB : B y
      · simp [hR x y hA hB]
      · apply mul_le_mul_of_nonneg_left _ (h0 x y)
        have := hcq y hB; have := hcp0 x; have := min_le_right Kp Kq; linarith
    · apply mul_le_mul_of_nonneg_left _ (h0 x y)
      have := hcp x hA; have := hcq0 y; have := min_le_left Kp Kq; linarith
  calc min Kp Kq = ∑ x, ∑ y, Pi x y * min Kp Kq := by
        simp_rw [← Finset.sum_mul]; rw [h1, one_mul]
    _ ≤ ∑ x, ∑ y, Pi x y * (cp x + cq y) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y

/-- Quantitative gadget: if the rule lets at most mass `β` sit on `A × B`, the cost is
`≥ (1 - β) · min Kp Kq` (for `min Kp Kq ≥ 0`). -/
theorem coupled_cost_ge_frac {X Y : Type*} [Fintype X] [Fintype Y]
    (Pi : X → Y → ℝ) (h0 : ∀ x y, 0 ≤ Pi x y) (h1 : ∑ x, ∑ y, Pi x y = 1)
    (cp : X → ℝ) (cq : Y → ℝ) (A : X → Prop) (B : Y → Prop) [DecidablePred A] [DecidablePred B]
    (Kp Kq β : ℝ) (hK : 0 ≤ min Kp Kq)
    (hcp0 : ∀ x, 0 ≤ cp x) (hcq0 : ∀ y, 0 ≤ cq y)
    (hcp : ∀ x, ¬ A x → Kp ≤ cp x) (hcq : ∀ y, ¬ B y → Kq ≤ cq y)
    (hβ : ∑ x, ∑ y, (if A x ∧ B y then Pi x y else 0) ≤ β) :
    (1 - β) * min Kp Kq ≤ ∑ x, ∑ y, Pi x y * (cp x + cq y) := by
  have hpt : ∀ x y, (Pi x y - (if A x ∧ B y then Pi x y else 0)) * min Kp Kq
      ≤ Pi x y * (cp x + cq y) := by
    intro x y
    by_cases hAB : A x ∧ B y
    · simp only [hAB, and_self, ite_true, sub_self, zero_mul]
      have := hcp0 x; have := hcq0 y; have := h0 x y; positivity
    · simp only [hAB, ite_false, sub_zero]
      apply mul_le_mul_of_nonneg_left _ (h0 x y)
      by_cases hA : A x
      · have hB : ¬ B y := fun hB => hAB ⟨hA, hB⟩
        have := hcq y hB; have := hcp0 x; have := min_le_right Kp Kq; linarith
      · have := hcp x hA; have := hcq0 y; have := min_le_left Kp Kq; linarith
  have hsum : ∑ x, ∑ y, (Pi x y - (if A x ∧ B y then Pi x y else 0)) * min Kp Kq
      = (1 - ∑ x, ∑ y, (if A x ∧ B y then Pi x y else 0)) * min Kp Kq := by
    simp_rw [← Finset.sum_mul, Finset.sum_sub_distrib, h1]
  calc (1 - β) * min Kp Kq ≤ (1 - ∑ x, ∑ y, (if A x ∧ B y then Pi x y else 0)) * min Kp Kq :=
        mul_le_mul_of_nonneg_right (by linarith) hK
    _ = _ := hsum.symm
    _ ≤ _ := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y

/-! ## 2. Sufficiency: the product coupling -/

theorem product_coupling_marginals {X Y : Type*} [Fintype X] [Fintype Y]
    (P : X → ℝ) (Q : Y → ℝ) (hP : ∑ x, P x = 1) (hQ : ∑ y, Q y = 1) :
    (∀ x, ∑ y, P x * Q y = P x) ∧ (∀ y, ∑ x, P x * Q y = Q y) := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [← Finset.mul_sum, hQ, mul_one]
  · rw [← Finset.sum_mul, hP, one_mul]

/-- With one law per prime (product coupling), the shared cost is the sum of the local costs. -/
theorem product_coupling_cost {X Y : Type*} [Fintype X] [Fintype Y]
    (P : X → ℝ) (Q : Y → ℝ) (hP : ∑ x, P x = 1) (hQ : ∑ y, Q y = 1) (f : X → ℝ) (g : Y → ℝ) :
    ∑ x, ∑ y, P x * Q y * (f x + g y) = ∑ x, P x * f x + ∑ y, Q y * g y := by
  have e : ∀ x y, P x * Q y * (f x + g y) = Q y * (P x * f x) + P x * (Q y * g y) := by
    intro x y; ring
  have h1 : ∀ x, ∑ y, Q y * (P x * f x) = P x * f x := fun x => by
    rw [← Finset.sum_mul, hQ, one_mul]
  have h2 : ∑ x, ∑ y, P x * (Q y * g y) = ∑ y, Q y * g y := by
    simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, hP, one_mul]
  simp_rw [e, Finset.sum_add_distrib, h1]; rw [h2]

/-! ## 3. A non-product rule that is invisible: agree on one leg -/

/-- **One-leg coupling.**  If the leg-projections `πX`, `πY` push `P` and `Q` to the same law `u`
(at every prime the leg marginal is the uniform/Haar law), the conditional-independence coupling
`Pi x y = P x Q y / u(πX x)` on `{πX x = πY y}` has marginals `P` and `Q`.  So the rule "the
leg index agrees at all primes" (support not a product) still realizes every pair of local laws. -/
theorem leg_coupling_marginals {X Y L : Type*} [Fintype X] [Fintype Y] [DecidableEq L]
    (P : X → ℝ) (Q : Y → ℝ) (hP0 : ∀ x, 0 ≤ P x) (hQ0 : ∀ y, 0 ≤ Q y)
    (πX : X → L) (πY : Y → L) (u : L → ℝ)
    (huX : ∀ l, ∑ x ∈ univ.filter (fun x => πX x = l), P x = u l)
    (huY : ∀ l, ∑ y ∈ univ.filter (fun y => πY y = l), Q y = u l) :
    (∀ x, ∑ y, (if πX x = πY y then P x * Q y / u (πX x) else 0) = P x) ∧
    (∀ y, ∑ x, (if πX x = πY y then P x * Q y / u (πX x) else 0) = Q y) := by
  constructor
  · intro x
    rw [← Finset.sum_filter]
    have hfil : univ.filter (fun y => πX x = πY y) = univ.filter (fun y => πY y = πX x) := by
      ext y; simp [eq_comm]
    rw [hfil]
    simp_rw [mul_comm (P x), mul_div_assoc, ← Finset.sum_mul, huY]
    by_cases hu : u (πX x) = 0
    · have hle : P x ≤ u (πX x) := by
        rw [← huX]
        exact Finset.single_le_sum (f := P) (fun i _ => hP0 i) (by simp)
      have : P x = 0 := le_antisymm (hu ▸ hle) (hP0 x)
      simp [this, hu]
    · field_simp
  · intro y
    rw [← Finset.sum_filter]
    have e : ∀ x ∈ univ.filter (fun x => πX x = πY y),
        P x * Q y / u (πX x) = P x * (Q y / u (πY y)) := by
      intro x hx; rw [(Finset.mem_filter.mp hx).2]; ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, huX]
    by_cases hu : u (πY y) = 0
    · have hle : Q y ≤ u (πY y) := by
        rw [← huY]
        exact Finset.single_le_sum (f := Q) (fun i _ => hQ0 i) (by simp)
      have : Q y = 0 := le_antisymm (hu ▸ hle) (hQ0 y)
      simp [this, hu]
    · field_simp

/-! ## 4. The digit support of `𝔽_ℓ[t]/t^n`: the truncated local meter is `≥ (n-1)/(3n)` -/

/-- Loads in `[0,1]` at positions `0, …, n-1`: `S² ≤ S + 2 ∑ x·ℓ_x` (a load of total `S` has
"first moment" at least `S(S-1)/2`). -/
theorem sq_sum_le (n : ℕ) (l : ℕ → ℝ) (h0 : ∀ x, 0 ≤ l x) (h1 : ∀ x, l x ≤ 1) :
    (∑ x ∈ range n, l x) ^ 2 ≤ (∑ x ∈ range n, l x) + 2 * ∑ x ∈ range n, (x : ℝ) * l x := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ]
    have hS : ∑ x ∈ range n, l x ≤ n := by
      calc ∑ x ∈ range n, l x ≤ ∑ x ∈ range n, (1 : ℝ) := sum_le_sum fun x _ => h1 x
        _ = n := by simp
    have := h0 n; have := h1 n
    nlinarith

/-- **Triangle bound.**  Three legs carry loads in `[0,1]` of common total `W` on `0, …, n-1`, and
every unit of load sits on a cell with `a + b + c = n - 1`, so the three first moments add up to
`(n-1) W`.  Then `3 W ≤ 2 n + 1`. -/
theorem load_bound (n : ℕ) (l₁ l₂ l₃ : ℕ → ℝ) (W : ℝ)
    (h0 : ∀ x, 0 ≤ l₁ x ∧ 0 ≤ l₂ x ∧ 0 ≤ l₃ x) (h1 : ∀ x, l₁ x ≤ 1 ∧ l₂ x ≤ 1 ∧ l₃ x ≤ 1)
    (hW₁ : ∑ x ∈ range n, l₁ x = W) (hW₂ : ∑ x ∈ range n, l₂ x = W)
    (hW₃ : ∑ x ∈ range n, l₃ x = W) (hW : 0 < W)
    (hmom : ∑ x ∈ range n, (x : ℝ) * l₁ x + ∑ x ∈ range n, (x : ℝ) * l₂ x
        + ∑ x ∈ range n, (x : ℝ) * l₃ x = ((n : ℝ) - 1) * W) :
    3 * W ≤ 2 * n + 1 := by
  have a := sq_sum_le n l₁ (fun x => (h0 x).1) (fun x => (h1 x).1)
  have b := sq_sum_le n l₂ (fun x => (h0 x).2.1) (fun x => (h1 x).2.1)
  have c := sq_sum_le n l₃ (fun x => (h0 x).2.2) (fun x => (h1 x).2.2)
  rw [hW₁] at a; rw [hW₂] at b; rw [hW₃] at c
  have : 3 * W ^ 2 ≤ 3 * W + 2 * (((n : ℝ) - 1) * W) := by linarith
  nlinarith

/-- **Digit support, law form.**  `P` is a law on `(Fin n)³` with all three marginals `≤ 1/n`
(e.g. uniform).  Its mass on the digit support `{a + b + c = n - 1}` is `≤ (2n+1)/(3n)`.
Hence the truncated local meter in the digit basis is `≥ 1 - (2n+1)/(3n) = (n-1)/(3n)`. -/
theorem triangle_mass_le (n : ℕ) (hn : 0 < n) (P : Fin n → Fin n → Fin n → ℝ)
    (hP0 : ∀ a b c, 0 ≤ P a b c)
    (hm₁ : ∀ a, ∑ b, ∑ c, P a b c ≤ 1 / n) (hm₂ : ∀ b, ∑ a, ∑ c, P a b c ≤ 1 / n)
    (hm₃ : ∀ c, ∑ a, ∑ b, P a b c ≤ 1 / n) :
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      (if (a : ℕ) + (b : ℕ) + (c : ℕ) = n - 1 then P a b c else 0) ≤ (2 * n + 1) / (3 * n) := by
  classical
  set T : Fin n → Fin n → Fin n → ℝ :=
    fun a b c => if (a : ℕ) + (b : ℕ) + (c : ℕ) = n - 1 then P a b c else 0 with hTdef
  have hT0 : ∀ a b c, 0 ≤ T a b c := by intro a b c; simp only [hTdef]; split_ifs <;> simp [hP0]
  have hTle : ∀ a b c, T a b c ≤ P a b c := by
    intro a b c; simp only [hTdef]; split_ifs <;> simp [hP0]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have r3 : ∀ F : Fin n → Fin n → Fin n → ℝ,
      ∑ c, ∑ a, ∑ b, F a b c = ∑ a, ∑ b, ∑ c, F a b c := by
    intro F; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  -- loads on ℕ (extended by 0)
  let ext : (Fin n → ℝ) → ℕ → ℝ := fun f k => if h : k < n then f ⟨k, h⟩ else 0
  have ext_sum : ∀ f : Fin n → ℝ, ∑ k ∈ range n, ext f k = ∑ i, f i := by
    intro f; rw [← Fin.sum_univ_eq_sum_range]; simp [ext]
  have ext_msum : ∀ f : Fin n → ℝ,
      ∑ k ∈ range n, (k : ℝ) * ext f k = ∑ i : Fin n, ((i : ℕ) : ℝ) * f i := by
    intro f; rw [← Fin.sum_univ_eq_sum_range (fun k => (k : ℝ) * ext f k)]; simp [ext]
  have hL0 : ∀ (f : Fin n → ℝ), (∀ i, 0 ≤ f i) → ∀ k, 0 ≤ ext f k := by
    intro f hf k; simp only [ext]; split_ifs <;> simp [hf]
  have hL1 : ∀ (f : Fin n → ℝ), (∀ i, f i ≤ 1) → ∀ k, ext f k ≤ 1 := by
    intro f hf k; simp only [ext]; split_ifs <;> simp [hf]
  set L₁ : Fin n → ℝ := fun a => n * ∑ b, ∑ c, T a b c with hL₁
  set L₂ : Fin n → ℝ := fun b => n * ∑ a, ∑ c, T a b c with hL₂
  set L₃ : Fin n → ℝ := fun c => n * ∑ a, ∑ b, T a b c with hL₃
  set m := ∑ a, ∑ b, ∑ c, T a b c with hm
  have L₁0 : ∀ a, 0 ≤ L₁ a := fun a =>
    mul_nonneg hnr.le (sum_nonneg fun b _ => sum_nonneg fun c _ => hT0 a b c)
  have L₂0 : ∀ b, 0 ≤ L₂ b := fun b =>
    mul_nonneg hnr.le (sum_nonneg fun a _ => sum_nonneg fun c _ => hT0 a b c)
  have L₃0 : ∀ c, 0 ≤ L₃ c := fun c =>
    mul_nonneg hnr.le (sum_nonneg fun a _ => sum_nonneg fun b _ => hT0 a b c)
  have key1 : ∀ x : ℝ, x ≤ 1 / n → n * x ≤ 1 := by
    intro x hx; rw [le_div_iff₀ hnr] at hx; linarith
  have L₁1 : ∀ a, L₁ a ≤ 1 := fun a => key1 _ (le_trans
    (sum_le_sum fun b _ => sum_le_sum fun c _ => hTle a b c) (hm₁ a))
  have L₂1 : ∀ b, L₂ b ≤ 1 := fun b => key1 _ (le_trans
    (sum_le_sum fun a _ => sum_le_sum fun c _ => hTle a b c) (hm₂ b))
  have L₃1 : ∀ c, L₃ c ≤ 1 := fun c => key1 _ (le_trans
    (sum_le_sum fun a _ => sum_le_sum fun b _ => hTle a b c) (hm₃ c))
  have tot₁ : ∑ a, L₁ a = n * m := by simp only [hL₁, ← Finset.mul_sum, hm]
  have tot₂ : ∑ b, L₂ b = n * m := by
    simp only [hL₂, ← Finset.mul_sum, hm]; rw [Finset.sum_comm]
  have tot₃ : ∑ c, L₃ c = n * m := by
    simp only [hL₃, ← Finset.mul_sum, hm]; rw [r3 T]
  -- moments
  have pt : ∀ a b c : Fin n, (((a : ℕ) : ℝ) + ((b : ℕ) : ℝ) + ((c : ℕ) : ℝ)) * T a b c
      = ((n : ℝ) - 1) * T a b c := by
    intro a b c
    simp only [hTdef]
    split_ifs with h
    · congr 1
      have : (((a : ℕ) + (b : ℕ) + (c : ℕ) : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by rw [h]
      push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn.ne')] at this
      linarith
    · simp
  have mom : ∑ a : Fin n, ((a : ℕ) : ℝ) * L₁ a + ∑ b : Fin n, ((b : ℕ) : ℝ) * L₂ b + ∑ c : Fin n, ((c : ℕ) : ℝ) * L₃ c
      = ((n : ℝ) - 1) * (n * m) := by
    have e1 : ∑ a : Fin n, ((a : ℕ) : ℝ) * L₁ a = n * ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ((a : ℕ) : ℝ) * T a b c := by
      simp only [hL₁, Finset.mul_sum]; refine sum_congr rfl fun a _ => sum_congr rfl
        fun b _ => sum_congr rfl fun c _ => by ring
    have e2 : ∑ b : Fin n, ((b : ℕ) : ℝ) * L₂ b = n * ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ((b : ℕ) : ℝ) * T a b c := by
      rw [Finset.sum_comm (f := fun (a b : Fin n) => ∑ c : Fin n, ((b : ℕ) : ℝ) * T a b c)]
      simp only [hL₂, Finset.mul_sum]; refine sum_congr rfl fun b _ => sum_congr rfl
        fun a _ => sum_congr rfl fun c _ => by ring
    have e3 : ∑ c : Fin n, ((c : ℕ) : ℝ) * L₃ c = n * ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ((c : ℕ) : ℝ) * T a b c := by
      rw [← r3]
      simp only [hL₃, Finset.mul_sum]; refine sum_congr rfl fun c _ => sum_congr rfl
        fun a _ => sum_congr rfl fun b _ => by ring
    rw [e1, e2, e3, ← mul_add, ← mul_add]
    have : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ((a : ℕ) : ℝ) * T a b c
        + ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ((b : ℕ) : ℝ) * T a b c
        + ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ((c : ℕ) : ℝ) * T a b c = ((n : ℝ) - 1) * m := by
      simp only [← Finset.sum_add_distrib, hm, Finset.mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
      rw [← pt a b c]; ring
    rw [this]; ring
  -- conclude
  have hm0 : 0 ≤ m := sum_nonneg fun a _ => sum_nonneg fun b _ => sum_nonneg fun c _ => hT0 a b c
  rcases hm0.lt_or_eq with hpos | hzero
  · have hb := load_bound n (ext L₁) (ext L₂) (ext L₃) (n * m)
      (fun x => ⟨hL0 _ L₁0 x, hL0 _ L₂0 x, hL0 _ L₃0 x⟩)
      (fun x => ⟨hL1 _ L₁1 x, hL1 _ L₂1 x, hL1 _ L₃1 x⟩)
      (by rw [ext_sum, tot₁]) (by rw [ext_sum, tot₂]) (by rw [ext_sum, tot₃])
      (mul_pos hnr hpos) (by rw [ext_msum, ext_msum, ext_msum, mom])
    rw [le_div_iff₀ (by positivity)]; linarith
  · rw [← hzero]; positivity

end LawPerPrime

#print axioms LawPerPrime.coupled_cost_ge
#print axioms LawPerPrime.coupled_cost_ge_frac
#print axioms LawPerPrime.product_coupling_marginals
#print axioms LawPerPrime.product_coupling_cost
#print axioms LawPerPrime.leg_coupling_marginals
#print axioms LawPerPrime.sq_sum_le
#print axioms LawPerPrime.load_bound
#print axioms LawPerPrime.triangle_mass_le
