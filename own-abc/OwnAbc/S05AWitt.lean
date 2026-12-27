import OwnAbc.WittTaylor

/-!
# Step 5a: digit weights of Witt arithmetic in characteristic `p`

Status: **ours** (Mathlib + our `WittWeight`, `WittTaylor`). `step5a-math.md`, §2 and §4(a).

`DigitsIn` (in `WittWeight`) puts digit `n` at level `c · p^n`. Step 5a needs levels that are not of that shape:
the index weight `wt(x_j) = j p^j`, which puts digit `n` at level `n p^n`. Here digit `n` sits at an arbitrary level
`L n` (`DigitsAt`).

* **Sums.** The structure polynomial of `+` is homogeneous of `p`-degree `p^n` (`X_i` of degree `p^i`). So if
  `L i / p^i ≤ L n / p^n` for `i ≤ n`, every monomial `Π X_i^(c_i)` of it has `Σ c_i L i ≤ L n`, and `DigitsAt L` is
  closed under `+` (`add_at`), whatever the signs of the levels.
* **Products, in characteristic `p`.** There `V^i[a] · V^k[b] = V^(i+k)[a^(p^k) b^(p^i)]`, and a Witt vector agrees
  with `Σ_(i ≤ n) V^i[x_i]` up to digit `n`. So if `p^k L i + p^i L' k ≤ L'' (i+k)`, digits at `L` times digits at
  `L'` are digits at `L''` (`mul_at`). With `L i = λ i · p^i` this asks `λ i + lam k ≤ lam' (i+k)`: constant levels
  add (`c + c'`), a monotone `λ` survives multiplication by digits of weight `0`, and `λ i = i` (the index weight)
  survives products (`i + k = i + k`).

Over `ℤ` the last fact is false (`p x_1 y_1` in the first digit of a product); in characteristic `p` it holds.
-/

noncomputable section

namespace OwnAbc.Step5A
open MvPolynomial OwnAbc.WittWeight

variable {p : ℕ} [hp : Fact p.Prime]
variable {B : Type*} [CommRing B] (Φ : Filtration B)

/-- Digit `n` sits at level `L n`. -/
def DigitsAt (L : ℕ → ℝ) (x : WittVector p B) : Prop := ∀ n, x.coeff n ∈ Φ.F (L n)

/-- The ratio condition for sums. -/
def RatioOK (p : ℕ) (L : ℕ → ℝ) : Prop := ∀ i n, i ≤ n → L i * (p : ℝ) ^ n ≤ L n * (p : ℝ) ^ i

/-! ## Homogeneity of the structure polynomial of `+` -/

variable (p) in
/-- Every monomial of `S_n^+` has `p`-degree exactly `p^n`. -/
theorem wittAdd_homog (n : ℕ) (s : Fin 2 × ℕ →₀ ℕ) (hs : s ∈ (wittStructureInt p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) n).support) :
    wt (fun bi : Fin 2 × ℕ => (p : ℝ) ^ bi.2) s = (p : ℝ) ^ n := by
  have hφ1 : (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) ∈ polyF (fun _ => (1 : ℝ)) 1 :=
    add_mem (X_mem_polyF _ 0) (X_mem_polyF _ 1)
  have hφ2 : (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) ∈ polyF (fun _ => (-1 : ℝ)) (-1) :=
    add_mem (X_mem_polyF _ 0) (X_mem_polyF _ 1)
  have h1 := (mem_polyF _ _ _).1 (wittStructureInt_mem p _ _ _ hφ1 n) s hs
  have h2 := (mem_polyF _ _ _).1 (wittStructureInt_mem p _ _ _ hφ2 n) s hs
  have e1 : wt (fun bi : Fin 2 × ℕ => (1 : ℝ) * (p : ℝ) ^ bi.2) s = wt (fun bi : Fin 2 × ℕ => (p : ℝ) ^ bi.2) s := by
    simp only [one_mul]
  have e2 : wt (fun bi : Fin 2 × ℕ => (-1 : ℝ) * (p : ℝ) ^ bi.2) s = -wt (fun bi : Fin 2 × ℕ => (p : ℝ) ^ bi.2) s := by
    simp only [wt, Finsupp.sum, neg_one_mul, mul_neg, Finset.sum_neg_distrib]
  rw [e1] at h1; rw [e2] at h2
  linarith

variable (p) in
/-- Under the ratio condition, `S_n^+` has `L`-weight `≤ L n`. -/
theorem wittAdd_mem (L : ℕ → ℝ) (hL : RatioOK p L) (n : ℕ) :
    wittStructureInt p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) n ∈ polyF (fun bi : Fin 2 × ℕ => L bi.2) (L n) := by
  rw [mem_polyF]
  intro s hs
  have hh := wittAdd_homog p n s hs
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hpn : (0 : ℝ) < (p : ℝ) ^ n := by positivity
  -- each variable present has index `≤ n`
  have hidx : ∀ bi ∈ s.support, bi.2 ≤ n := by
    intro bi hbi
    by_contra h
    have hle : (s bi : ℝ) * (p : ℝ) ^ bi.2 ≤ wt (fun bi : Fin 2 × ℕ => (p : ℝ) ^ bi.2) s := by
      rw [wt, Finsupp.sum]
      exact Finset.single_le_sum (f := fun t => (s t : ℝ) * (p : ℝ) ^ t.2) (fun t _ => by positivity) hbi
    have h1 : (1 : ℝ) ≤ s bi := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hbi)
    have h2 : (p : ℝ) ^ n < (p : ℝ) ^ bi.2 :=
      pow_lt_pow_right₀ (by exact_mod_cast hp.out.one_lt) (by omega)
    nlinarith
  calc wt (fun bi : Fin 2 × ℕ => L bi.2) s
      = ∑ bi ∈ s.support, (s bi : ℝ) * L bi.2 := rfl
    _ ≤ ∑ bi ∈ s.support, (s bi : ℝ) * ((p : ℝ) ^ bi.2 * (L n / (p : ℝ) ^ n)) := by
        refine Finset.sum_le_sum fun bi hbi => mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← mul_div_assoc, le_div_iff₀ hpn]
        have := hL bi.2 n (hidx bi hbi)
        linarith
    _ = wt (fun bi : Fin 2 × ℕ => (p : ℝ) ^ bi.2) s * (L n / (p : ℝ) ^ n) := by
        rw [wt, Finsupp.sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = L n := by rw [hh]; field_simp

/-! ## Sums -/

theorem intCast_mem (r : ℤ) : (r : B) ∈ Φ.F 0 := by
  have := zsmul_mem Φ.one_mem r
  rwa [zsmul_eq_mul, mul_one] at this

theorem add_at {L : ℕ → ℝ} (hL : RatioOK p L) {x y : WittVector p B} (hx : DigitsAt Φ L x) (hy : DigitsAt Φ L y) :
    DigitsAt Φ L (x + y) := by
  intro n
  rw [WittVector.add_coeff, show WittVector.wittAdd p n = wittStructureInt p (X 0 + X 1) n from rfl]
  unfold WittVector.peval
  have := aeval_mem Φ (fun r => by rw [eq_intCast]; exact intCast_mem Φ r) (fun bi : Fin 2 × ℕ => L bi.2) (L n) 1
    zero_le_one _ (wittAdd_mem p L hL n) (fun bi => ![x.coeff, y.coeff] bi.1 bi.2)
    (fun bi => by
      rw [one_mul]
      rcases bi with ⟨b, i⟩
      fin_cases b
      · exact hx i
      · exact hy i)
  rwa [one_mul] at this

theorem zero_at (L : ℕ → ℝ) : DigitsAt Φ L (0 : WittVector p B) := fun n => by
  rw [WittVector.zero_coeff]; exact zero_mem _

theorem sum_at {L : ℕ → ℝ} (hL : RatioOK p L) {α : Type*} (s : Finset α) (f : α → WittVector p B)
    (h : ∀ a ∈ s, DigitsAt Φ L (f a)) : DigitsAt Φ L (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_at Φ L
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_at Φ hL (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

omit hp in
theorem mono_at {L L' : ℕ → ℝ} (h : ∀ n, L n ≤ L' n) {x : WittVector p B} (hx : DigitsAt Φ L x) :
    DigitsAt Φ L' x := fun n => Φ.mono (h n) (hx n)

/-! ## Teichmüller and Verschiebung -/

/-- `V^k [c]` has the single digit `c`, at `k`. -/
theorem vt_coeff (k : ℕ) (c : B) (n : ℕ) :
    (WittVector.verschiebung^[k] (WittVector.teichmuller p c)).coeff n = if n = k then c else 0 := by
  by_cases h : k ≤ n
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm k j, WittVector.iterate_verschiebung_coeff]
    rcases j with _ | j
    · simp [WittVector.teichmuller_coeff_zero]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos j), if_neg (by omega)]
  · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ (by omega), if_neg (by omega)]

theorem vt_at {L : ℕ → ℝ} (k : ℕ) {c : B} (hc : c ∈ Φ.F (L k)) :
    DigitsAt Φ L (WittVector.verschiebung^[k] (WittVector.teichmuller p c)) := fun n => by
  rw [vt_coeff]
  split_ifs with h
  · rw [h]; exact hc
  · exact zero_mem _

/-- Truncation as a sum of single digits: `Σ_(i < n) V^i [x_i]`. -/
theorem trunc_eq_sum (n : ℕ) (x : WittVector p B) :
    OwnAbc.WittTaylor.trunc p n x =
      ∑ i ∈ Finset.range n, WittVector.verschiebung^[i] (WittVector.teichmuller p (x.coeff i)) := by
  induction n with
  | zero =>
    refine WittVector.ext fun j => ?_
    simp [OwnAbc.WittTaylor.trunc, WittVector.zero_coeff]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    refine WittVector.ext fun j => ?_
    rw [WittVector.coeff_add_of_disjoint]
    · simp only [OwnAbc.WittTaylor.trunc, WittVector.coeff_mk, vt_coeff]
      by_cases h1 : j < n
      · rw [if_pos h1, if_pos (by omega), if_neg (by omega), add_zero]
      · by_cases h2 : j = n
        · rw [if_neg h1, if_pos (by omega), if_pos h2, zero_add, h2]
        · rw [if_neg h1, if_neg (by omega), if_neg h2, add_zero]
    · intro k
      simp only [OwnAbc.WittTaylor.trunc, WittVector.coeff_mk, vt_coeff]
      by_cases h : k = n
      · left; rw [if_neg (by omega)]
      · right; rw [if_neg h]

/-! ## Products in characteristic `p` -/

section CharP
variable [CharP B p]

theorem frob_teich (k : ℕ) (a : B) :
    WittVector.frobenius^[k] (WittVector.teichmuller p a) = WittVector.teichmuller p (a ^ p ^ k) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.iterate_frobenius_coeff]
  rcases j with _ | j
  · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
  · rw [WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos j), WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos j),
      zero_pow (pow_ne_zero _ hp.out.ne_zero)]

/-- `V^i[a] · V^k[b] = V^(i+k)[a^(p^k) b^(p^i)]` in characteristic `p`. -/
theorem vt_mul_vt (i k : ℕ) (a b : B) :
    WittVector.verschiebung^[i] (WittVector.teichmuller p a) * WittVector.verschiebung^[k] (WittVector.teichmuller p b) =
      WittVector.verschiebung^[i + k] (WittVector.teichmuller p (a ^ p ^ k * b ^ p ^ i)) := by
  rw [WittVector.iterate_verschiebung_mul, frob_teich, frob_teich, ← map_mul]

/-- **Products.** Digits at `L` times digits at `L'` are digits at `L''`, if `p^k L i + p^i L' k ≤ L'' (i+k)`. -/
theorem mul_at {L L' L'' : ℕ → ℝ} (hL'' : RatioOK p L'')
    (hmul : ∀ i k, (p : ℝ) ^ k * L i + (p : ℝ) ^ i * L' k ≤ L'' (i + k))
    {x y : WittVector p B} (hx : DigitsAt Φ L x) (hy : DigitsAt Φ L' y) : DigitsAt Φ L'' (x * y) := by
  intro n
  -- reduce to the truncations
  have ht : WittVector.truncate (n + 1) (x * y) =
      WittVector.truncate (n + 1) (OwnAbc.WittTaylor.trunc p (n + 1) x * OwnAbc.WittTaylor.trunc p (n + 1) y) := by
    rw [map_mul, map_mul, OwnAbc.WittTaylor.truncate_trunc, OwnAbc.WittTaylor.truncate_trunc]
  rw [OwnAbc.WittTaylor.coeff_eq_of_truncate p ht (Nat.lt_succ_self n), trunc_eq_sum, trunc_eq_sum,
    Finset.sum_mul_sum]
  refine sum_at Φ hL'' _ _ (fun i _ => sum_at Φ hL'' _ _ fun k _ => ?_) n
  rw [vt_mul_vt]
  refine vt_at Φ (i + k) (Φ.mono (hmul i k) ?_)
  refine Φ.mul_mem ?_ ?_
  · have := Φ.pow_mem (hx i) (p ^ k); push_cast at this; exact this
  · have := Φ.pow_mem (hy k) (p ^ i); push_cast at this; exact this

omit [CharP B p] in
theorem one_at {L : ℕ → ℝ} (h0 : 0 ≤ L 0) : DigitsAt Φ L (1 : WittVector p B) := fun n => by
  rcases n with _ | n
  · rw [WittVector.one_coeff_zero]; exact Φ.mono h0 Φ.one_mem
  · rw [WittVector.one_coeff_eq_of_pos _ _ _ (Nat.succ_pos n)]; exact zero_mem _

theorem pow_at {L : ℕ → ℝ} (hL : RatioOK p L) (h0 : 0 ≤ L 0)
    (hmul : ∀ i k, (p : ℝ) ^ k * L i + (p : ℝ) ^ i * L k ≤ L (i + k))
    {x : WittVector p B} (hx : DigitsAt Φ L x) (e : ℕ) : DigitsAt Φ L (x ^ e) := by
  induction e with
  | zero => rw [pow_zero]; exact one_at Φ h0
  | succ e ih => rw [pow_succ]; exact mul_at Φ hL hmul ih hx

end CharP

/-! ## The levels used: `L n = λ n · p^n` -/

/-- The level `λ n · p^n`. -/
def lev (p : ℕ) (lam : ℕ → ℝ) (n : ℕ) : ℝ := lam n * (p : ℝ) ^ n

omit hp in
theorem ratioOK_lev {lam : ℕ → ℝ} (hmono : Monotone lam) : RatioOK p (lev p lam) := by
  intro i n hin
  simp only [lev]
  have := hmono hin
  have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ i * (p : ℝ) ^ n := by positivity
  nlinarith

omit hp in
theorem mul_lev {lam₁ lam₂ lam₃ : ℕ → ℝ} (h : ∀ i k, lam₁ i + lam₂ k ≤ lam₃ (i + k)) (i k : ℕ) :
    (p : ℝ) ^ k * lev p lam₁ i + (p : ℝ) ^ i * lev p lam₂ k ≤ lev p lam₃ (i + k) := by
  simp only [lev, pow_add]
  have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ i * (p : ℝ) ^ k := by positivity
  nlinarith [h i k]

end OwnAbc.Step5A
