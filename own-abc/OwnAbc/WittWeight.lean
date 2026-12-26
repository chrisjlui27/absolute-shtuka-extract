import Mathlib

/-!
# Weights of Witt-vector arithmetic

Status: **ours** (Mathlib only). The tool behind steps 3 and 5: in Witt coordinates the digit `i` of a Witt vector
carries weight `c · p^i`, and the ring operations respect this. Concretely, if the digits of `x` and `y` lie in
filtration levels `c·p^i`, then so do the digits of `x + y`, `x − y`, `−x`; and the digits of `x * y` lie in
`(c + c')·p^i`.

The reason is classical: the `n`-th ghost component `W_n = Σ p^i X_i^(p^(n−i))` has weight `p^n` when `X_i` has
weight `p^i`, and the structure polynomials are solved from the ghost components by the recursion
`p^n S_n = Φ(W_n(X), W_n(Y)) − Σ_{i<n} p^i S_i^(p^(n−i))`, which keeps every term at weight `p^n`. We prove it
over `ℚ` by strong induction on that recursion and move it to `ℤ` (supports agree).

The filtrations are abstract (`Filtration`): an increasing family of additive subgroups with `F a · F b ⊆ F (a+b)`
and `1 ∈ F 0`. The two instances we use are "all monomials have weight `≤ γ`" on a polynomial ring, and its Taylor
version on a polynomial ring over a polynomial ring.
-/

noncomputable section

namespace OwnAbc.WittWeight
open MvPolynomial

/-- A multiplicative filtration indexed by `ℝ`. -/
structure Filtration (B : Type*) [CommRing B] where
  F : ℝ → AddSubgroup B
  mono : ∀ {a b : ℝ}, a ≤ b → F a ≤ F b
  mul_mem : ∀ {a b : ℝ} {x y : B}, x ∈ F a → y ∈ F b → x * y ∈ F (a + b)
  one_mem : (1 : B) ∈ F 0

namespace Filtration
variable {B : Type*} [CommRing B] (Φ : Filtration B)

theorem pow_mem {a : ℝ} {x : B} (hx : x ∈ Φ.F a) (n : ℕ) : x ^ n ∈ Φ.F (n * a) := by
  induction n with
  | zero => simpa using Φ.one_mem
  | succ n ih =>
    rw [pow_succ]
    have := Φ.mul_mem ih hx
    rwa [show (n : ℝ) * a + a = ((n + 1 : ℕ) : ℝ) * a by push_cast; ring] at this

theorem prod_mem {ι : Type*} (s : Finset ι) (f : ι → B) (a : ι → ℝ) (h : ∀ i ∈ s, f i ∈ Φ.F (a i)) :
    ∏ i ∈ s, f i ∈ Φ.F (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one_mem
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul_mem (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sum_mem {ι : Type*} (s : Finset ι) (f : ι → B) (a : ℝ) (h : ∀ i ∈ s, f i ∈ Φ.F a) :
    ∑ i ∈ s, f i ∈ Φ.F a := AddSubgroup.sum_mem _ h

theorem mem_of_le {a b : ℝ} {x : B} (hx : x ∈ Φ.F a) (h : a ≤ b) : x ∈ Φ.F b := Φ.mono h hx

end Filtration

/-! ## The weight filtration on a polynomial ring -/

/-- The weight of a monomial. -/
def wt {σ : Type*} (w : σ → ℝ) (s : σ →₀ ℕ) : ℝ := s.sum fun t k => (k : ℝ) * w t

theorem wt_add {σ : Type*} (w : σ → ℝ) (s t : σ →₀ ℕ) : wt w (s + t) = wt w s + wt w t := by
  unfold wt; rw [Finsupp.sum_add_index'] <;> intros <;> push_cast <;> ring

theorem wt_zero {σ : Type*} (w : σ → ℝ) : wt w 0 = 0 := by simp [wt]

theorem wt_single {σ : Type*} (w : σ → ℝ) (t : σ) (k : ℕ) : wt w (Finsupp.single t k) = k * w t := by
  simp [wt]

/-- Polynomials all of whose monomials have weight `≤ γ`. -/
def polyF {σ R : Type*} [CommRing R] (w : σ → ℝ) (γ : ℝ) : AddSubgroup (MvPolynomial σ R) :=
  (restrictSupport R {s | wt w s ≤ γ}).toAddSubgroup

theorem mem_polyF {σ R : Type*} [CommRing R] (w : σ → ℝ) (γ : ℝ) (f : MvPolynomial σ R) :
    f ∈ polyF w γ ↔ ∀ s ∈ f.support, wt w s ≤ γ := by
  simp only [polyF, Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
  exact ⟨fun h s hs => h hs, fun h s hs => h s hs⟩

theorem C_mem_polyF {σ R : Type*} [CommRing R] (w : σ → ℝ) (r : R) : C r ∈ polyF (σ := σ) w 0 := by
  classical
  refine (mem_polyF _ _ _).2 fun s hs => ?_
  have := support_monomial_subset (σ := σ) (s := 0) (a := r) hs
  rw [Finset.mem_singleton] at this; rw [this, wt_zero]

/-- The weight filtration on `MvPolynomial σ R`. -/
def polyFil (σ R : Type*) [CommRing R] (w : σ → ℝ) : Filtration (MvPolynomial σ R) where
  F := polyF w
  mono h f hf := (mem_polyF _ _ f).2 fun s hs => ((mem_polyF _ _ f).1 hf s hs).trans h
  mul_mem {a b x y} hx hy := by
    classical
    refine (mem_polyF _ _ _).2 fun s hs => ?_
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.1 (support_mul x y hs)
    rw [wt_add]; exact add_le_add ((mem_polyF _ _ x).1 hx u hu) ((mem_polyF _ _ y).1 hy v hv)
  one_mem := by simpa using C_mem_polyF (σ := σ) w (1 : R)

theorem X_mem_polyF {σ R : Type*} [CommRing R] (w : σ → ℝ) (t : σ) : (X t : MvPolynomial σ R) ∈ polyF w (w t) := by
  classical
  refine (mem_polyF _ _ _).2 fun s hs => ?_
  have := support_monomial_subset (σ := σ) (s := Finsupp.single t 1) (a := (1 : R)) hs
  rw [Finset.mem_singleton] at this; rw [this, wt_single]; simp

/-! ## Evaluating a weighted polynomial on filtered elements -/

/-- If every monomial of `φ` has `v`-weight `≤ D`, and `g t` sits at level `c · v t`, then `aeval g φ` sits at
level `c · D` (for `c ≥ 0`). -/
theorem aeval_mem {B R τ : Type*} [CommRing B] [CommRing R] [Algebra R B] (Φ : Filtration B)
    (hC : ∀ r : R, algebraMap R B r ∈ Φ.F 0) (v : τ → ℝ) (D c : ℝ) (hc : 0 ≤ c) (φ : MvPolynomial τ R)
    (hφ : φ ∈ polyF v D) (g : τ → B) (hg : ∀ t, g t ∈ Φ.F (c * v t)) : aeval g φ ∈ Φ.F (c * D) := by
  classical
  rw [φ.as_sum, map_sum]
  refine Φ.sum_mem _ _ _ fun s hs' => ?_
  have hs := (mem_polyF _ _ φ).1 hφ s hs'
  rw [aeval_monomial]
  have h1 : ∏ t ∈ s.support, g t ^ s t ∈ Φ.F (∑ t ∈ s.support, (s t : ℝ) * (c * v t)) :=
    Φ.prod_mem _ _ _ fun t _ => Φ.pow_mem (hg t) _
  have h2 : ∑ t ∈ s.support, (s t : ℝ) * (c * v t) = c * wt v s := by
    rw [wt, Finsupp.sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
  rw [h2] at h1
  have h3 := Φ.mul_mem (hC (φ.coeff s)) h1
  rw [zero_add] at h3
  exact Φ.mono (mul_le_mul_of_nonneg_left hs hc) h3

/-! ## Structure polynomials -/

variable (p : ℕ) [hp : Fact p.Prime]

theorem wittPolynomial_mem {idx : Type*} (a : idx → ℝ) (b : idx) (n : ℕ) :
    rename (fun i => (b, i)) (wittPolynomial p ℚ n) ∈
      polyF (fun bi : idx × ℕ => a bi.1 * (p : ℝ) ^ bi.2) (a b * (p : ℝ) ^ n) := by
  rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
  refine (polyFil _ ℚ _).sum_mem _ _ _ fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  simp only [map_mul, map_pow, rename_C, rename_X]
  have h := (polyFil (idx × ℕ) ℚ (fun bi : idx × ℕ => a bi.1 * (p : ℝ) ^ bi.2)).mul_mem
    ((polyFil (idx × ℕ) ℚ (fun bi : idx × ℕ => a bi.1 * (p : ℝ) ^ bi.2)).pow_mem (C_mem_polyF _ (p : ℚ)) i)
    ((polyFil (idx × ℕ) ℚ _).pow_mem (X_mem_polyF _ (b, i)) (p ^ (n - i)))
  refine (polyFil _ ℚ _).mono (le_of_eq ?_) h
  simp only [zero_add]; push_cast
  rw [show a b * (p : ℝ) ^ n = a b * ((p : ℝ) ^ (n - i) * (p : ℝ) ^ i) by
    rw [← pow_add, Nat.sub_add_cancel hi']]
  ring

theorem wittStructureRat_mem {idx : Type*} (a : idx → ℝ) (D : ℝ) (Φ : MvPolynomial idx ℚ)
    (hΦ : Φ ∈ polyF a D) (n : ℕ) :
    wittStructureRat p Φ n ∈ polyF (fun bi : idx × ℕ => a bi.1 * (p : ℝ) ^ bi.2) (D * (p : ℝ) ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  set Fl := polyFil (idx × ℕ) ℚ (fun bi : idx × ℕ => a bi.1 * (p : ℝ) ^ bi.2)
  rw [wittStructureRat_rec]
  have hbind : bind₁ (fun b => rename (fun i => (b, i)) (wittPolynomial p ℚ n)) Φ ∈ Fl.F (D * (p : ℝ) ^ n) := by
    have := aeval_mem Fl (fun r => C_mem_polyF _ r) a D ((p : ℝ) ^ n) (by positivity) Φ hΦ
      (fun b => rename (fun i => (b, i)) (wittPolynomial p ℚ n))
      (fun b => by rw [mul_comm]; exact wittPolynomial_mem p a b n)
    rwa [mul_comm] at this
  have hsum : ∑ i ∈ Finset.range n, C ((p : ℚ) ^ i) * wittStructureRat p Φ i ^ p ^ (n - i) ∈
      Fl.F (D * (p : ℝ) ^ n) := by
    refine Fl.sum_mem _ _ _ fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have h := Fl.mul_mem (C_mem_polyF _ ((p : ℚ) ^ i)) (Fl.pow_mem (IH i hi') (p ^ (n - i)))
    refine Fl.mono (le_of_eq ?_) h
    simp only [zero_add]; push_cast
    rw [show D * (p : ℝ) ^ n = D * ((p : ℝ) ^ (n - i) * (p : ℝ) ^ i) by
      rw [← pow_add, Nat.sub_add_cancel hi'.le]]
    ring
  have := Fl.mul_mem (C_mem_polyF _ (1 / (p : ℚ) ^ n)) (sub_mem hbind hsum)
  rwa [zero_add] at this

theorem wittStructureInt_mem {idx : Type*} (a : idx → ℝ) (D : ℝ) (Φ : MvPolynomial idx ℤ)
    (hΦ : Φ ∈ polyF a D) (n : ℕ) :
    wittStructureInt p Φ n ∈ polyF (fun bi : idx × ℕ => a bi.1 * (p : ℝ) ^ bi.2) (D * (p : ℝ) ^ n) := by
  have hΦ' : map (Int.castRingHom ℚ) Φ ∈ polyF a D := by
    rw [mem_polyF] at hΦ ⊢
    intro s hs
    exact hΦ s (support_map_subset _ _ hs)
  have h := wittStructureRat_mem p a D _ hΦ' n
  rw [← map_wittStructureInt, mem_polyF] at h
  rw [mem_polyF]
  intro s hs
  apply h s
  rwa [support_map_of_injective _ (RingHom.injective_int (Int.castRingHom ℚ))]

/-! ## Witt vectors with filtered digits -/

/-- The digits of `x` sit at levels `c · p^i`. -/
def DigitsIn {B : Type*} [CommRing B] (Φ : Filtration B) (c : ℝ) (x : WittVector p B) : Prop :=
  ∀ i, x.coeff i ∈ Φ.F (c * (p : ℝ) ^ i)

variable {p}
variable {B : Type*} [CommRing B] (Φ : Filtration B)

theorem peval_mem {k : ℕ} (a : Fin k → ℝ) (D c : ℝ) (hc : 0 ≤ c) (φ : MvPolynomial (Fin k × ℕ) ℤ)
    (hφ : φ ∈ polyF (fun bi : Fin k × ℕ => a bi.1 * (p : ℝ) ^ bi.2) D) (x : Fin k → ℕ → B)
    (hx : ∀ b i, x b i ∈ Φ.F (c * (a b * (p : ℝ) ^ i))) : WittVector.peval φ x ∈ Φ.F (c * D) := by
  unfold WittVector.peval
  refine aeval_mem Φ (fun r => ?_) _ D c hc φ hφ _ fun bi => hx bi.1 bi.2
  rw [eq_intCast]
  have := zsmul_mem Φ.one_mem r
  rwa [zsmul_eq_mul, mul_one] at this

theorem add_mem' {c : ℝ} (hc : 0 ≤ c) {x y : WittVector p B} (hx : DigitsIn p Φ c x) (hy : DigitsIn p Φ c y) :
    DigitsIn p Φ c (x + y) := by
  intro n
  rw [WittVector.add_coeff, show WittVector.wittAdd p n = wittStructureInt p (X 0 + X 1) n from rfl]
  have hφ : (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) ∈ polyF (fun _ => (1 : ℝ)) 1 :=
    add_mem (X_mem_polyF _ 0) (X_mem_polyF _ 1)
  have := peval_mem Φ (fun _ => 1) _ c hc _ (wittStructureInt_mem p _ _ _ hφ n) ![x.coeff, y.coeff]
    (fun b i => by fin_cases b <;> simpa using (by first | exact hx i | exact hy i))
  simpa using this

theorem sub_mem' {c : ℝ} (hc : 0 ≤ c) {x y : WittVector p B} (hx : DigitsIn p Φ c x) (hy : DigitsIn p Φ c y) :
    DigitsIn p Φ c (x - y) := by
  intro n
  rw [WittVector.sub_coeff, show WittVector.wittSub p n = wittStructureInt p (X 0 - X 1) n from rfl]
  have hφ : (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) ∈ polyF (fun _ => (1 : ℝ)) 1 :=
    sub_mem (X_mem_polyF _ 0) (X_mem_polyF _ 1)
  have := peval_mem Φ (fun _ => 1) _ c hc _ (wittStructureInt_mem p _ _ _ hφ n) ![x.coeff, y.coeff]
    (fun b i => by fin_cases b <;> simpa using (by first | exact hx i | exact hy i))
  simpa using this

theorem mul_mem' {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') {x y : WittVector p B} (hx : DigitsIn p Φ c x)
    (hy : DigitsIn p Φ c' y) : DigitsIn p Φ (c + c') (x * y) := by
  intro n
  rw [WittVector.mul_coeff, show WittVector.wittMul p n = wittStructureInt p (X 0 * X 1) n from rfl]
  have hφ : (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) ∈ polyF ![c, c'] (c + c') :=
    (polyFil (Fin 2) ℤ ![c, c']).mul_mem (X_mem_polyF _ 0) (X_mem_polyF _ 1)
  have := peval_mem Φ ![c, c'] _ 1 zero_le_one _ (wittStructureInt_mem p _ _ _ hφ n) ![x.coeff, y.coeff]
    (fun b i => by fin_cases b <;> simpa using (by first | exact hx i | exact hy i))
  simpa using this

theorem zero_mem' (c : ℝ) : DigitsIn p Φ c (0 : WittVector p B) := fun i => by
  rw [WittVector.zero_coeff]; exact zero_mem _

theorem one_mem' {c : ℝ} (hc : 0 ≤ c) : DigitsIn p Φ c (1 : WittVector p B) := fun i => by
  rcases i with _ | i
  · rw [WittVector.one_coeff_zero]; exact Φ.mono (by positivity) Φ.one_mem
  · rw [WittVector.one_coeff_eq_of_pos _ _ _ (Nat.succ_pos i)]; exact zero_mem _

theorem pow_mem' {c : ℝ} (hc : 0 ≤ c) {x : WittVector p B} (hx : DigitsIn p Φ c x) (e : ℕ) :
    DigitsIn p Φ (e * c) (x ^ e) := by
  induction e with
  | zero => simpa using one_mem' Φ (le_refl 0)
  | succ e ih =>
    rw [pow_succ]
    have := mul_mem' Φ (by positivity) hc ih hx
    rwa [show (e : ℝ) * c + c = ((e + 1 : ℕ) : ℝ) * c by push_cast; ring] at this

theorem mono' {c c' : ℝ} (h : c ≤ c') {x : WittVector p B} (hx : DigitsIn p Φ c x) : DigitsIn p Φ c' x :=
  fun i => Φ.mono (mul_le_mul_of_nonneg_right h (by positivity)) (hx i)

end OwnAbc.WittWeight
