import OwnAbc.S03Slice

/-!
# Step 3a: composition with `Ξ` (G(d) for all `d` ⇒ 3a)

Status: **ours** (Mathlib + release *definitions*). `step3-math.md`, §2.1.

Fix a derivative `P = D_L Q` with `wt_T L ≤ θ'`. Compose it with the Witt vectors `Ξ♯_l`: the integer polynomial
`Ξ_l` evaluated, in Witt arithmetic, at the generic Witt vectors `t_1, …, t_d` of length `n`, then Frobenius
`n − dep l` times. The composite `P̃` has weight `≤ e₀ N` (Witt arithmetic is isobaric: the weight filtration), it
vanishes to order `> θ` at every box point (the same count for the *order* filtration, which is the weight
filtration for the negated weights), so it is 0 by G(d); and its value at `t = z` is `P(Ξ(z))`.
-/

noncomputable section

namespace OwnAbc.Step3
open MvPolynomial OwnAbc.WittWeight OwnAbc.WittTaylor
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittCoordinateVanishing

section Digits
variable {p : ℕ} [hp : Fact p.Prime] {B : Type*} [CommRing B] (Φ : Filtration B)

/-- Witt addition keeps digits at levels `−c p^i` (orders `≥ c p^i`). -/
theorem add_mem_neg {c : ℝ} (hc : 0 ≤ c) {x y : WittVector p B} (hx : DigitsIn p Φ (-c) x)
    (hy : DigitsIn p Φ (-c) y) : DigitsIn p Φ (-c) (x + y) := by
  intro n
  rw [WittVector.add_coeff, show WittVector.wittAdd p n = wittStructureInt p (X 0 + X 1) n from rfl]
  have hφ : (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) ∈ polyF (fun _ => (-1 : ℝ)) (-1) :=
    add_mem (X_mem_polyF _ 0) (X_mem_polyF _ 1)
  have := peval_mem Φ (fun _ => -1) _ c hc _ (wittStructureInt_mem p _ _ _ hφ n) ![x.coeff, y.coeff]
    (fun b i => by
      rw [show c * (-1 * (p : ℝ) ^ i) = -c * (p : ℝ) ^ i by ring]
      fin_cases b
      · exact hx i
      · exact hy i)
  rw [show c * (-1 * (p : ℝ) ^ n) = -c * (p : ℝ) ^ n by ring] at this
  exact this

/-- Witt multiplication adds levels, of any sign. -/
theorem mul_mem_any {c c' : ℝ} {x y : WittVector p B} (hx : DigitsIn p Φ c x)
    (hy : DigitsIn p Φ c' y) : DigitsIn p Φ (c + c') (x * y) := by
  intro n
  rw [WittVector.mul_coeff, show WittVector.wittMul p n = wittStructureInt p (X 0 * X 1) n from rfl]
  have hφ : (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) ∈ polyF ![c, c'] (c + c') :=
    (polyFil (Fin 2) ℤ ![c, c']).mul_mem (X_mem_polyF _ 0) (X_mem_polyF _ 1)
  have := peval_mem Φ ![c, c'] _ 1 zero_le_one _ (wittStructureInt_mem p _ _ _ hφ n) ![x.coeff, y.coeff]
    (fun b i => by
      rw [one_mul]
      fin_cases b
      · exact hx i
      · exact hy i)
  rw [one_mul] at this
  exact this

/-- Frobenius in characteristic `p` multiplies levels by `p`. -/
theorem frobenius_mem [CharP B p] {c : ℝ} {x : WittVector p B} (hx : DigitsIn p Φ c x) :
    DigitsIn p Φ (p * c) (WittVector.frobenius x) := by
  intro i
  rw [WittVector.coeff_frobenius_charP]
  have := Φ.pow_mem (hx i) p
  rw [show ((p : ℕ) : ℝ) * (c * (p : ℝ) ^ i) = p * c * (p : ℝ) ^ i by ring] at this
  exact this

theorem frobenius_iter_mem [CharP B p] {c : ℝ} {x : WittVector p B} (hx : DigitsIn p Φ c x) (k : ℕ) :
    DigitsIn p Φ ((p : ℝ) ^ k * c) ((⇑(WittVector.frobenius (p := p) (R := B)))^[k] x) := by
  induction k with
  | zero => rw [pow_zero, one_mul]; exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_comm ((p : ℝ) ^ k) p, mul_assoc]
    exact frobenius_mem Φ ih

end Digits

section Poly
variable {p : ℕ} [hp : Fact p.Prime] {B : Type*} [CommRing B] (Φ : Filtration B)

theorem intCast_mem (r : ℤ) : DigitsIn p Φ 0 (r : WittVector p B) := by
  induction r using Int.induction_on with
  | zero => rw [Int.cast_zero]; exact zero_mem' Φ 0
  | succ k ih => rw [Int.cast_add, Int.cast_one]; exact add_mem' Φ le_rfl ih (one_mem' Φ le_rfl)
  | pred k ih => rw [Int.cast_sub, Int.cast_one]; exact sub_mem' Φ le_rfl ih (one_mem' Φ le_rfl)

/-- An integer polynomial of degree `≤ e` in Witt vectors with digits at levels `c p^i` has digits at levels
`e c p^i`. -/
theorem aeval_digits {σ : Type*} {c : ℝ} (hc : 0 ≤ c) (x : σ → WittVector p B) (hx : ∀ i, DigitsIn p Φ c (x i))
    {e : ℕ} (f : MvPolynomial σ ℤ) (hf : f.totalDegree ≤ e) : DigitsIn p Φ (e * c) (aeval x f) := by
  classical
  rw [f.as_sum, map_sum]
  have hsum : ∀ (s : Finset (σ →₀ ℕ)), (∀ m ∈ s, m ∈ f.support) →
      DigitsIn p Φ (e * c) (∑ m ∈ s, aeval x (monomial m (f.coeff m))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; rw [Finset.sum_empty]; exact zero_mem' Φ _
    | insert m s hm ih =>
      intro hs
      rw [Finset.sum_insert hm]
      refine add_mem' Φ (by positivity) ?_ (ih fun m' hm' => hs m' (Finset.mem_insert_of_mem hm'))
      have hmf := hs m (Finset.mem_insert_self _ _)
      rw [aeval_monomial, Finsupp.prod]
      have hprod : ∀ (t : Finset σ), DigitsIn p Φ ((∑ i ∈ t, m i : ℕ) * c) (∏ i ∈ t, x i ^ m i) := by
        intro t
        induction t using Finset.induction_on with
        | empty => rw [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero, zero_mul]; exact one_mem' Φ le_rfl
        | insert i t hi ih' =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi]
          have := mul_mem_any Φ (pow_mem' Φ hc (hx i) (m i)) ih'
          rw [show ((m i : ℕ) : ℝ) * c + ((∑ i ∈ t, m i : ℕ) : ℝ) * c = ((m i + ∑ i ∈ t, m i : ℕ) : ℝ) * c by
            push_cast; ring] at this
          exact this
      have h1 := mul_mem_any Φ (intCast_mem Φ (f.coeff m)) (hprod m.support)
      rw [zero_add] at h1
      have hdeg : (∑ i ∈ m.support, m i : ℕ) ≤ e := (le_totalDegree hmf).trans hf
      have h2 := mono' Φ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hdeg) hc) h1
      rw [algebraMap_int_eq, eq_intCast]
      exact h2
  exact hsum _ fun _ h => h

/-- `f(u + t) − f(u)` lies in the ideal of the `t_i`. -/
theorem aeval_add_sub_mem {σ A : Type*} [CommRing A] (f : MvPolynomial σ ℤ) (u t : σ → A) :
    aeval (u + t) f - aeval u f ∈ Ideal.span (Set.range t) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, sub_self]; exact zero_mem _
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]; exact add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul, map_mul, aeval_X, aeval_X, Pi.add_apply,
      show aeval (u + t) f * (u i + t i) - aeval u f * u i =
        (aeval (u + t) f - aeval u f) * u i + aeval (u + t) f * t i by ring]
    exact add_mem (Ideal.mul_mem_right _ _ hf) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))

/-- In the order filtration, the ideal of elements with digits of order `≥ c p^i` is an ideal. -/
theorem span_mem_neg {c : ℝ} (hc : 0 ≤ c) (hall : ∀ r : WittVector p B, DigitsIn p Φ 0 r) {σ : Type*}
    (t : σ → WittVector p B) (ht : ∀ i, DigitsIn p Φ (-c) (t i)) :
    ∀ y ∈ Ideal.span (Set.range t), DigitsIn p Φ (-c) y := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ht i
  | zero => exact zero_mem' Φ _
  | add y y' _ _ hy hy' => exact add_mem_neg Φ hc hy hy'
  | smul r y _ hy =>
    have := mul_mem_any Φ (hall r) hy
    rw [zero_add] at this
    exact this

end Poly

section Agree
variable {p : ℕ} [hp : Fact p.Prime]

/-- `wittVector_2` unfolded (by `rfl`, so that no release equation lemma is used). -/
theorem wv2_apply {K ι : Type} [CommRing K] (ω : ι → ℤ) (l : ι) :
    wittVector_2 p K ω l = ((ω l : ℤ) : WittVector p K) := rfl

/-- Ring maps commute with evaluating integer polynomials. -/
theorem ringHom_aeval {σ A A' : Type*} [CommRing A] [CommRing A'] (φ : A →+* A') (u : σ → A)
    (f : MvPolynomial σ ℤ) : φ (aeval u f) = aeval (fun i => φ (u i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, algebraMap_int_eq, algebraMap_int_eq, eq_intCast, eq_intCast, map_intCast]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf => rw [map_mul, map_mul, map_mul, hf, aeval_X, aeval_X]

/-- Digits of Frobenius powers in characteristic `p`. -/
theorem coeff_frob_iter {S : Type*} [CommRing S] [CharP S p] (x : WittVector p S) (k j : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[k] x).coeff j = x.coeff j ^ (p ^ k) := by
  induction k with
  | zero => rw [Function.iterate_zero_apply, pow_zero, pow_one]
  | succ k ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem frob_iter_intCast {S : Type*} [CommRing S] (m : ℤ) (k : ℕ) :
    (⇑(WittVector.frobenius (p := p) (R := S)))^[k] (m : WittVector p S) = m := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_intCast]

theorem frob_iter_add {S : Type*} [CommRing S] (x y : WittVector p S) (k : ℕ) :
    (⇑(WittVector.frobenius (p := p) (R := S)))^[k] (x + y) =
      (⇑(WittVector.frobenius (p := p) (R := S)))^[k] x + (⇑(WittVector.frobenius (p := p) (R := S)))^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

/-- Integer polynomials of Witt vectors that agree below `m` agree below `m`. -/
theorem aeval_agree {σ S : Type*} [CommRing S] {m : ℕ} {u u' : σ → WittVector p S}
    (h : ∀ i, ∀ j < m, (u i).coeff j = (u' i).coeff j) (f : MvPolynomial σ ℤ) :
    ∀ j < m, (aeval u f).coeff j = (aeval u' f).coeff j := by
  intro j hj
  refine coeff_eq_of_truncate p ?_ hj
  rw [ringHom_aeval, ringHom_aeval]
  congr 2
  funext i
  exact truncate_eq p m (h i)

/-- `ev` reads only the digits below the lengths. -/
theorem ev_congr_dep (K : Type) [Field K] {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S]
    {z z' : Pt p ι S} (h : ∀ l, ∀ j < dep l, (z l).coeff j = (z' l).coeff j) (P : idealMvPowerSeries K dep) :
    ev K dep z P = ev K dep z' P := by
  rw [ev_def, ev_def]
  congr 2
  funext v
  exact h v.1.1 v.1.2 v.2

end Agree

section Order
variable {K : Type} [Field K]

theorem wt_neg {σ : Type*} (w : σ → ℝ) (s : σ →₀ ℕ) : wt (fun t => -w t) s = -wt w s := by
  unfold wt; rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Substituting elements of order `≥ w_σ`** into a polynomial whose monomials have `w_σ`-weight `> θ` gives
monomials of `w_τ`-weight `> θ`. -/
theorem aeval_order {σ τ : Type*} (wσ : σ → ℝ) (wτ : τ → ℝ) {θ : ℝ} (f : MvPolynomial σ K)
    (hf : ∀ a ∈ f.support, θ < wt wσ a) (g : σ → MvPolynomial τ K)
    (hg : ∀ v, g v ∈ polyF (fun t => -wτ t) (-wσ v)) : ∀ b ∈ (aeval g f).support, θ < wt wτ b := by
  classical
  intro b hb
  rw [f.as_sum, map_sum] at hb
  obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hb)
  have hmono : (monomial a (f.coeff a) : MvPolynomial σ K) ∈ polyF (fun s => -wσ s) (-wt wσ a) := by
    rw [mem_polyF]
    intro s hs
    have := support_monomial_subset hs
    rw [Finset.mem_singleton] at this; rw [this, wt_neg]
  have := aeval_mem (polyFil τ K (fun t => -wτ t)) (fun r => by
      rw [MvPolynomial.algebraMap_eq]; exact C_mem_polyF _ r) (fun s => -wσ s) (-wt wσ a) 1 zero_le_one _ hmono g
    (fun v => by rw [one_mul]; exact hg v)
  rw [one_mul] at this
  have h1 := (mem_polyF _ _ _).1 this b hba
  rw [wt_neg] at h1
  linarith [hf a ha]

end Order

section Compose
variable {p : ℕ} [hp : Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type} {dep : ι → ℕ} {d n : ℕ}

local notation "Rd" => idealMvPowerSeries K (depInProof d n)

/-- `Ξ♯(u)`: `Ξ_l(u)` in Witt arithmetic, then Frobenius `n − dep l` times. -/
def xiS (dep : ι → ℕ) (Ξ : ι → MvPolynomial (Fin d) ℤ) {S : Type} [CommRing S] (u : Pt p (Fin d) S) : Pt p ι S :=
  fun l => (⇑(WittVector.frobenius (p := p) (R := S)))^[n - dep l] (aeval u (Ξ l))

/-- `P̃ = P(Ξ♯(t))`, with `t` the generic Witt vectors of length `n`. -/
def comp (Ξ : ι → MvPolynomial (Fin d) ℤ) (P : idealMvPowerSeries K dep) : Rd := ev K dep (xiS dep (n := n) Ξ (aevalIdentity p (depInProof d n) K)) P

omit [CharP K p] in
theorem pow_ratio {a b : ℕ} (h : a ≤ b) : (p : ℝ) ^ (b - a) * ((p : ℝ) / (p : ℝ) ^ b) = (p : ℝ) / (p : ℝ) ^ a := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have : (p : ℝ) ^ b = (p : ℝ) ^ (b - a) * (p : ℝ) ^ a := by rw [← pow_add, Nat.sub_add_cancel h]
  rw [this]; field_simp

/-- **Weight of the composite**: `≤ e₀ N`. -/
theorem comp_polyF (Ξ : ι → MvPolynomial (Fin d) ℤ) {e₀ : ℕ} (hΞ : ∀ l, (Ξ l).totalDegree ≤ e₀) (hdep : ∀ l, dep l ≤ n) {N : ℝ}
    {P : idealMvPowerSeries K dep} (hP : P ∈ polyF (wW p dep 1) N) :
    comp (p := p) (n := n) K Ξ P ∈ polyF (wW p (depInProof d n) 1) (e₀ * N) := by
  set Φ := polyFil (elimInr (depInProof d n)) K (wW p (depInProof d n) 1)
  have ht : ∀ i, DigitsIn p Φ ((p : ℝ) / (p : ℝ) ^ n) (aevalIdentity p (depInProof d n) K i) := by
    intro i
    have := aevalIdentity_digitsIn p (depInProof d n) K 1 i
    rw [Pi.one_apply, one_mul] at this
    exact this
  have hx : ∀ l, DigitsIn p Φ (e₀ * ((p : ℝ) / (p : ℝ) ^ dep l))
      (xiS dep (n := n) Ξ (aevalIdentity p (depInProof d n) K) l) := by
    intro l
    have h1 := aeval_digits Φ (by positivity) _ ht (Ξ l) (hΞ l)
    have h2 := frobenius_iter_mem Φ h1 (n - dep l)
    rw [show (p : ℝ) ^ (n - dep l) * (e₀ * ((p : ℝ) / (p : ℝ) ^ n)) =
      e₀ * ((p : ℝ) ^ (n - dep l) * ((p : ℝ) / (p : ℝ) ^ n)) by ring, pow_ratio (p := p) (hdep l)] at h2
    exact h2
  have := aeval_mem Φ (fun r => by
      rw [MvPolynomial.algebraMap_eq]; exact C_mem_polyF _ r) (wW p dep 1) N e₀ (Nat.cast_nonneg _) P hP
    (fun v : elimInr dep => (xiS dep (n := n) Ξ (aevalIdentity p (depInProof d n) K) v.1.1).coeff v.1.2)
    (fun v => by
      refine Φ.mono (le_of_eq ?_) (hx v.1.1 v.1.2)
      rw [wW, Pi.one_apply, one_mul, natDegreeBound_eq]; ring)
  exact this

/-- The generic Witt vectors specialise to `z` below `n`. -/
theorem map_ev_tW (z : Pt p (Fin d) K) (i : Fin d) :
    ∀ j < n, (WittVector.map ((ev K (depInProof d n) z : Rd →ₐ[K] K) : Rd →+* K)
      (aevalIdentity p (depInProof d n) K i)).coeff j = (z i).coeff j := by
  intro j hj
  rw [WittVector.map_coeff, aevalIdentity_coeff, dif_pos hj]
  show ev K (depInProof d n) z (X _) = _
  rw [ev_def]
  exact aeval_X _ _

/-- **The composite at an integer point**: `P̃(z) = P(Ξ(z))`. -/
theorem comp_eval (Ξ : ι → MvPolynomial (Fin d) ℤ) (hdep : ∀ l, dep l ≤ n) (z : Fin d → ℤ)
    (P : idealMvPowerSeries K dep) :
    ev K (depInProof d n) (wittVector_2 p K z) (comp (p := p) (n := n) K Ξ P) =
      ev K dep (wittVector_2 p K (fun l => eval z (Ξ l))) P := by
  rw [comp, ← Encoding.ev_map]
  apply ev_congr_dep
  intro l j hj
  have hjn : j < n := lt_of_lt_of_le hj (hdep l)
  set f : Rd →+* K := ((ev K (depInProof d n) (wittVector_2 p K z) : Rd →ₐ[K] K) : Rd →+* K)
  rw [pt_map_apply, WittVector.map_coeff, xiS, coeff_frob_iter, map_pow]
  rw [show (wittVector_2 p K (fun l => eval z (Ξ l)) l).coeff j =
      ((⇑(WittVector.frobenius (p := p) (R := K)))^[n - dep l] (wittVector_2 p K (fun l => eval z (Ξ l)) l)).coeff j
      by rw [wv2_apply, frob_iter_intCast], coeff_frob_iter]
  congr 1
  rw [← WittVector.map_coeff, ringHom_aeval]
  rw [aeval_agree (u' := wittVector_2 p K z) (fun i => map_ev_tW K (wittVector_2 p K z) i) (Ξ l) j hjn]
  congr 1
  have := ringHom_aeval (Int.castRingHom (WittVector p K)) z (Ξ l)
  exact this.symm

omit [CharP K p] in
/-- Digits of sums agree below `m` when the summands' do. -/
theorem add_agree {S : Type*} [CommRing S] {m : ℕ} {a a' b b' : WittVector p S}
    (ha : ∀ j < m, a.coeff j = a'.coeff j) (hb : ∀ j < m, b.coeff j = b'.coeff j) :
    ∀ j < m, (a + b).coeff j = (a' + b').coeff j := by
  intro j hj
  refine coeff_eq_of_truncate p ?_ hj
  rw [map_add, map_add, truncate_eq p m ha, truncate_eq p m hb]

omit [CharP K p] in
/-- The shift of the generic Witt vectors, below `n`. -/
theorem map_sh_tW (ω : Pt p (Fin d) K) (i : Fin d) :
    ∀ j < n, (WittVector.map ((algebraicIndependentEqZero (depInProof d n) K ω : Rd →ₐ[K] Rd) : Rd →+* Rd)
      (aevalIdentity p (depInProof d n) K i)).coeff j =
      ((Pt.map ((Algebra.ofId K Rd : K →ₐ[K] Rd) : K →+* Rd) ω + aevalIdentity p (depInProof d n) K) i).coeff j := by
  intro j hj
  rw [WittVector.map_coeff, aevalIdentity_coeff, dif_pos hj]
  exact sh_X K ω ⟨(i, j), hj⟩

omit [CharP K p] in
theorem ofId_intCast {S : Type} [CommRing S] [Algebra K S] (m : ℤ) :
    WittVector.map ((Algebra.ofId K S : K →ₐ[K] S) : K →+* S) ((m : WittVector p K)) = (m : WittVector p S) :=
  map_intCast _ m

/-- **The composite vanishes to order `> θ` at a box point** if `P` does at `Ξ` of it. -/
theorem comp_ord (Ξ : ι → MvPolynomial (Fin d) ℤ) (hdep : ∀ l, dep l ≤ n) (ω : Fin d → ℤ) {θ : ℝ}
    {P : idealMvPowerSeries K dep}
    (hP : P ∈ submoduleDep_4 dep K (wittVector_2 p K (fun l => eval ω (Ξ l))) 1 θ) :
    comp (p := p) (n := n) K Ξ P ∈ submoduleDep_4 (depInProof d n) K (wittVector_2 p K ω) 1 θ := by
  classical
  set y : Pt p ι K := wittVector_2 p K (fun l => eval ω (Ξ l)) with hy
  set c : K →+* Rd := ((Algebra.ofId K Rd : K →ₐ[K] Rd) : K →+* Rd) with hc
  set tW : Pt p (Fin d) Rd := aevalIdentity p (depInProof d n) K with htW
  set U : Pt p (Fin d) Rd := Pt.map c (wittVector_2 p K ω) + tW with hU
  set Ψ := polyFil (elimInr (depInProof d n)) K (fun v => -wW p (depInProof d n) 1 v)
  have hall : ∀ r : WittVector p Rd, DigitsIn p Ψ 0 r := by
    intro r i
    show r.coeff i ∈ polyF (fun v => -wW p (depInProof d n) 1 v) (0 * (p : ℝ) ^ i)
    rw [zero_mul, mem_polyF]
    intro s _
    rw [wt_neg]
    linarith [wt_nonneg' (p := p) (ι := Fin d) (n := n) s]
  have ht : ∀ i, DigitsIn p Ψ (-((p : ℝ) / (p : ℝ) ^ n)) (tW i) := by
    intro i j
    rw [htW, aevalIdentity_coeff]
    split_ifs with h
    · refine Ψ.mono (le_of_eq ?_) (X_mem_polyF (R := K) (fun v => -wW p (depInProof d n) 1 v) ⟨(i, j), h⟩)
      simp only [wW, Pi.one_apply, one_mul, natDegreeBound]; rw [pow_succ]; ring
    · exact zero_mem _
  -- `Ξ(ω + t) = Ξ(ω) + δ`, with `δ` of order `≥ p/p^n`
  have hconst : ∀ l, aeval (Pt.map c (wittVector_2 p K ω)) (Ξ l) = ((eval ω (Ξ l) : ℤ) : WittVector p Rd) := by
    intro l
    have h1 : Pt.map c (wittVector_2 p K ω) = fun i => ((ω i : ℤ) : WittVector p Rd) := by
      funext i; rw [pt_map_apply, wv2_apply, hc, ofId_intCast]
    rw [h1]
    exact (ringHom_aeval (Int.castRingHom (WittVector p Rd)) ω (Ξ l)).symm
  set δ : ι → WittVector p Rd := fun l => aeval U (Ξ l) - aeval (Pt.map c (wittVector_2 p K ω)) (Ξ l) with hδ
  have hδmem : ∀ l, DigitsIn p Ψ (-((p : ℝ) / (p : ℝ) ^ n)) (δ l) := fun l =>
    span_mem_neg Ψ (by positivity) hall tW ht _ (aeval_add_sub_mem (Ξ l) _ tW)
  set δ' : ι → WittVector p Rd := fun l => (⇑(WittVector.frobenius (p := p) (R := Rd)))^[n - dep l] (δ l) with hδ'
  have hδ'mem : ∀ l, DigitsIn p Ψ (-((p : ℝ) / (p : ℝ) ^ dep l)) (δ' l) := by
    intro l
    have := frobenius_iter_mem Ψ (hδmem l) (n - dep l)
    rw [show (p : ℝ) ^ (n - dep l) * -((p : ℝ) / (p : ℝ) ^ n) =
      -((p : ℝ) ^ (n - dep l) * ((p : ℝ) / (p : ℝ) ^ n)) by ring, pow_ratio (p := p) (hdep l)] at this
    exact this
  -- Step 1: the shifted composite is `P(Ξ(ω) + δ')`
  have hstep1 : algebraicIndependentEqZero (depInProof d n) K (wittVector_2 p K ω) (comp (p := p) (n := n) K Ξ P) =
      ev K dep (Pt.map c y + δ') P := by
    rw [comp, ← Encoding.ev_map]
    apply ev_congr_dep
    intro l j hj
    have hjn : j < n := lt_of_lt_of_le hj (hdep l)
    rw [pt_map_apply, WittVector.map_coeff, xiS, coeff_frob_iter, map_pow, ← WittVector.map_coeff, ringHom_aeval,
      aeval_agree (u' := U) (fun i => map_sh_tW K (wittVector_2 p K ω) i) (Ξ l) j hjn, ← coeff_frob_iter]
    have hUl : aeval U (Ξ l) = ((eval ω (Ξ l) : ℤ) : WittVector p Rd) + δ l := by
      rw [hδ]; simp only; rw [hconst l]; ring
    rw [hUl, frob_iter_add, frob_iter_intCast, Pi.add_apply, pt_map_apply, hy, wv2_apply, hc, ofId_intCast]
  -- Step 2: it is `g(P(Ξ(ω) + x))` with `g : x_v ↦ δ'` digits
  set g : idealMvPowerSeries K dep →ₐ[K] Rd := aeval fun v : elimInr dep => (δ' v.1.1).coeff v.1.2 with hg
  have hstep2 : ev K dep (Pt.map c y + δ') P = g (algebraicIndependentEqZero dep K y P) := by
    rw [shift_def, ← Encoding.ev_map]
    apply ev_congr_dep
    intro l j hj
    symm
    rw [pt_map_apply, Pi.add_apply, map_add, pt_map_apply, Pi.add_apply, pt_map_apply]
    refine add_agree (m := dep l) (fun j' _ => ?_) (fun j' hj' => ?_) j hj
    · rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
      exact g.commutes _
    · rw [WittVector.map_coeff, aevalIdentity_coeff, dif_pos hj']
      show g (X _) = _
      rw [hg]; exact aeval_X _ _
  -- Step 3: orders
  rw [mem_sD4_iff_support] at hP ⊢
  rw [hstep1, hstep2]
  intro b hb
  rw [asIdealEqP_eq]
  refine aeval_order (wW p dep 1) (wW p (depInProof d n) 1) _ (fun a ha => ?_) _ (fun v => ?_) b hb
  · have := hP a ha; rw [asIdealEqP_eq] at this; exact this
  · refine Ψ.mono (le_of_eq ?_) (hδ'mem v.1.1 v.1.2)
    rw [wW, Pi.one_apply, one_mul, natDegreeBound_eq]; ring

end Compose

section Final
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem wt_wW_nonneg (a : elimInr dep →₀ ℕ) : 0 ≤ wt (wW p dep 1) a :=
  Finsupp.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (by
    rw [wW, Pi.one_apply, one_mul]; exact natDegreeBound_nonneg p dep v)

/-- Order in the directions `T` gives order in all directions. -/
theorem sD4_all [DecidableEq ι] (T : Finset ι) (y : Pt p ι K) {θ : ℝ} {Q : idealMvPowerSeries K dep}
    (hQ : Q ∈ submoduleDep_4 dep K y (valuationLtOne_2 T) θ) : Q ∈ submoduleDep_4 dep K y 1 θ := by
  rw [mem_sD4_iff_support] at hQ ⊢
  intro a ha
  refine (hQ a ha).trans_le ?_
  rw [asIdealEqP_eq, asIdealEqP_eq]
  refine Finsupp.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [wW, wW, Pi.one_apply]
  refine mul_le_mul_of_nonneg_right ?_ (natDegreeBound_nonneg p dep v)
  unfold valuationLtOne_2
  split_ifs <;> norm_num

end Final

/-- **Step 3a from G(d) for all `d`**: the composition with `Ξ`. -/
theorem xi_comp (hG : ∀ d, PrimeIsAlgClosedCondition_3 d) :
    PrimeIsAlgClosedCondition arithmeticExplicitInequalities := by
  intro d n M p _ hB K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hdep hΞ hθ heN hQw hQo z
  rw [ord_iff]
  intro L hL
  set P := D p K L Q with hPdef
  rw [mem_submoduleDep_iff] at hQw
  have hPw : P ∈ polyF (wW p dep 1) N := by
    have := D_mem p dep K 1 (fun _ => zero_le_one) N Q hQw L
    refine (polyFil _ K _).mono ?_ this
    linarith [wt_wW_nonneg (p := p) L]
  have hPo : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ arithmeticExplicitInequalities d n M) →
      P ∈ submoduleDep_4 dep K (wittVector_2 p K fun l => eval ω (Ξ l)) 1 θ := by
    intro ω hω
    have h1 := ord_D K (valuationLtOne_2 T) _ (hQo ω hω) L
    exact sD4_all T _ (sD4_anti K _ _ (by linarith) h1)
  have h0 : comp (p := p) (n := n) K Ξ P = 0 := by
    refine hG d n M p hB K θ _ hθ ?_ (fun ω hω => comp_ord K Ξ hdep ω (hPo ω hω))
    rw [mem_submoduleDep_iff]
    exact (polyFil _ K _).mono heN (comp_polyF K Ξ hΞ hdep hPw)
  rw [← comp_eval K Ξ hdep z P, h0, map_zero]

end OwnAbc.Step3
