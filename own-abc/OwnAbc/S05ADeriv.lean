import OwnAbc.S05AChart

/-!
# Step 5a: derivatives along the chart (`_78`)

Status: **ours** (Mathlib + our `WittWeight`, `WittTaylor`, `S05AWitt`, `S05AUnit`, `S05ATri`, `S05AChart` + the
release's *definitions*). `step5a-math.md`, §4. Proves the release's statement `PrimeCharPCondition_78`.

`B' B = 1`, `Z = B'(t^e u, s)`, `t_0^g ∣ P(Z)`. Then `t_0^g ∣ t_0^((e+m)·mdeg I) (D_I P)(Z)`.

* **`t^e` divides `[t_0]^(e+m)` up to digit `m`.** `t = [t_0] + x` with `x ∈ V W`, so `x^(m+1) ∈ V^(m+1) W`. In any
  commutative ring `a^(e+m) ∈ ((a+x)^e, x^(m+1))` (`pow_mem_span`, a double induction:
  `x^r a^(e+1+j+1) = (a+x)·x^r a^(e+j+1) − x^(r+1) a^(e+1+j)`). So `t^e c ≡ [t_0]^(e+m)` for some `c`.
  (This replaces the memo's substitution argument for (a).)
* **Perturbation.** New Witt variables `W`, `λ = t_0^(e+m)`, `Y = [λ]·W`. Then `Z + Y = B'((t^e u, s) + B Y)` and
  `t^e u + [λ](BW)_0 ≡ t^e (u + c·(BW)_0)`: so `P(Z + Y) = Θ(P(Z))` for the substitution
  `Θ : t ↦ t, u ↦ u + c·(BW)_0, s ↦ s + [λ](BW)_1`, which fixes `t_0`. Hence `t_0^g` divides every coefficient.
* **Taylor.** `P(Z + Y) = Σ_I (D_I P)(Z)·Y^I` and `Y^I = λ^(mdeg I)·W^I`: the coefficient of `W^I` is
  `λ^(mdeg I)·(D_I P)(Z)`.
-/

noncomputable section

namespace OwnAbc.Step5A
open MvPolynomial OwnAbc.WittWeight
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.ChartVanishingPolynomial

/-! ## A ring fact -/

theorem mul_mem_next {R : Type*} [CommRing R] (a x : R) (e m : ℕ) {y : R}
    (hy : y ∈ Ideal.span {(a + x) ^ e, x ^ (m + 1)}) : (a + x) * y ∈ Ideal.span {(a + x) ^ (e + 1), x ^ (m + 1)} := by
  obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 hy
  exact Ideal.mem_span_pair.2 ⟨c, (a + x) * d, by ring⟩

theorem pow_mem_span {R : Type*} [CommRing R] (a x : R) (m : ℕ) :
    ∀ e j r, j + r = m → x ^ r * a ^ (e + j) ∈ Ideal.span {(a + x) ^ e, x ^ (m + 1)} := by
  intro e
  induction e with
  | zero =>
    intro j r _
    have h1 : (1 : R) ∈ Ideal.span {(a + x) ^ 0, x ^ (m + 1)} := by
      rw [pow_zero]; exact Ideal.subset_span (Set.mem_insert _ _)
    have := Ideal.mul_mem_left _ (x ^ r * a ^ (0 + j)) h1
    rwa [mul_one] at this
  | succ e ih =>
    intro j
    induction j with
    | zero =>
      intro r hr
      have hgen : x ^ (m + 1) * a ^ e ∈ Ideal.span {(a + x) ^ (e + 1), x ^ (m + 1)} :=
        Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      have h1 := mul_mem_next a x e m (ih 0 r hr)
      have e1 : x ^ r * a ^ (e + 1 + 0) = (a + x) * (x ^ r * a ^ (e + 0)) - x ^ (m + 1) * a ^ e := by
        rw [← hr]; ring
      rw [e1]; exact sub_mem h1 hgen
    | succ j ihj =>
      intro r hr
      have h1 := mul_mem_next a x e m (ih (j + 1) r hr)
      have h2 := ihj (r + 1) (by omega)
      have e1 : x ^ r * a ^ (e + 1 + (j + 1)) = (a + x) * (x ^ r * a ^ (e + (j + 1))) - x ^ (r + 1) * a ^ (e + 1 + j) := by
        ring
      rw [e1]; exact sub_mem h1 h2

theorem pow_eq_comb {R : Type*} [CommRing R] (a x : R) (e m : ℕ) :
    ∃ c d : R, c * (a + x) ^ e + d * x ^ (m + 1) = a ^ (e + m) := by
  have := pow_mem_span a x m e m 0 (by omega)
  rw [pow_zero, one_mul] at this
  exact Ideal.mem_span_pair.1 this

/-! ## Agreement facts -/

variable {p : ℕ} [hp : Fact p.Prime]

theorem Agree.add {B : Type*} [CommRing B] {n : ℕ} {x x' y y' : WittVector p B} (hx : Agree n x x')
    (hy : Agree n y y') : Agree n (x + y) (x' + y') := by
  rw [agree_iff] at *; rw [map_add, map_add, hx, hy]

theorem Agree.map {B C : Type*} [CommRing B] [CommRing C] (f : B →+* C) {n : ℕ} {x y : WittVector p B}
    (h : Agree n x y) : Agree n (WittVector.map f x) (WittVector.map f y) := fun i hi => by
  rw [WittVector.map_coeff, WittVector.map_coeff, h i hi]

theorem Agree.sum {B : Type*} [CommRing B] {n : ℕ} {ι : Type*} (s : Finset ι) {f g : ι → WittVector p B}
    (h : ∀ i ∈ s, Agree n (f i) (g i)) : Agree n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Agree.refl _ _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem agree_of_vIn_sub {B : Type*} [CommRing B] {n : ℕ} {y z : WittVector p B} (h : VIn n (y - z)) :
    Agree n y z := by
  rw [agree_iff]
  have h0 : WittVector.truncate n (y - z) = 0 :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, h i i.2, TruncatedWittVector.coeff_zero]
  have : y = z + (y - z) := by ring
  rw [this, map_add, h0, add_zero]

theorem VIn.pow {B : Type*} [CommRing B] [CharP B p] {k : ℕ} {x : WittVector p B} (hx : VIn k x) (n : ℕ) :
    VIn (k * n) (x ^ n) := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih => rw [pow_succ, mul_add, mul_one]; exact ih.mul hx

/-- The matrix action, `B·v`. -/
abbrev act {K S : Type} [CommRing K] [CommRing S] [Algebra K S] (B : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (v : Fin 2 → WittVector p S) : Fin 2 → WittVector p S :=
  WittVectorDegrees.arithmeticActionImpl B v

theorem act_apply {K S : Type} [CommRing K] [CommRing S] [Algebra K S] (B : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (v : Fin 2 → WittVector p S) (l : Fin 2) :
    act B v l = ∑ k, WittVector.map (algebraMap K S) (B l k) * v k := rfl

theorem Agree.act {K S : Type} [CommRing K] [CommRing S] [Algebra K S] {n : ℕ}
    (B : Matrix (Fin 2) (Fin 2) (WittVector p K)) {v v' : Fin 2 → WittVector p S} (h : ∀ k, Agree n (v k) (v' k))
    (l : Fin 2) : Agree n (act B v l) (act B v' l) := by
  rw [act_apply, act_apply]
  exact Agree.sum _ fun k _ => (Agree.refl _ _).mul (h k)

theorem map_act {K S T : Type} [CommRing K] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    (ψ : S →ₐ[K] T) (B : Matrix (Fin 2) (Fin 2) (WittVector p K)) (v : Fin 2 → WittVector p S) (l : Fin 2) :
    WittVector.map (ψ : S →+* T) (act B v l) = act B (fun k => WittVector.map (ψ : S →+* T) (v k)) l := by
  rw [act_apply, act_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]
  congr 1
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact ψ.commutes _

theorem act_add {K S : Type} [CommRing K] [CommRing S] [Algebra K S] (B : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (v w : Fin 2 → WittVector p S) : act B (v + w) = act B v + act B w :=
  Matrix.mulVec_add _ _ _

theorem act_act {K S : Type} [CommRing K] [CommRing S] [Algebra K S] {B B' : Matrix (Fin 2) (Fin 2) (WittVector p K)}
    (h : B' * B = 1) (v : Fin 2 → WittVector p S) : act B' (act B v) = v := by
  show (B'.map _).mulVec ((B.map _).mulVec v) = v
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

theorem act_teich {K S : Type} [CommRing K] [CommRing S] [Algebra K S] (B : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (c : WittVector p S) (v : Fin 2 → WittVector p S) (l : Fin 2) :
    act B (fun k => c * v k) l = c * act B v l := by
  rw [act_apply, act_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem ev_X {ι : Type} {dep : ι → ℕ} {K S : Type} [CommRing K] [CommRing S] [Algebra K S] (z : Pt p ι S)
    (v : elimInr dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 := by
  rw [OwnAbc.WittTaylor.ev_def, aeval_X]

/-! ## The divisor `c` of `[t_0]^(e+m)` -/

section Setup
variable (K : Type) [Field K] [CharP K p] (m : ℕ)

local notation "σ3" => elimInr (depInProof 3 (m + 1))
local notation "R3" => idealMvPowerSeries K (depInProof 3 (m + 1))
local notation "σ2" => elimInr (depInProof 2 (m + 1))

theorem t_dvd (e : ℕ) : ∃ c : WittVector p R3,
    Agree (m + 1) (c * id3 (p := p) (m := m) K 1 ^ e) (WittVector.teichmuller p (X (bv m 1)) ^ (e + m)) := by
  set a := WittVector.teichmuller p (X (bv m 1) : R3)
  set x := id3 (p := p) (m := m) K 1 - a
  have hx : VIn 1 x := fun i hi => by
    obtain rfl : i = 0 := by omega
    show WittVector.constantCoeff x = 0
    rw [map_sub]
    show (id3 (p := p) (m := m) K 1).coeff 0 - a.coeff 0 = 0
    rw [OwnAbc.WittTaylor.aevalIdentity_coeff, dif_pos (Nat.succ_pos m), WittVector.teichmuller_coeff_zero]
    exact sub_self _
  obtain ⟨c, d, hcd⟩ := pow_eq_comb a x e m
  refine ⟨c, (agree_of_vIn_sub ?_).symm⟩
  have h1 : a + x = id3 (p := p) (m := m) K 1 := by ring
  rw [h1] at hcd
  rw [← hcd, add_sub_cancel_left]
  have := (hx.pow (m + 1)).mul_right d
  rw [one_mul, mul_comm] at this
  exact this

/-- The ring of Taylor coefficients: polynomials over `R3` in new Witt variables `W`. -/
abbrev R3p (K : Type) [Field K] (m : ℕ) : Type :=
  idealMvPowerSeries (idealMvPowerSeries K (depInProof 3 (m + 1))) (depInProof 2 (m + 1))

/-- `R3 → R3p`, constants. -/
abbrev Cα : R3 →ₐ[K] R3p K m := IsScalarTower.toAlgHom K R3 (R3p K m)

/-- The new Witt variables. -/
abbrev Wv : Pt p (Fin 2) (R3p K m) := aevalIdentity p (depInProof 2 (m + 1)) R3

/-- `λ = t_0^(e+m)`. -/
abbrev lam (e : ℕ) : R3 := X (bv m 1) ^ (e + m)

/-- `Y = [λ]·W`. -/
def Yv (e : ℕ) : Pt p (Fin 2) (R3p K m) :=
  fun l => WittVector.teichmuller p (C (lam K m e)) * Wv (p := p) K m l

/-- The total `p`-degree `mdeg I`. -/
def mdegT (p m : ℕ) (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) : ℕ :=
  Finsupp.weight (fun v : elimInr (depInProof 2 (m + 1)) => p ^ v.1.2) I

omit [CharP K p] in
theorem mdegT_eq (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    mdegT p m I = mapDomainEqDegree p I 0 + mapDomainEqDegree p I 1 := by
  have h : (mdegT p m I : ℝ) = (mapDomainEqDegree p I 0 : ℝ) + (mapDomainEqDegree p I 1 : ℝ) := by
    rw [mapDomainEqDegree_cast, mapDomainEqDegree_cast, ← wDeg_eq, mdegT, natWeight_cast]
    congr 1; funext v; simp [wDeg]
  exact_mod_cast h

/-- **`Y^I = λ^(mdeg I)·W^I`.** -/
theorem Y_mono (e : ℕ) (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    ev K (depInProof 2 (m + 1)) (Yv (p := p) K m e) (monomial I 1) = monomial I (lam K m e ^ mdegT p m I) := by
  classical
  rw [OwnAbc.WittTaylor.ev_def, aeval_monomial, map_one, one_mul]
  have hc : ∀ v : σ2, (Yv (p := p) K m e v.1.1).coeff v.1.2 = C (lam K m e ^ p ^ v.1.2) * X v := by
    intro v
    rw [Yv, teich_mul_coeff, OwnAbc.WittTaylor.aevalIdentity_coeff, dif_pos v.2]
    simp only [lam, map_pow]
    rfl
  simp only [hc, mul_pow]
  rw [Finsupp.prod_mul, monomial_eq]
  congr 1
  rw [mdegT, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, map_prod]
  exact Finset.prod_congr rfl fun v _ => by rw [← map_pow, ← pow_mul, smul_eq_mul, mul_comm]

/-- **Taylor.** The coefficient of `W^I` in `P(Z + Y)` is `λ^(mdeg I)·(D_I P)(Z)`. -/
theorem taylor_coeff (e : ℕ) (Z : Pt p (Fin 2) R3) (P : idealMvPowerSeries K (depInProof 2 (m + 1)))
    (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) (hI : I ∈ (isRelPrimeBind p _ K P).support) :
    (ev K (depInProof 2 (m + 1)) (fun l => WittVector.map (Cα K m : R3 →+* R3p K m) (Z l) + Yv (p := p) K m e l) P).coeff I =
      ev K (depInProof 2 (m + 1)) Z (D p K I P) * lam K m e ^ mdegT p m I := by
  classical
  have h := OwnAbc.WittTaylor.ev_add_eq_sum p (depInProof 2 (m + 1)) K
    (fun l => WittVector.map (Cα K m : R3 →+* R3p K m) (Z l)) (Yv (p := p) K m e) P
  have e0 : (fun l => WittVector.map (Cα K m : R3 →+* R3p K m) (Z l)) + Yv (p := p) K m e =
    (fun l => WittVector.map (Cα K m : R3 →+* R3p K m) (Z l) + Yv (p := p) K m e l) := rfl
  rw [e0] at h
  rw [h]
  have hterm : ∀ J, ev K (depInProof 2 (m + 1)) (fun l => WittVector.map (Cα K m : R3 →+* R3p K m) (Z l)) (D p K J P) *
      ev K (depInProof 2 (m + 1)) (Yv (p := p) K m e) (monomial J 1) =
      monomial J (ev K (depInProof 2 (m + 1)) Z (D p K J P) * lam K m e ^ mdegT p m J) := fun J => by
    rw [← map_ev, Y_mono, show Cα K m (ev K (depInProof 2 (m + 1)) Z (D p K J P)) =
      C (ev K (depInProof 2 (m + 1)) Z (D p K J P)) from rfl, C_mul_monomial]
  simp only [hterm]
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' _ _ _, if_pos hI]

/-- The substitution point `Θ : s ↦ s + [λ](BW)_1, t ↦ t, u ↦ u + c·(BW)_0`. -/
def thetaPt (B : Matrix (Fin 2) (Fin 2) (WittVector p K)) (e : ℕ) (c : WittVector p R3) : Pt p (Fin 3) (R3p K m) :=
  ![WittVector.map (Cα K m : R3 →+* R3p K m) (id3 (p := p) (m := m) K 0) +
      WittVector.teichmuller p (C (lam K m e)) * act B (Wv (p := p) K m) 1,
    WittVector.map (Cα K m : R3 →+* R3p K m) (id3 (p := p) (m := m) K 1),
    WittVector.map (Cα K m : R3 →+* R3p K m) (id3 (p := p) (m := m) K 2) +
      WittVector.map (Cα K m : R3 →+* R3p K m) c * act B (Wv (p := p) K m) 0]

omit [CharP K p] in
theorem theta_agree (B : Matrix (Fin 2) (Fin 2) (WittVector p K)) (e : ℕ) (c : WittVector p R3) (l : Fin 3) :
    Agree (m + 1) (thetaPt K m B e c l)
      (WittVector.map (ev K (depInProof 3 (m + 1)) (thetaPt K m B e c) : R3 →+* R3p K m) (id3 (p := p) (m := m) K l)) := by
  intro j hj
  rw [WittVector.map_coeff, OwnAbc.WittTaylor.aevalIdentity_coeff, dif_pos hj]
  exact (ev_X (K := K) (dep := depInProof 3 (m + 1)) (thetaPt K m B e c) ⟨(l, j), hj⟩).symm

omit [CharP K p] in
theorem theta_t0 (B : Matrix (Fin 2) (Fin 2) (WittVector p K)) (e : ℕ) (c : WittVector p R3) :
    ev K (depInProof 3 (m + 1)) (thetaPt K m B e c) (X (bv m 1)) = Cα K m (X (bv m 1)) := by
  rw [ev_X]
  show (WittVector.map (Cα K m : R3 →+* R3p K m) (id3 (p := p) (m := m) K 1)).coeff 0 = _
  rw [WittVector.map_coeff, OwnAbc.WittTaylor.aevalIdentity_coeff, dif_pos (Nat.succ_pos m)]
  rfl

/-- **The perturbation is a substitution fixing `t`.** -/
theorem perturb (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (hBB : B' * B = 1) (e : ℕ) (c : WittVector p R3)
    (hc : Agree (m + 1) (c * id3 (p := p) (m := m) K 1 ^ e) (WittVector.teichmuller p (X (bv m 1)) ^ (e + m)))
    (l : Fin 2) :
    Agree (m + 1)
      (WittVector.map (Cα K m : R3 →+* R3p K m) (act B' (supportMatrix p K m e) l) + Yv (p := p) K m e l)
      (WittVector.map (ev K (depInProof 3 (m + 1)) (thetaPt K m B e c) : R3 →+* R3p K m)
        (act B' (supportMatrix p K m e) l)) := by
  set Θ := ev K (depInProof 3 (m + 1)) (thetaPt K m B e c)
  set Cm : R3 →+* R3p K m := (Cα K m : R3 →+* R3p K m)
  rw [map_act, map_act]
  have hY : Yv (p := p) K m e l = act B' (act B (Yv (p := p) K m e)) l := by rw [act_act hBB]
  rw [hY, ← Pi.add_apply (act B' _) (act B' _) l, ← act_add]
  refine Agree.act B' (fun k => ?_) l
  rw [Pi.add_apply]
  have hBY : act B (Yv (p := p) K m e) k = WittVector.teichmuller p (C (lam K m e)) * act B (Wv (p := p) K m) k :=
    act_teich B _ _ k
  rw [hBY]
  rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with rfl | rfl
  · show Agree (m + 1) (WittVector.map Cm (id3 (p := p) (m := m) K 1 ^ e * id3 (p := p) (m := m) K 2) + _)
      (WittVector.map (Θ : R3 →+* R3p K m) (id3 (p := p) (m := m) K 1 ^ e * id3 (p := p) (m := m) K 2))
    have hlam : WittVector.teichmuller p (C (lam K m e) : R3p K m) =
        WittVector.map Cm (WittVector.teichmuller p (X (bv m 1)) ^ (e + m)) := by
      symm
      rw [map_pow (WittVector.map Cm), WittVector.map_teichmuller, ← map_pow (WittVector.teichmuller p), ← map_pow]
      rfl
    have hL : WittVector.map Cm (id3 (p := p) (m := m) K 1 ^ e * id3 (p := p) (m := m) K 2) =
        WittVector.map Cm (id3 (p := p) (m := m) K 1) ^ e * WittVector.map Cm (id3 (p := p) (m := m) K 2) := by
      rw [map_mul, map_pow]
    have hR : WittVector.map (Θ : R3 →+* R3p K m) (id3 (p := p) (m := m) K 1 ^ e * id3 (p := p) (m := m) K 2) =
        WittVector.map (Θ : R3 →+* R3p K m) (id3 (p := p) (m := m) K 1) ^ e *
          WittVector.map (Θ : R3 →+* R3p K m) (id3 (p := p) (m := m) K 2) := by
      rw [map_mul, map_pow]
    rw [hlam, hL, hR]
    have h1 := (Agree.refl (m + 1) (WittVector.map Cm (id3 (p := p) (m := m) K 1) ^ e *
      WittVector.map Cm (id3 (p := p) (m := m) K 2))).add
      ((Agree.map Cm hc).symm.mul (Agree.refl (m + 1) (act B (Wv (p := p) K m) 0)))
    refine h1.trans ?_
    have e1 : WittVector.map Cm (id3 (p := p) (m := m) K 1) ^ e * WittVector.map Cm (id3 (p := p) (m := m) K 2) +
        WittVector.map Cm (c * id3 (p := p) (m := m) K 1 ^ e) * act B (Wv (p := p) K m) 0 =
        WittVector.map Cm (id3 (p := p) (m := m) K 1) ^ e * thetaPt K m B e c 2 := by
      rw [map_mul, map_pow]; show _ = _ * (_ + _); ring
    rw [e1]
    exact ((theta_agree K m B e c 1).pow e).mul (theta_agree K m B e c 2)
  · show Agree (m + 1) (WittVector.map Cm (id3 (p := p) (m := m) K 0) + _)
      (WittVector.map (Θ : R3 →+* R3p K m) (id3 (p := p) (m := m) K 0))
    exact theta_agree K m B e c 0

end Setup

/-! ## The release's `_78` -/

/-- **Derivatives along the chart** (release `PrimeCharPCondition_78`). -/
theorem deriv_own : PrimeCharPCondition_78 := by
  intro p _ K _ _ m B B' e g P I hBB hdiv
  classical
  by_cases hI : I ∈ (isRelPrimeBind p _ K P).support
  · obtain ⟨c, hc⟩ := t_dvd (p := p) K m e
    obtain ⟨q, hq⟩ := hdiv
    set Z := act B' (supportMatrix p K m e)
    have key : ev K (depInProof 2 (m + 1))
        (fun l => WittVector.map (Cα K m : _ →+* R3p K m) (Z l) + Yv (p := p) K m e l) P =
        C (X (bv m 1)) ^ g * ev K (depInProof 3 (m + 1)) (thetaPt K m B e c) q := by
      rw [ev_congr (fun l => perturb K m B B' hBB e c hc l) P, ← map_ev]
      show ev K (depInProof 3 (m + 1)) (thetaPt K m B e c) (ev K _ Z P) = _
      rw [show ev K _ Z P = X (bv m 1) ^ g * q from hq, map_mul, map_pow, theta_t0]
      rfl
    have h1 := congrArg (fun F : R3p K m => F.coeff I) key
    rw [taylor_coeff K m e Z P I hI, ← C_pow, coeff_C_mul] at h1
    show X (bv m 1) ^ g ∣ X (bv m 1) ^ ((e + m) * (mapDomainEqDegree p I 0 + mapDomainEqDegree p I 1)) * _
    rw [← mdegT_eq, pow_mul, mul_comm]
    exact ⟨_, h1⟩
  · have : D p K I P = 0 := by rw [OwnAbc.WittTaylor.D_apply]; exact Finsupp.notMem_support_iff.1 hI
    rw [this, map_zero, mul_zero]
    exact dvd_zero _

end OwnAbc.Step5A
