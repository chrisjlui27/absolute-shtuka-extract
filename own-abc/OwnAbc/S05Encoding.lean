import OwnAbc.WittTaylor
import P.AbcPolynomialMethod.AbcOverRationals.EncodingVar

/-!
# Step 5b, part 1: weights of the encoding maps

Status: **ours** (Mathlib + release *definitions*). General facts about evaluating Witt-coordinate polynomials
(weights scale with the digit levels of the point, evaluation only reads the first `n` digits, evaluation commutes
with ring maps), and the integer-polynomial version of the digit calculus: a polynomial of weighted degree `D`
evaluated at Witt vectors with digits at level `c · w` has digits at level `c · D`.
-/

noncomputable section

namespace OwnAbc.Encoding
open MvPolynomial OwnAbc.WittWeight OwnAbc.WittTaylor
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {p : ℕ} [hp : Fact p.Prime]

section General
variable {ι : Type} {dep : ι → ℕ} (K : Type) [Field K]

theorem ev_mem {S : Type} [CommRing S] [Algebra K S] (Φ : Filtration S)
    (hC : ∀ k : K, algebraMap K S k ∈ Φ.F 0) (ω : ι → ℝ) (C : ℝ) (hC0 : 0 ≤ C) (z : Pt p ι S)
    (hz : ∀ l, DigitsIn p Φ (C * (ω l * ((p : ℝ) / (p : ℝ) ^ dep l))) (z l))
    {γ : ℝ} {P : idealMvPowerSeries K dep} (hP : P ∈ polyF (wW p dep ω) γ) :
    ev K dep z P ∈ Φ.F (C * γ) :=
  aeval_mem Φ hC (wW p dep ω) γ C hC0 P hP _ fun v => by
    have := hz v.1.1 v.1.2
    refine Φ.mono (le_of_eq ?_) this
    simp only [wW, natDegreeBound]; rw [pow_succ]; ring

theorem ev_map {S S' : Type} [CommRing S] [CommRing S'] [Algebra K S] [Algebra K S'] (f : S →ₐ[K] S')
    (z : Pt p ι S) (P : idealMvPowerSeries K dep) :
    ev K dep (Pt.map (f : S →+* S') z) P = f (ev K dep z P) := by
  have : ev K dep (Pt.map (f : S →+* S') z) = f.comp (ev K dep z) := by
    apply MvPolynomial.algHom_ext; intro v
    simp [ev_def, Pt.map, WittVector.map_coeff]
  rw [this]; rfl

theorem ev_congr {S : Type} [CommRing S] [Algebra K S] {n : ℕ} {z z' : Pt p ι S}
    (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l)) (P : idealMvPowerSeries K fun _ : ι => n) :
    ev K _ z P = ev K _ z' P := by
  have : ev K (fun _ : ι => n) z = ev K _ z' := by
    apply MvPolynomial.algHom_ext; intro v
    simp only [ev_def, aeval_X]
    exact coeff_eq_of_truncate p (h v.1.1) v.2
  rw [this]

end General

section Digits
variable {B : Type*} [CommRing B] (Φ : Filtration B)

theorem intCast_digitsIn (n : ℤ) : DigitsIn p Φ 0 (n : WittVector p B) := fun i => by
  rw [zero_mul]
  have : (n : WittVector p B) = WittVector.map (Int.castRingHom B) (n : WittVector p ℤ) := (map_intCast _ n).symm
  rw [this, WittVector.map_coeff]
  have := zsmul_mem Φ.one_mem ((n : WittVector p ℤ).coeff i)
  simpa using this

theorem prod_digitsIn {κ : Type*} (s : Finset κ) (x : κ → WittVector p B) (c : κ → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i ∈ s, DigitsIn p Φ (c i) (x i)) : DigitsIn p Φ (∑ i ∈ s, c i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem' Φ (le_refl (0 : ℝ))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem' Φ (hc a) (Finset.sum_nonneg fun i _ => hc i) (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem sum_digitsIn {κ : Type*} (s : Finset κ) (x : κ → WittVector p B) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, DigitsIn p Φ c (x i)) : DigitsIn p Φ c (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem' Φ (p := p) c
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem' Φ hc (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- An integer polynomial of weighted degree `≤ D`, evaluated at Witt vectors with digits at level `c · w`, has digits
at level `c · D`. -/
theorem aeval_digitsIn {κ : Type*} (w : κ → ℝ) (hw : ∀ i, 0 ≤ w i) {c D : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ D)
    (f : MvPolynomial κ ℤ) (hf : f ∈ polyF w D) (x : κ → WittVector p B)
    (hx : ∀ i, DigitsIn p Φ (c * w i) (x i)) : DigitsIn p Φ (c * D) (aeval x f) := by
  classical
  rw [f.as_sum, map_sum]
  refine sum_digitsIn Φ _ _ (mul_nonneg hc hD) fun s hs => ?_
  have hs' := (mem_polyF _ _ f).1 hf s hs
  rw [aeval_monomial, Finsupp.prod]
  have hprod := prod_digitsIn Φ s.support (fun i => x i ^ s i) (fun i => s i * (c * w i))
    (fun i => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hc (hw i))) fun i _ =>
      pow_mem' Φ (mul_nonneg hc (hw i)) (hx i) (s i)
  have hint := intCast_digitsIn Φ (p := p) (f.coeff s)
  have := mul_mem' Φ (le_refl 0) (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg hc (hw i))) hint hprod
  rw [algebraMap_int_eq, eq_intCast]
  refine mono' Φ ?_ this
  rw [zero_add]
  have : ∑ i ∈ s.support, (s i : ℝ) * (c * w i) = c * wt w s := by
    unfold wt; rw [Finsupp.sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; exact mul_le_mul_of_nonneg_left hs' hc

end Digits

section Encoding
open Arithmetic.RationalAbc
variable (p) (K : Type) [Field K] (r m : ℕ)

/-- The encoding ring: polynomials in the Witt digits of the encoding variables. -/
abbrev RE := idealMvPowerSeries K fun _ : EncodingVar r => m + 1
/-- The identity Witt point of the encoding ring. -/
abbrev WE : Pt p (EncodingVar r) (RE K r m) := aevalIdentity p (fun _ : EncodingVar r => m + 1) K
/-- Unit-weight filtration of the encoding ring. -/
abbrev ΦE : Filtration (RE K r m) := polyFil _ K (wW p (fun _ : EncodingVar r => m + 1) 1)
/-- Unit-weight filtration on Witt polynomials in three variables. -/
abbrev Φ3 : Filtration (idealMvPowerSeries K (depInProof 3 (m + 1))) := polyFil _ K (wW p (depInProof 3 (m + 1)) 1)

/-- The digit level of a weight-one Witt variable at depth `m + 1`. -/
abbrev q : ℝ := (p : ℝ) / (p : ℝ) ^ (m + 1)

theorem q_nonneg : 0 ≤ q p m := by unfold q; positivity

theorem WE_digits (l : EncodingVar r) : DigitsIn p (ΦE p K r m) (1 * q p m) (WE p K r m l) := by
  have := aevalIdentity_digitsIn p (fun _ : EncodingVar r => m + 1) K 1 l
  simpa using this

theorem W3_digits (l : Fin 3) :
    DigitsIn p (Φ3 p K m) (1 * q p m) (aevalIdentity p (depInProof 3 (m + 1)) K l) := by
  have := aevalIdentity_digitsIn p (depInProof 3 (m + 1)) K 1 l
  simpa using this

theorem sum_succ_le (r : ℕ) : ∑ e : Fin r, (((e : ℕ) + 1 : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 := by
  have : ∀ e : Fin r, (((e : ℕ) + 1 : ℕ) : ℝ) ≤ r := fun e => by exact_mod_cast e.2
  calc ∑ e : Fin r, (((e : ℕ) + 1 : ℕ) : ℝ) ≤ ∑ _e : Fin r, (r : ℝ) := Finset.sum_le_sum fun e _ => this e
    _ = (r : ℝ) ^ 2 := by simp [sq]

theorem factorizationRelation_mem (v : Fin 3) :
    factorizationRelation r v ∈ polyF (fun _ : EncodingVar r => (1 : ℝ)) ((r : ℝ) ^ 2 + 1) := by
  set Φ := polyFil (EncodingVar r) ℤ fun _ => (1 : ℝ)
  have hX : ∀ l, (X l : MvPolynomial (EncodingVar r) ℤ) ∈ Φ.F 1 := fun l => X_mem_polyF _ l
  have hab : abcForm r v ∈ Φ.F 1 := by
    fin_cases v
    · exact hX _
    · exact hX _
    · exact add_mem (hX _) (hX _)
  have hprod := Φ.prod_mem Finset.univ (fun e : Fin r => (X (.inr (.inr (v, e))) : MvPolynomial (EncodingVar r) ℤ) ^ ((e : ℕ) + 1))
    (fun e => (((e : ℕ) + 1 : ℕ) : ℝ) * 1) fun e _ => Φ.pow_mem (hX _) _
  have h2 := Φ.mul_mem (hX (.inr (.inl v))) hprod
  have hs := sum_succ_le r
  simp only [mul_one] at h2
  refine sub_mem (Φ.mono (by nlinarith [sq_nonneg (r : ℝ)]) hab) (Φ.mono (by linarith) h2)

theorem placeCarrier_digits (v : Fin 3) :
    DigitsIn p (ΦE p K r m) (((r : ℝ) ^ 2 + 1) * q p m) (placeCarrier p K r m v) := by
  rw [mul_comm]
  exact aeval_digitsIn _ (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (q_nonneg p m) (by positivity) _
    (factorizationRelation_mem r v) _ fun l => by simpa using WE_digits p K r m l

theorem sig_cases {A : Type} [CommRing A] (v : Fin 3) (e : ℕ) (z : Fin 3 → A) (i : Fin 2) :
    (![ArithmeticProofFramework.PrimePowerModules.sig v e z 0, ArithmeticProofFramework.PrimePowerModules.sig v e z 1] :
      Fin 2 → A) i = z 1 ^ e * z 2 ∨
    (![ArithmeticProofFramework.PrimePowerModules.sig v e z 0, ArithmeticProofFramework.PrimePowerModules.sig v e z 1] :
      Fin 2 → A) i = z 0 ∨
    (![ArithmeticProofFramework.PrimePowerModules.sig v e z 0, ArithmeticProofFramework.PrimePowerModules.sig v e z 1] :
      Fin 2 → A) i = z 1 ^ e * z 2 - z 0 := by
  fin_cases v <;> fin_cases i <;> simp [ArithmeticProofFramework.PrimePowerModules.sig]

theorem sigInProof_digits (v : Fin 3) (e : ℕ) (i : Fin 2) :
    DigitsIn p (Φ3 p K m) ((e + 1) * q p m) (sigInProof p K m v e i) := by
  have hq := q_nonneg p m
  have h0 := W3_digits p K m 0
  have h1 := W3_digits p K m 1
  have h2 := W3_digits p K m 2
  rw [one_mul] at h0 h1 h2
  have hl : DigitsIn p (Φ3 p K m) ((e + 1) * q p m)
      (aevalIdentity p (depInProof 3 (m + 1)) K 1 ^ e * aevalIdentity p (depInProof 3 (m + 1)) K 2) := by
    have := mul_mem' (Φ3 p K m) (by positivity) hq (pow_mem' (Φ3 p K m) hq h1 e) h2
    exact mono' _ (le_of_eq (by ring)) this
  have h0' : DigitsIn p (Φ3 p K m) ((e + 1) * q p m) (aevalIdentity p (depInProof 3 (m + 1)) K 0) :=
    mono' _ (by nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]) h0
  have hsub := sub_mem' (Φ3 p K m) (by positivity) hl h0'
  have key : sigInProof p K m v e i = (![ArithmeticProofFramework.PrimePowerModules.sig v e
      (aevalIdentity p (depInProof 3 (m + 1)) K) 0, ArithmeticProofFramework.PrimePowerModules.sig v e
      (aevalIdentity p (depInProof 3 (m + 1)) K) 1] : Fin 2 → WittVector p _) i := rfl
  rw [key]
  rcases sig_cases v e (aevalIdentity p (depInProof 3 (m + 1)) K) i with h | h | h
  · rw [h]; exact hl
  · rw [h]; exact h0'
  · rw [h]; exact hsub

/-! ## The substitution `ψ` putting one factor `u_{v,e}` in the second slot -/

section Psi
variable (v : Fin 3) (e : Fin r)

/-- The coordinate of `(a, b)` not carrying the factorization of `abcForm v`. -/
def other : EncodingVar r := (![.inl 1, .inl 0, .inl 1] : Fin 3 → EncodingVar r) v

/-- `t₀ ↦ other`, `t₁ ↦ u_{v,e}`, `t₂ ↦ c_v ∏_{e' ≠ e} u_{v,e'}^(e'+1)`. -/
def zψ : Pt p (Fin 3) (RE K r m) :=
  ![WE p K r m (other r v), WE p K r m (.inr (.inr (v, e))),
    WE p K r m (.inr (.inl v)) * ∏ e' ∈ Finset.univ.erase e, WE p K r m (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)]

def ψ : idealMvPowerSeries K (depInProof 3 (m + 1)) →ₐ[K] RE K r m := ev K _ (zψ p K r m v e)

theorem zψ_digits (j : Fin 3) : DigitsIn p (ΦE p K r m) (((r : ℝ) ^ 2 + 1) * (1 * q p m)) (zψ p K r m v e j) := by
  have hq := q_nonneg p m
  have hW := fun l => WE_digits p K r m l
  have hr : (1 : ℝ) ≤ (r : ℝ) ^ 2 + 1 := by nlinarith [sq_nonneg (r : ℝ)]
  have h1 : ∀ l, DigitsIn p (ΦE p K r m) (((r : ℝ) ^ 2 + 1) * (1 * q p m)) (WE p K r m l) := fun l =>
    mono' _ (by nlinarith) (hW l)
  fin_cases j
  · exact h1 _
  · exact h1 _
  · have hprod := prod_digitsIn (ΦE p K r m) (Finset.univ.erase e)
      (fun e' => WE p K r m (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)) (fun e' => (((e' : ℕ) + 1 : ℕ) : ℝ) * (1 * q p m))
      (fun e' => by positivity) fun e' _ => pow_mem' _ (by positivity) (hW _) _
    have hm := mul_mem' (ΦE p K r m) (by positivity) (Finset.sum_nonneg fun e' _ => by positivity) (hW (.inr (.inl v))) hprod
    refine mono' _ ?_ hm
    have hsub : ∑ e' ∈ Finset.univ.erase e, (((e' : ℕ) + 1 : ℕ) : ℝ) ≤ ∑ e' : Fin r, (((e' : ℕ) + 1 : ℕ) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity
    have hs := sum_succ_le r
    rw [← Finset.sum_mul]
    nlinarith

theorem ψ_mem {γ : ℝ} {Q : idealMvPowerSeries K (depInProof 3 (m + 1))}
    (hQ : Q ∈ polyF (wW p (depInProof 3 (m + 1)) 1) γ) :
    ψ p K r m v e Q ∈ polyF (wW p (fun _ : EncodingVar r => m + 1) 1) (((r : ℝ) ^ 2 + 1) * γ) :=
  ev_mem K (ΦE p K r m) (fun k => C_mem_polyF _ k) 1 _ (by positivity) _
    (fun l => by simpa using zψ_digits p K r m v e l) hQ

theorem ψ_X : ψ p K r m v e (X (succPos m)) = X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ := by
  simp only [ψ, ev_def, aeval_X]
  show (zψ p K r m v e 1).coeff 0 = _
  simp [zψ, aevalIdentity_coeff]

theorem ψ_mem_span (G : ℕ) {s γ : ℝ} (hG : (G : ℝ) ≤ s) {Q : idealMvPowerSeries K (depInProof 3 (m + 1))}
    (hQ : Q ∈ submoduleInProof_101 p K m s) (hQ' : Q ∈ polyF (wW p (depInProof 3 (m + 1)) 1) γ) :
    ψ p K r m v e Q ∈ Submodule.span K {(X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ : RE K r m) ^ (p ^ m * G)} *
      submoduleDep p _ K 1 (((r : ℝ) ^ 2 + 1) * γ) := by
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun t ht => ?_
  have hts : s ≤ (t (succPos m) : ℝ) / (p : ℝ) ^ m := hQ ht
  have hpm : (0 : ℝ) < (p : ℝ) ^ m := by have := hp.out.pos; positivity
  have hle : p ^ m * G ≤ t (succPos m) := by
    have : (G : ℝ) * (p : ℝ) ^ m ≤ t (succPos m) := by
      rw [le_div_iff₀ hpm] at hts; nlinarith
    exact_mod_cast (by rw [mul_comm]; exact_mod_cast this : ((p ^ m * G : ℕ) : ℝ) ≤ t (succPos m))
  set t' := t - Finsupp.single (succPos m) (p ^ m * G)
  have htt : t = Finsupp.single (succPos m) (p ^ m * G) + t' := by
    rw [add_comm (Finsupp.single _ _) t']; exact (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hle)).symm
  have hmono : monomial t (Q.coeff t) = X (succPos m) ^ (p ^ m * G) * monomial t' (Q.coeff t) := by
    rw [← monomial_single_add, ← htt]
  rw [hmono, map_mul, map_pow, ψ_X]
  refine Submodule.mul_mem_mul (Submodule.subset_span rfl) ?_
  rw [mem_submoduleDep_iff]
  refine ψ_mem p K r m v e ((mem_polyF _ _ _).2 fun s' hs' => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset hs')]
  have h1 := (mem_polyF _ _ Q).1 hQ' t ht
  rw [htt, wt_add, wt_single] at h1
  have : 0 ≤ ((p ^ m * G : ℕ) : ℝ) * wW p (depInProof 3 (m + 1)) 1 (succPos m) := by
    unfold wW; simp only [Pi.one_apply, one_mul]; exact mul_nonneg (Nat.cast_nonneg _) (natDegreeBound_nonneg p _ _)
  linarith

end Psi

/-! ## The split `(a, b) = σ + ρ` -/

section Split
open ArithmeticProofFramework.PrimePowerModules (sig)

/-- The first two entries of `sig`. -/
abbrev sig2 {A : Type} [CommRing A] (v : Fin 3) (e : ℕ) (z : Fin 3 → A) : Fin 2 → A := ![sig v e z 0, sig v e z 1]

theorem map_sig2 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) (v : Fin 3) (e : ℕ) (z : Fin 3 → A) (i : Fin 2) :
    g (sig2 v e z i) = sig2 v e (fun j => g (z j)) i := by
  fin_cases v <;> fin_cases i <;> simp [sig]

theorem aeval_factorizationRelation {A : Type} [CommRing A] (z : EncodingVar r → A) (v : Fin 3) :
    aeval z (factorizationRelation r v) = (![z (.inl 0), z (.inl 1), z (.inl 0) + z (.inl 1)] : Fin 3 → A) v -
      z (.inr (.inl v)) * ∏ e : Fin r, z (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) := by
  fin_cases v <;> simp [factorizationRelation, abcForm, map_prod]

/-- The algebraic identity behind the split, in any commutative ring. -/
theorem split_identity {A : Type} [CommRing A] (z : EncodingVar r → A) (v : Fin 3) (e : Fin r) (i : Fin 2) :
    z (.inl i) = sig2 v ((e : ℕ) + 1) ![z (other r v), z (.inr (.inr (v, e))),
        z (.inr (.inl v)) * ∏ e' ∈ Finset.univ.erase e, z (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)] i +
      (Pi.single (M := fun _ : Fin 2 => A) ((![0, 1, 0] : Fin 3 → Fin 2) v) (aeval z (factorizationRelation r v)) :
        Fin 2 → A) i := by
  rw [aeval_factorizationRelation]
  have hprod := Finset.mul_prod_erase Finset.univ (fun e' : Fin r => z (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1))
    (Finset.mem_univ e)
  rw [← hprod]
  fin_cases v <;> fin_cases i <;> simp [sig, other, Pi.single_apply] <;> ring

theorem truncate_zψ (v : Fin 3) (e : Fin r) (j : Fin 3) (n : ℕ) (hn : n ≤ m + 1) :
    WittVector.truncate n (WittVector.map (ψ p K r m v e : _ →+* RE K r m) (aevalIdentity p (depInProof 3 (m + 1)) K j)) =
      WittVector.truncate n (zψ p K r m v e j) := by
  refine truncate_eq p n fun t ht => ?_
  rw [WittVector.map_coeff]
  simp only [aevalIdentity_coeff, dif_pos (lt_of_lt_of_le ht hn)]
  exact aeval_X (R := K) _ _

/-- **The split.** `(a, b) = ψ(sig v (e+1)) + ρ` with `ρ` the place carrier in one slot. -/
theorem split (v : Fin 3) (e : Fin r) (P : idealMvPowerSeries K (depInProof 2 (m + 1))) :
    mvPolynomialInProof_118 p K r m P =
      ev K _ (Pt.map (ψ p K r m v e : _ →+* RE K r m) (sigInProof p K m v ((e : ℕ) + 1)) +
        Pi.single ((![0, 1, 0] : Fin 3 → Fin 2) v) (placeCarrier p K r m v)) P := by
  unfold mvPolynomialInProof_118
  refine ev_congr K (n := m + 1) (fun i => ?_) P
  have hid := split_identity r (WE p K r m) v e i
  have hz : zψ p K r m v e = ![WE p K r m (other r v), WE p K r m (.inr (.inr (v, e))),
      WE p K r m (.inr (.inl v)) * ∏ e' ∈ Finset.univ.erase e, WE p K r m (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)] := rfl
  rw [← hz] at hid
  change WittVector.truncate (m + 1) (WE p K r m (.inl i)) = _
  rw [hid, Pi.add_apply, map_add, map_add]
  congr 1
  have h1 : sigInProof p K m v ((e : ℕ) + 1) i = sig2 v ((e : ℕ) + 1) (aevalIdentity p (depInProof 3 (m + 1)) K) i := rfl
  simp only [Pt.map]
  rw [h1, map_sig2, map_sig2, map_sig2]
  congr 1
  funext j
  exact (truncate_zψ p K r m v e j (m + 1) le_rfl).symm

end Split

end Encoding

end OwnAbc.Encoding
