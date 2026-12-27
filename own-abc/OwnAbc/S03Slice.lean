import OwnAbc.S03G1

/-!
# Step 3a: slicing, G(1) ⇒ G(d)

Status: **ours** (Mathlib + release *definitions*). `step3-math.md`, §5 ("Slicing, as we will write it").

All Witt variables have the same length `n`. For a set `T` of Witt variables, H(T) says: a polynomial in the digits of
the variables in `T`, of weight `≤ Kφ`, vanishing to order `> |T|·φ` at the Witt points of the box `[0, B]^T` (other
coordinates 0), is 0. H(∅) is trivial, and H(T ∪ {l}) follows from H(T) and G(1) placed at the variable `l`:
* for `b` in the `T`-digits with `wt b ≤ |T|φ`, the `x^b`-coefficient (`cut`) of `Q(y(ω') + x)` is a polynomial in the
  digits of `l` of weight `≤ Kφ` vanishing to order `> φ` at each `y(z)`: so it is 0;
* hence each `x_l^a`-coefficient of `Q` vanishes to order `> |T|φ` at each `y(ω')`, and is 0 by H(T).
-/

noncomputable section

namespace OwnAbc.Step3
open MvPolynomial OwnAbc.WittWeight OwnAbc.WittTaylor
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittCoordinateVanishing

section Shift
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} {n : ℕ} (K : Type) [Field K]

local notation "Vn" => elimInr (fun _ : ι => n)
local notation "Rn" => idealMvPowerSeries K (fun _ : ι => n)

local notation "sh" y => algebraicIndependentEqZero (fun _ : ι => n) K y

theorem pt_map_apply {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (z : Pt p ι S) (l : ι) :
    Pt.map f z l = WittVector.map f (z l) := rfl

theorem sh_X (y : Pt p ι K) (v : Vn) :
    (sh y) (X v) = ((Pt.map ((Algebra.ofId K Rn : K →ₐ[K] Rn) : K →+* Rn) y + aevalIdentity p (fun _ : ι => n) K)
      v.1.1).coeff v.1.2 := by
  rw [shift_def, ev_def, aeval_X]

/-- The shift fixes the digits of a variable where the point is 0. -/
theorem sh_X_of_zero (y : Pt p ι K) (v : Vn) (hy : y v.1.1 = 0) : (sh y) (X v) = X v := by
  rw [sh_X, Pi.add_apply, pt_map_apply, hy, map_zero, zero_add, aevalIdentity_coeff, dif_pos v.2]; rfl

/-- **Shifts compose.** -/
theorem sh_sh (y y' : Pt p ι K) (Q : Rn) : (sh y) ((sh y') Q) = (sh (y' + y)) Q := by
  rw [shift_def (y := y'), ← Encoding.ev_map, shift_def (y := y' + y)]
  apply Encoding.ev_congr
  intro l
  set f : Rn →+* Rn := ((algebraicIndependentEqZero (fun _ : ι => n) K y : Rn →ₐ[K] Rn) : Rn →+* Rn) with hf
  set c : K →+* Rn := ((Algebra.ofId K Rn : K →ₐ[K] Rn) : K →+* Rn) with hc
  have h1 : WittVector.truncate n (WittVector.map f (aevalIdentity p (fun _ : ι => n) K l)) =
      WittVector.truncate n (WittVector.map c (y l) + aevalIdentity p (fun _ : ι => n) K l) := by
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, aevalIdentity_coeff,
      dif_pos i.2]
    exact sh_X K y ⟨(l, i), i.2⟩
  have h2 : f.comp c = c := RingHom.ext fun a => (algebraicIndependentEqZero (fun _ : ι => n) K y).commutes a
  simp only [pt_map_apply, Pi.add_apply, map_add]
  have h3 : WittVector.map f (WittVector.map c (y' l)) = WittVector.map c (y' l) := by
    refine WittVector.ext fun i => ?_
    rw [WittVector.map_coeff, WittVector.map_coeff, ← RingHom.comp_apply, h2]
  rw [h1, h3, map_add, add_assoc]

/-- An integer polynomial in elements of a subring lies in it. -/
theorem aeval_int_mem {R σ : Type*} [CommRing R] (S : Subring R) (f : σ → R) (hf : ∀ i, f i ∈ S)
    (P : MvPolynomial σ ℤ) : aeval f P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_int_eq, eq_intCast]; exact intCast_mem S a
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P i hP => rw [map_mul, aeval_X]; exact mul_mem hP (hf i)

/-- A `K`-polynomial in elements of a subalgebra lies in it. -/
theorem aeval_mem_sub {R σ : Type*} [CommRing R] [Algebra K R] (S : Subalgebra K R) (f : σ → R) (hf : ∀ i, f i ∈ S)
    (P : MvPolynomial σ K) : aeval f P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact S.algebraMap_mem a
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P i hP => rw [map_mul, aeval_X]; exact mul_mem hP (hf i)

/-- The shift of a digit of `l` is a polynomial in the digits of `l`. -/
theorem sh_X_mem (y : Pt p ι K) (v : Vn) : (sh y) (X v) ∈ supported K {u : Vn | u.1.1 = v.1.1} := by
  rw [sh_X, Pi.add_apply, WittVector.add_coeff]
  refine aeval_int_mem (supported K {u : Vn | u.1.1 = v.1.1}).toSubring _ (fun i => ?_) _
  obtain ⟨k, j⟩ := i
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, Function.uncurry_apply_pair, Matrix.cons_val_zero, pt_map_apply,
      WittVector.map_coeff]
    exact (supported K _).algebraMap_mem _
  · simp only [Fin.mk_one, Fin.isValue, Function.uncurry_apply_pair, Matrix.cons_val_one]
    show (aevalIdentity p (fun _ : ι => n) K v.1.1).coeff j ∈ _
    rw [aevalIdentity_coeff]
    split_ifs with h
    · exact X_mem_supported.2 rfl
    · exact zero_mem _

/-- Shifts keep polynomials in the digits of a set of variables. -/
theorem sh_mem (A : Set ι) (y : Pt p ι K) {P : Rn} (hP : P ∈ supported K {u : Vn | u.1.1 ∈ A}) :
    (sh y) P ∈ supported K {u : Vn | u.1.1 ∈ A} := by
  rw [supported_eq_range_rename] at hP
  obtain ⟨P', rfl⟩ := hP
  change (sh y) (rename Subtype.val P') ∈ _
  have : (sh y) (rename Subtype.val P') =
      aeval (fun u : {u : Vn // u ∈ {u : Vn | u.1.1 ∈ A}} => (sh y) (X u.1)) P' := by
    rw [← AlgHom.comp_apply]; congr 1; apply MvPolynomial.algHom_ext; intro u
    simp only [AlgHom.comp_apply, rename_X, aeval_X]
  rw [this]
  refine aeval_mem_sub K _ _ (fun u => ?_) P'
  have hsub : {w : Vn | w.1.1 = u.1.1.1} ⊆ {w : Vn | w.1.1 ∈ A} := by
    intro w hw
    simp only [Set.mem_setOf_eq] at hw ⊢
    rw [hw]; exact u.2
  exact supported_mono hsub (sh_X_mem K y u.1)

end Shift

section Cut
variable {ι : Type} {n : ℕ} (K : Type) [Field K] (A : Set ι)
attribute [local instance] Classical.propDecidable

local notation "Vn" => elimInr (fun _ : ι => n)
local notation "Rn" => idealMvPowerSeries K (fun _ : ι => n)

/-- The part of a monomial in the digits of `A`, and the rest. -/
def onA (s : Vn →₀ ℕ) : Vn →₀ ℕ := s.filter fun v => v.1.1 ∈ A
def offA (s : Vn →₀ ℕ) : Vn →₀ ℕ := s.filter fun v => v.1.1 ∉ A

theorem onA_add_offA (s : Vn →₀ ℕ) : onA A s + offA A s = s := by
  ext v; simp only [onA, offA, Finsupp.add_apply, Finsupp.filter_apply]; split_ifs <;> simp_all

theorem offA_off (s : Vn →₀ ℕ) : ∀ v ∈ (offA A s).support, v.1.1 ∉ A := by
  intro v hv; rw [offA, Finsupp.support_filter, Finset.mem_filter] at hv; exact hv.2

theorem onA_on (s : Vn →₀ ℕ) : ∀ v ∈ (onA A s).support, v.1.1 ∈ A := by
  intro v hv; rw [onA, Finsupp.support_filter, Finset.mem_filter] at hv; exact hv.2

/-- `Q` is a polynomial in the digits of `A` iff every monomial is. -/
theorem coeff_eq_zero_of_supported {P : Rn} (hP : P ∈ supported K {u : Vn | u.1.1 ∈ A}) {I : Vn →₀ ℕ}
    (hI : ∃ v ∈ I.support, v.1.1 ∉ A) : P.coeff I = 0 := by
  by_contra h
  obtain ⟨v, hv, hvA⟩ := hI
  exact hvA ((mem_supported.1 hP) ((mem_vars_iff_mem_support v).2 ⟨I, mem_support_iff.2 h, hv⟩))

theorem ext_supported {P P' : Rn} (hP : P ∈ supported K {u : Vn | u.1.1 ∈ A})
    (hP' : P' ∈ supported K {u : Vn | u.1.1 ∈ A})
    (h : ∀ I : Vn →₀ ℕ, (∀ v ∈ I.support, v.1.1 ∈ A) → P.coeff I = P'.coeff I) : P = P' := by
  ext I
  by_cases hI : ∀ v ∈ I.support, v.1.1 ∈ A
  · exact h I hI
  · push Not at hI
    rw [coeff_eq_zero_of_supported K A hP hI, coeff_eq_zero_of_supported K A hP' hI]

/-- The `x^b`-coefficient (`b` in the digits off `A`), a polynomial in the digits of `A`. -/
def cut (b : Vn →₀ ℕ) (Q : Rn) : Rn :=
  ∑ s ∈ Q.support, if offA A s = b then monomial (onA A s) (Q.coeff s) else 0

theorem cut_mem (b : Vn →₀ ℕ) (Q : Rn) : cut K A b Q ∈ supported K {u : Vn | u.1.1 ∈ A} := by
  refine Subalgebra.sum_mem _ fun s _ => ?_
  split_ifs
  · rw [mem_supported]
    intro v hv
    obtain ⟨d, hd, hvd⟩ := (mem_vars_iff_mem_support v).1 hv
    rw [support_monomial] at hd
    split_ifs at hd
    · simp at hd
    · rw [Finset.mem_singleton] at hd; subst hd
      rw [onA, Finsupp.support_filter, Finset.mem_filter] at hvd
      exact hvd.2
  · exact zero_mem _

theorem coeff_cut {b : Vn →₀ ℕ} (hb : ∀ v ∈ b.support, v.1.1 ∉ A) (Q : Rn) {I : Vn →₀ ℕ}
    (hI : ∀ v ∈ I.support, v.1.1 ∈ A) : (cut K A b Q).coeff I = Q.coeff (b + I) := by
  have hb0 : ∀ v : Vn, v.1.1 ∈ A → b v = 0 := fun v h => Finsupp.notMem_support_iff.1 (fun hv => hb v hv h)
  have hI0 : ∀ v : Vn, v.1.1 ∉ A → I v = 0 := fun v h => Finsupp.notMem_support_iff.1 (fun hv => h (hI v hv))
  have hon : onA A (b + I) = I := by
    ext v; rw [onA, Finsupp.filter_apply, Finsupp.add_apply]
    by_cases h : v.1.1 ∈ A
    · rw [if_pos h, hb0 v h, zero_add]
    · rw [if_neg h, hI0 v h]
  have hoff : offA A (b + I) = b := by
    ext v; rw [offA, Finsupp.filter_apply, Finsupp.add_apply]
    by_cases h : v.1.1 ∈ A
    · rw [if_neg (not_not.2 h), hb0 v h]
    · rw [if_pos h, hI0 v h, add_zero]
  rw [cut, coeff_sum]
  by_cases hs : b + I ∈ Q.support
  · rw [Finset.sum_eq_single (b + I)]
    · rw [if_pos hoff, hon, coeff_monomial, if_pos rfl]
    · intro s _ hne
      split_ifs with h1
      · rw [coeff_monomial, if_neg]
        intro h2; apply hne
        rw [← onA_add_offA A s, h2, h1, add_comm]
      · rfl
    · intro h; exact absurd hs h
  · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.1 hs]
    intro s hsQ
    split_ifs with h1
    · rw [coeff_monomial, if_neg]
      intro h2; apply hs
      rw [← onA_add_offA A s, h2, h1, add_comm] at hsQ; exact hsQ
    · rfl

theorem cut_add {b : Vn →₀ ℕ} (hb : ∀ v ∈ b.support, v.1.1 ∉ A) (P Q : Rn) :
    cut K A b (P + Q) = cut K A b P + cut K A b Q :=
  ext_supported K A (cut_mem K A b _) (add_mem (cut_mem K A b P) (cut_mem K A b Q)) fun I hI => by
    rw [coeff_cut K A hb _ hI, MvPolynomial.coeff_add, MvPolynomial.coeff_add, coeff_cut K A hb _ hI, coeff_cut K A hb _ hI]

/-- `cut` of `x^{b'}·P` with `b'` off `A` and `P` in the digits of `A`. -/
theorem cut_monomial_mul {b b' : Vn →₀ ℕ} (hb : ∀ v ∈ b.support, v.1.1 ∉ A) (hb' : ∀ v ∈ b'.support, v.1.1 ∉ A)
    (a : K) {P : Rn} (hP : P ∈ supported K {u : Vn | u.1.1 ∈ A}) :
    cut K A b (monomial b' a * P) = if b' = b then a • P else 0 := by
  have hm : (if b' = b then a • P else 0) ∈ supported K {u : Vn | u.1.1 ∈ A} := by
    split_ifs
    · exact Subalgebra.smul_mem _ hP a
    · exact zero_mem _
  refine ext_supported K A (cut_mem K A b _) hm fun I hI => ?_
  have hb0 : ∀ v : Vn, v.1.1 ∈ A → b v = 0 := fun v h => Finsupp.notMem_support_iff.1 (fun hv => hb v hv h)
  have hb'0 : ∀ v : Vn, v.1.1 ∈ A → b' v = 0 := fun v h => Finsupp.notMem_support_iff.1 (fun hv => hb' v hv h)
  have hI0 : ∀ v : Vn, v.1.1 ∉ A → I v = 0 := fun v h => Finsupp.notMem_support_iff.1 (fun hv => h (hI v hv))
  rw [coeff_cut K A hb _ hI, coeff_monomial_mul']
  split_ifs with h1 h2 h2
  · subst h2
    rw [add_tsub_cancel_left, coeff_smul, smul_eq_mul]
  · -- `b' ≤ b + I` but `b' ≠ b`: the quotient has a digit off `A`
    rw [coeff_eq_zero_of_supported K A hP, mul_zero]
    · rfl
    have hle : ∀ v, b' v ≤ b v := by
      intro v
      by_cases h : v.1.1 ∈ A
      · rw [hb'0 v h]; exact Nat.zero_le _
      · have := h1 v; rw [Finsupp.add_apply, hI0 v h, add_zero] at this; exact this
    obtain ⟨v, hv⟩ : ∃ v, b' v ≠ b v := by
      by_contra hall; push Not at hall; exact h2 (Finsupp.ext hall)
    have hvA : v.1.1 ∉ A := fun h => hv (by rw [hb'0 v h, hb0 v h])
    refine ⟨v, ?_, hvA⟩
    rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.add_apply, hI0 v hvA, add_zero]
    have := hle v; omega
  · exfalso; apply h1; subst h2; exact le_self_add
  · rfl

end Cut

section Commute
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} {n : ℕ} (K : Type) [Field K] (A : Set ι)
attribute [local instance] Classical.propDecidable

local notation "Vn" => elimInr (fun _ : ι => n)
local notation "Rn" => idealMvPowerSeries K (fun _ : ι => n)
local notation "sh" y => algebraicIndependentEqZero (fun _ : ι => n) K y

/-- A shift that is zero off `A` fixes monomials in the digits off `A`. -/
theorem sh_monomial_off {y : Pt p ι K} (hy : ∀ i, i ∉ A → y i = 0) {s : Vn →₀ ℕ}
    (hs : ∀ v ∈ s.support, v.1.1 ∉ A) (c : K) : (sh y) (monomial s c) = monomial s c := by
  rw [monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, map_finsuppProd]
  congr 1
  refine Finsupp.prod_congr fun v hv => ?_
  rw [map_pow, sh_X_of_zero K _ v (hy _ (hs v hv))]

/-- **Cutting commutes with shifts that are zero off `A`.** -/
theorem cut_sh {y : Pt p ι K} (hy : ∀ i, i ∉ A → y i = 0) {b : Vn →₀ ℕ} (hb : ∀ v ∈ b.support, v.1.1 ∉ A)
    (P : Rn) : cut K A b ((sh y) P) = (sh y) (cut K A b P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    have hoff : ∀ v ∈ (offA A s).support, v.1.1 ∉ A := by
      intro v hv; rw [offA, Finsupp.support_filter, Finset.mem_filter] at hv; exact hv.2
    have hon : (monomial (onA A s) (1 : K) : Rn) ∈ supported K {u : Vn | u.1.1 ∈ A} := by
      rw [mem_supported]
      intro v hv
      obtain ⟨d, hd, hvd⟩ := (mem_vars_iff_mem_support v).1 hv
      have := support_monomial_subset hd
      rw [Finset.mem_singleton] at this; subst this
      rw [onA, Finsupp.support_filter, Finset.mem_filter] at hvd
      exact hvd.2
    have hsplit : (monomial s c : Rn) = monomial (offA A s) c * monomial (onA A s) 1 := by
      rw [monomial_mul_monomial, mul_one, add_comm, onA_add_offA]
    rw [hsplit, map_mul, sh_monomial_off K A hy hoff, cut_monomial_mul K A hb hoff c (sh_mem K A y hon),
      cut_monomial_mul K A hb hoff c hon]
    split_ifs
    · rw [map_smul]
    · rw [map_zero]
  | add P Q hP hQ => rw [map_add, cut_add K A hb, cut_add K A hb, hP, hQ, map_add]

end Commute

section Weights
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} {n : ℕ} (K : Type) [Field K] (A : Set ι)
attribute [local instance] Classical.propDecidable

local notation "Vn" => elimInr (fun _ : ι => n)
local notation "Rn" => idealMvPowerSeries K (fun _ : ι => n)
local notation "sh" y => algebraicIndependentEqZero (fun _ : ι => n) K y
local notation "w1" => wW p (fun _ : ι => n) 1

theorem w1_nonneg (v : Vn) : 0 ≤ (w1) v := by
  rw [wW, Pi.one_apply, one_mul]; exact natDegreeBound_nonneg p (fun _ : ι => n) v

theorem wt_nonneg' (s : Vn →₀ ℕ) : 0 ≤ wt (w1) s :=
  Finsupp.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (w1_nonneg (p := p) v)

theorem eq_zero_of_polyF_neg {γ : ℝ} (hγ : γ < 0) {P : Rn} (hP : P ∈ polyF (w1) γ) : P = 0 := by
  by_contra h
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 h
  exact absurd (((mem_polyF _ _ _).1 hP s (mem_support_iff.2 hs)).trans_lt hγ) (not_lt.2 (wt_nonneg' (p := p) s))

/-- Shifts keep the weight bound. -/
theorem sh_polyF (y : Pt p ι K) {γ : ℝ} {Q : Rn} (hQ : Q ∈ polyF (w1) γ) : (sh y) Q ∈ polyF (w1) γ := by
  refine (mem_polyF _ _ _).2 fun L hL => ?_
  by_contra hlt
  rw [not_le] at hlt
  have h0 : D p K L Q = 0 :=
    eq_zero_of_polyF_neg K (by linarith) (D_mem p _ K 1 (fun _ => zero_le_one) γ Q hQ L)
  exact (mem_support_iff.1 hL) (by rw [coeff_shift K y Q L, h0, map_zero])

/-- Cutting keeps the weight bound. -/
theorem cut_polyF {b : Vn →₀ ℕ} (hb : ∀ v ∈ b.support, v.1.1 ∉ A) {γ : ℝ} {Q : Rn} (hQ : Q ∈ polyF (w1) γ) :
    cut K A b Q ∈ polyF (w1) γ := by
  refine (mem_polyF _ _ _).2 fun I hI => ?_
  have hIA : ∀ v ∈ I.support, v.1.1 ∈ A := by
    by_contra h; push Not at h
    exact (mem_support_iff.1 hI) (coeff_eq_zero_of_supported K A (cut_mem K A b Q) h)
  have := mem_support_iff.1 hI
  rw [coeff_cut K A hb Q hIA] at this
  have h1 := (mem_polyF _ _ _).1 hQ _ (mem_support_iff.2 this)
  rw [wt_add] at h1
  linarith [wt_nonneg' (p := p) (n := n) b]

end Weights

section Place
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} {n : ℕ} (K : Type) [Field K]
attribute [local instance] Classical.propDecidable

local notation "Vn" => elimInr (fun _ : ι => n)
local notation "Rn" => idealMvPowerSeries K (fun _ : ι => n)
local notation "V1" => elimInr (depInProof 1 n)
local notation "R1" => idealMvPowerSeries K (depInProof 1 n)
local notation "w1" => wW p (fun _ : ι => n) 1

/-- The one-variable digits placed at the variable `l`. -/
def emb (l : ι) (v : V1) : Vn := ⟨(l, v.1.2), v.2⟩

theorem emb_injective (l : ι) : Function.Injective (emb (n := n) l) := by
  intro v v' h
  have h2 : v.1.2 = v'.1.2 := congrArg (fun u : Vn => u.1.2) h
  exact Subtype.ext (Prod.ext (Subsingleton.elim _ _) h2)

theorem w1_emb (l : ι) (v : V1) : (w1) (emb l v) = wW p (depInProof 1 n) 1 v := by
  simp only [wW, Pi.one_apply, one_mul, natDegreeBound, emb]

theorem wt_emb (l : ι) (a : V1 →₀ ℕ) : wt (w1) (Finsupp.mapDomain (emb l) a) = wt (wW p (depInProof 1 n) 1) a := by
  unfold wt
  rw [Finsupp.sum_mapDomain_index (fun _ => by rw [Nat.cast_zero, zero_mul]) (fun _ _ _ => by push_cast; ring)]
  exact Finsupp.sum_congr fun v _ => by rw [w1_emb]

/-- Shifting commutes with placing at `l`. -/
theorem rename_sh (l : ι) (y : Pt p ι K) (z : Pt p (Fin 1) K) (hyz : ∀ i, z i = y l) (R : R1) :
    rename (emb l) (algebraicIndependentEqZero (depInProof 1 n) K z R) =
      algebraicIndependentEqZero (fun _ : ι => n) K y (rename (emb l) R) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro v
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, sh_X, sh_X]
  show rename (emb l) (((Pt.map ((Algebra.ofId K R1 : K →ₐ[K] R1) : K →+* R1) z +
      aevalIdentity p (depInProof 1 n) K) v.1.1).coeff v.1.2) =
    ((Pt.map ((Algebra.ofId K Rn : K →ₐ[K] Rn) : K →+* Rn) y + aevalIdentity p (fun _ : ι => n) K) l).coeff v.1.2
  rw [Pi.add_apply, Pi.add_apply]
  have hmap : ∀ x : WittVector p R1, ∀ j, rename (emb (n := n) l) (x.coeff j) =
      (WittVector.map ((rename (emb (n := n) l)).toRingHom : R1 →+* Rn) x).coeff j := by
    intro x j; rw [WittVector.map_coeff]; rfl
  rw [hmap, map_add]
  have h1 : WittVector.map ((rename (emb (n := n) l)).toRingHom : R1 →+* Rn)
      (Pt.map ((Algebra.ofId K R1 : K →ₐ[K] R1) : K →+* R1) z v.1.1) =
      Pt.map ((Algebra.ofId K Rn : K →ₐ[K] Rn) : K →+* Rn) y l := by
    refine WittVector.ext fun j => ?_
    rw [pt_map_apply, pt_map_apply, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff, hyz]
    exact AlgHom.commutes (rename (emb (n := n) l)) _
  have h2 : WittVector.map ((rename (emb (n := n) l)).toRingHom : R1 →+* Rn)
      (aevalIdentity p (depInProof 1 n) K v.1.1) = aevalIdentity p (fun _ : ι => n) K l := by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff, aevalIdentity_coeff, aevalIdentity_coeff]
    split_ifs with h
    · exact rename_X _ _
    · exact map_zero _
  rw [h1, h2]

/-- **G(1) placed at the variable `l`.** -/
theorem g1_at [DecidableEq ι] (hG1 : Arithmetic.WittCoordinateVanishing.PrimeIsAlgClosedCondition_3 1) {M : ℕ}
    (hB : Arithmetic.WittCoordinateVanishing.arithmeticExplicitInequalities 1 n M < p) [IsAlgClosed K] [CharP K p]
    {θ : ℝ} (hθ : 0 < θ) (l : ι) {R : Rn} (hRl : R ∈ supported K {u : Vn | u.1.1 ∈ ({l} : Set ι)})
    (hRw : R ∈ polyF (w1) (M * θ))
    (hRo : ∀ z : ℤ, 0 ≤ z → z ≤ Arithmetic.WittCoordinateVanishing.arithmeticExplicitInequalities 1 n M →
      R ∈ submoduleDep_4 (fun _ : ι => n) K (wittVector_2 p K (Pi.single l z)) 1 θ) : R = 0 := by
  rw [supported_eq_range_rename] at hRl
  obtain ⟨R'', hR''⟩ := hRl
  set R' : R1 := rename (fun u : {u : Vn // u ∈ {u : Vn | u.1.1 ∈ ({l} : Set ι)}} =>
    (⟨((0 : Fin 1), u.1.1.2), u.1.2⟩ : V1)) R'' with hR'def
  have hR : R = rename (emb l) R' := by
    rw [← hR'', hR'def]
    erw [rename_rename]
    show rename _ R'' = rename _ R''
    congr 2
    funext u
    exact Subtype.ext (Prod.ext (u.2 : u.1.1.1 ∈ ({l} : Set ι)) rfl)
  rw [hR]
  suffices h : R' = 0 by rw [h, map_zero]
  rw [hR] at hRw hRo
  refine hG1 n M p hB K θ R' hθ ?_ ?_
  · rw [mem_submoduleDep_iff, mem_polyF]
    intro s hs
    have h1 := (mem_polyF _ _ _).1 hRw (Finsupp.mapDomain (emb l) s)
      (by rw [mem_support_iff, coeff_rename_mapDomain _ (emb_injective l)]; exact mem_support_iff.1 hs)
    rw [wt_emb] at h1; exact h1
  · intro ω hω
    have hy := hRo (ω 0) (hω 0).1 (by
      have := (hω 0).2
      unfold Arithmetic.WittCoordinateVanishing.arithmeticExplicitInequalities at this ⊢
      exact this)
    rw [mem_sD4_iff_support] at hy ⊢
    intro a ha
    have hyz : ∀ i, wittVector_2 p K ω i = wittVector_2 p K (Pi.single l (ω 0)) l := by
      intro i
      rw [Subsingleton.elim i 0]
      simp only [wittVector_2, Pi.single_eq_same]
    have h1 := hy (Finsupp.mapDomain (emb l) a) (by
      rw [← rename_sh K l _ _ hyz, mem_support_iff, coeff_rename_mapDomain _ (emb_injective l)]
      exact mem_support_iff.1 ha)
    rw [asIdealEqP_eq, wt_emb] at h1
    rw [asIdealEqP_eq]; exact h1

end Place

section Induction
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} {n : ℕ} (K : Type) [Field K] [DecidableEq ι]
attribute [local instance] Classical.propDecidable

local notation "Vn" => elimInr (fun _ : ι => n)
local notation "Rn" => idealMvPowerSeries K (fun _ : ι => n)
local notation "sh" y => algebraicIndependentEqZero (fun _ : ι => n) K y
local notation "w1" => wW p (fun _ : ι => n) 1
local notation "wpt" ω => wittVector_2 p K ω

omit [DecidableEq ι] in
theorem on_of_supported {A : Set ι} {P : Rn} (hP : P ∈ supported K {u : Vn | u.1.1 ∈ A}) {s : Vn →₀ ℕ}
    (hs : s ∈ P.support) : ∀ v ∈ s.support, v.1.1 ∈ A := by
  by_contra h; push Not at h
  exact (mem_support_iff.1 hs) (coeff_eq_zero_of_supported K A hP h)

omit [DecidableEq ι] in
theorem wpt_add (ω ω' : ι → ℤ) : ((wpt ω) + (wpt ω') : Pt p ι K) = wpt (ω + ω') := by
  funext i; simp only [Pi.add_apply, wittVector_2, Int.cast_add]

theorem wpt_single_off (l : ι) (z : ℤ) : ∀ i, i ∉ ({l} : Set ι) → (wpt (Pi.single l z)) i = 0 := by
  intro i hi
  rw [Set.mem_singleton_iff] at hi
  simp only [wittVector_2, Pi.single_eq_of_ne hi, Int.cast_zero]

omit [DecidableEq ι] in
theorem wpt_off {T : Finset ι} {ω : ι → ℤ} (hω : ∀ i, i ∉ T → ω i = 0) :
    ∀ i, i ∉ (T : Set ι) → (wpt ω) i = 0 := by
  intro i hi
  simp only [wittVector_2, hω i hi, Int.cast_zero]

/-- **The slicing induction** H(T). -/
theorem slice_ind (hG1 : PrimeIsAlgClosedCondition_3 1) {Mw : ℕ}
    (hB : arithmeticExplicitInequalities 1 n Mw < p) [IsAlgClosed K] [CharP K p] {φ : ℝ} (hφ : 0 < φ)
    (T : Finset ι) : ∀ Q : Rn, Q ∈ supported K {u : Vn | u.1.1 ∈ (T : Set ι)} → Q ∈ polyF (w1) (Mw * φ) →
      (∀ ω : ι → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ arithmeticExplicitInequalities 1 n Mw) → (∀ i, i ∉ T → ω i = 0) →
        Q ∈ submoduleDep_4 (fun _ : ι => n) K (wpt ω) 1 (T.card * φ)) → Q = 0 := by
  induction T using Finset.induction_on with
  | empty =>
    intro Q hQs _ hQo
    rw [Finset.coe_empty] at hQs
    have hs : {u : Vn | u.1.1 ∈ (∅ : Set ι)} = ∅ := by ext u; simp
    rw [hs, supported_empty, Algebra.mem_bot] at hQs
    obtain ⟨c, rfl⟩ := hQs
    have := hQo 0 (fun _ => ⟨le_refl _, Nat.cast_nonneg _⟩) (fun _ _ => rfl)
    rw [Finset.card_empty, Nat.cast_zero, zero_mul, MvPolynomial.algebraMap_eq] at this
    rw [C_eq_zero_of_ord K 1 _ (le_refl 0) this, map_zero]
  | @insert l T hl ih =>
    intro Q hQs hQw hQo
    have hlT : ∀ v : Vn, v.1.1 ∈ (T : Set ι) → v.1.1 ∉ ({l} : Set ι) := by
      intro v hv h; rw [Set.mem_singleton_iff] at h; rw [h] at hv; exact hl hv
    -- Claim A: the `x^I`-coefficients (`I` in the `T`-digits, low weight) of `Q(y(ω) + x)` vanish.
    have hA : ∀ ω : ι → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ arithmeticExplicitInequalities 1 n Mw) → (∀ i, i ∉ T → ω i = 0) →
        ∀ I : Vn →₀ ℕ, (∀ v ∈ I.support, v.1.1 ∈ (T : Set ι)) → wt (w1) I ≤ T.card * φ →
        cut K {l} I ((sh (wpt ω)) Q) = 0 := by
      intro ω hωB hωT I hIT hIw
      have hIl : ∀ v ∈ I.support, v.1.1 ∉ ({l} : Set ι) := fun v hv => hlT v (hIT v hv)
      refine g1_at K hG1 hB hφ l (cut_mem K {l} I _) (cut_polyF K {l} hIl (sh_polyF K _ hQw)) ?_
      intro z hz0 hzB
      rw [mem_sD4_iff_support]
      intro a ha
      rw [← cut_sh K {l} (wpt_single_off K l z) hIl, sh_sh, wpt_add] at ha
      have haA := on_of_supported K (cut_mem K {l} I _) ha
      rw [mem_support_iff, coeff_cut K {l} hIl _ haA] at ha
      have hω' : ∀ i, 0 ≤ (ω + Pi.single l z : ι → ℤ) i ∧ (ω + Pi.single l z : ι → ℤ) i ≤ arithmeticExplicitInequalities 1 n Mw := by
        intro i
        rw [Pi.add_apply]
        by_cases hi : i = l
        · subst hi; rw [hωT i hl, Pi.single_eq_same, zero_add]; exact ⟨hz0, hzB⟩
        · rw [Pi.single_eq_of_ne hi, add_zero]; exact hωB i
      have hωT' : ∀ i, i ∉ insert l T → (ω + Pi.single l z : ι → ℤ) i = 0 := by
        intro i hi
        rw [Finset.mem_insert, not_or] at hi
        rw [Pi.add_apply, hωT i hi.2, Pi.single_eq_of_ne hi.1, add_zero]
      have h1 := (mem_sD4_iff_support _ _ _ _ _).1 (hQo _ hω' hωT') (I + a) (mem_support_iff.2 ha)
      rw [asIdealEqP_eq, wt_add, Finset.card_insert_of_notMem hl] at h1
      rw [asIdealEqP_eq]
      push_cast at h1
      linarith
    -- Claim B: each `x_l^a`-coefficient `Q_a` of `Q` is 0, by H(T).
    have hB' : ∀ a : Vn →₀ ℕ, (∀ v ∈ a.support, v.1.1 ∉ (T : Set ι)) → cut K (T : Set ι) a Q = 0 := by
      intro a ha
      refine ih _ (cut_mem K (T : Set ι) a Q) (cut_polyF K (T : Set ι) ha hQw) ?_
      intro ω hωB hωT
      rw [mem_sD4_iff_support]
      intro J hJ
      rw [← cut_sh K (T : Set ι) (wpt_off K hωT) ha] at hJ
      have hJA := on_of_supported K (cut_mem K (T : Set ι) a _) hJ
      rw [mem_support_iff, coeff_cut K (T : Set ι) ha _ hJA] at hJ
      by_contra hlt
      rw [not_lt, asIdealEqP_eq] at hlt
      have hR := hA ω hωB hωT J hJA hlt
      -- `a` lies in the `l`-digits
      have hsupp := on_of_supported K (sh_mem K _ (wpt ω) hQs) (mem_support_iff.2 hJ)
      have hal : ∀ v ∈ a.support, v.1.1 ∈ ({l} : Set ι) := by
        intro v hv
        have := hsupp v (by
          rw [Finsupp.mem_support_iff, Finsupp.add_apply]
          have := Finsupp.mem_support_iff.1 hv; omega)
        rw [Finset.coe_insert, Set.mem_insert_iff] at this
        rcases this with h | h
        · exact h
        · exact absurd h (ha v hv)
      have := congrArg (fun P : Rn => P.coeff a) hR
      rw [coeff_cut K {l} (fun v hv => hlT v (hJA v hv)) _ hal, add_comm] at this
      exact hJ (by rw [this]; rfl)
    ext s
    have hoff := offA_off (n := n) (T : Set ι) s
    have hon := onA_on (n := n) (T : Set ι) s
    have := congrArg (fun P : Rn => P.coeff (onA (T : Set ι) s)) (hB' _ hoff)
    rw [coeff_cut K (T : Set ι) hoff Q hon, add_comm, onA_add_offA] at this
    rw [this]; rfl

/-- **Slicing**: G(1) ⇒ G(d) for every `d`. -/
theorem slicing (hG1 : PrimeIsAlgClosedCondition_3 1) : ∀ d, PrimeIsAlgClosedCondition_3 d := by
  intro d n M p _ hB K _ _ _ θ Q hθ hQw hQo
  have hBeq : arithmeticExplicitInequalities 1 n (d * M) = arithmeticExplicitInequalities d n M := by
    unfold arithmeticExplicitInequalities
    rw [show 2 * n * 1 * (d * M) = 2 * n * d * M by ring]
  have hB' : arithmeticExplicitInequalities 1 n (d * M) < p := by rw [hBeq]; exact hB
  rw [mem_submoduleDep_iff] at hQw
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · haveI : IsEmpty (elimInr (depInProof 0 n)) := ⟨fun v => v.1.1.elim0⟩
    refine slice_ind K hG1 (Mw := 0 * M) hB' hθ ∅ Q ?_ ?_ ?_
    · have : {u : elimInr (depInProof 0 n) | u.1.1 ∈ ((∅ : Finset (Fin 0)) : Set (Fin 0))} = Set.univ :=
        Set.eq_univ_of_forall fun u => isEmptyElim u
      rw [this, supported_univ]; exact Algebra.mem_top
    · rw [mem_polyF]
      intro s _
      have : s.support = ∅ := Finset.eq_empty_of_forall_notMem fun v _ => isEmptyElim v
      rw [wt, Finsupp.sum, this, Finset.sum_empty]
      rw [Nat.zero_mul, Nat.cast_zero, zero_mul]
    · intro ω _ _
      rw [Finset.card_empty, Nat.cast_zero, zero_mul]
      exact sD4_anti K 1 _ hθ.le (hQo ω fun i => i.elim0)
  · have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
    refine slice_ind K hG1 (Mw := d * M) hB' (φ := θ / d) (div_pos hθ hd') Finset.univ Q ?_ ?_ ?_
    · have : {u : elimInr (depInProof d n) | u.1.1 ∈ ((Finset.univ : Finset (Fin d)) : Set (Fin d))} = Set.univ :=
        Set.eq_univ_of_forall fun u => by
          show u.1.1 ∈ ((Finset.univ : Finset (Fin d)) : Set (Fin d))
          rw [Finset.coe_univ]; exact Set.mem_univ _
      rw [this, supported_univ]; exact Algebra.mem_top
    · rw [show (((d * M : ℕ) : ℝ)) * (θ / d) = M * θ by
        rw [Nat.cast_mul]; field_simp]
      exact hQw
    · intro ω hω _
      rw [Finset.card_univ, Fintype.card_fin, show (d : ℝ) * (θ / d) = θ by field_simp]
      exact hQo ω fun i => ⟨(hω i).1, by rw [← hBeq]; exact (hω i).2⟩

end Induction

end OwnAbc.Step3
