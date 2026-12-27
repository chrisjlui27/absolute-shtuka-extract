import OwnAbc.S03I17b

/-!
# Input 17: an irreducible polynomial has a nonzero level-0 derivative

Status: **ours** (Mathlib + release *definitions*). `step3-math.md`, "Input 17, worked out".

`K` algebraically closed of characteristic `p`, `F` irreducible in the Witt coordinates. Suppose every level-0
`D_v F` vanishes.
* `D_(l,j+1) = D_(l,j)^p` (`pow_identity`), so every `D_v F` vanishes, at every level (`D_all_zero`).
* `D_v` is a derivation (`D_leibniz`), with `D_v x_v = 1` and `D_v x_w = 0` for `w` below `v` or in another variable
  (`D_X_self`, `D_X_below`, `D_X_other`): a unitriangular system, so every partial derivative of `F` vanishes
  (`pderiv_zero`).
* Then every exponent of `F` is divisible by `p`, and `F` is a `p`-th power (`K` is perfect): not irreducible.
-/

noncomputable section

namespace OwnAbc.Step3
open MvPolynomial OwnAbc.WittWeight OwnAbc.WittTaylor
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittCoordinateVanishing

section Unitri
open Classical
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} {dep : ι → ℕ} (K : Type) [Field K]

/-- **Leibniz** for a single digit. -/
theorem D_leibniz (u : elimInr dep) (F G : idealMvPowerSeries K dep) :
    D p K (Finsupp.single u 1 : ProjectiveVarietiesCondition dep) (F * G) =
      F * D p K (Finsupp.single u 1 : ProjectiveVarietiesCondition dep) G +
        G * D p K (Finsupp.single u 1 : ProjectiveVarietiesCondition dep) F := by
  rw [D_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.antidiagonal_succ, Finset.sum_cons,
    Finset.Nat.antidiagonal_zero, Finset.map_singleton, Finset.sum_singleton]
  show D p K (Finsupp.single u 0 : ProjectiveVarietiesCondition dep) F *
      D p K (Finsupp.single u 1 : ProjectiveVarietiesCondition dep) G +
    D p K (Finsupp.single u 1 : ProjectiveVarietiesCondition dep) F *
      D p K (Finsupp.single u 0 : ProjectiveVarietiesCondition dep) G = _
  rw [Finsupp.single_zero, D_zero, D_zero]
  ring

/-- The digit derivative as a `Derivation`. -/
def Dder (u : elimInr dep) : Derivation K (idealMvPowerSeries K dep) (idealMvPowerSeries K dep) :=
  Derivation.mk' (D p K (Finsupp.single u 1 : ProjectiveVarietiesCondition dep)) fun a b => by
    rw [D_leibniz, smul_eq_mul, smul_eq_mul]

theorem Dder_apply (u : elimInr dep) (F : idealMvPowerSeries K dep) :
    Dder (p := p) K u F = D p K (Finsupp.single u 1 : ProjectiveVarietiesCondition dep) F := rfl

theorem derivation_sum_apply {σ : Type*} {α : Type*} (t : Finset α)
    (f : α → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (x : MvPolynomial σ K) :
    (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

/-- **The chain rule**: `D_u F = Σ_w D_u(x_w) ∂_w F`. -/
theorem D_expand (u : elimInr dep) (F : idealMvPowerSeries K dep) :
    D p K (Finsupp.single u 1 : ProjectiveVarietiesCondition dep) F =
      ∑ w ∈ F.vars, D p K (Finsupp.single u 1 : ProjectiveVarietiesCondition dep) (X w) * pderiv w F := by
  have := derivation_eq_of_forall_mem_vars (D₁ := Dder (p := p) K u)
    (D₂ := ∑ w ∈ F.vars, D p K (Finsupp.single u 1 : ProjectiveVarietiesCondition dep) (X w) • pderiv w)
    (f := F) fun i hi => by
      rw [derivation_sum_apply, Finset.sum_eq_single i]
      · rw [Derivation.smul_apply, pderiv_X_self, smul_eq_mul, mul_one, Dder_apply]
      · intro w _ hw; rw [Derivation.smul_apply, pderiv_X_of_ne (Ne.symm hw), smul_zero]
      · intro h; exact absurd hi h
  rw [← Dder_apply, this, derivation_sum_apply]
  rfl

end Unitri

section WittDigits
variable {p : ℕ} [hp : Fact p.Prime] {S : Type*} [CommRing S]

/-- Adding a vector whose digits up to `n` vanish does not change digit `n`. -/
theorem coeff_add_low (a b : WittVector p S) (n : ℕ) (hb : ∀ i ≤ n, b.coeff i = 0) :
    (a + b).coeff n = a.coeff n := by
  refine coeff_eq_of_truncate p (n := n + 1) ?_ (Nat.lt_succ_self n)
  rw [map_add, truncate_eq p (n + 1) (x := b) (x' := 0)
    (fun i hi => by rw [hb i (by omega), WittVector.zero_coeff]), map_zero, add_zero]

theorem trunc_coeff' (j n : ℕ) (a : WittVector p S) : (trunc p j a).coeff n = if n < j then a.coeff n else 0 := by
  unfold trunc; rw [WittVector.coeff_mk]

/-- Digit `j` of `a + V^j t` is `a_j + t_0`. -/
theorem coeff_add_verschiebung (a t : WittVector p S) (j : ℕ) :
    (a + WittVector.verschiebung^[j] t).coeff j = a.coeff j + t.coeff 0 := by
  have hdisj : ∀ x : WittVector p S, ∀ n, (trunc p j a).coeff n = 0 ∨ (WittVector.verschiebung^[j] x).coeff n = 0 :=
    fun x n => by
      rw [trunc_coeff', iterate_verschiebung_coeff']
      by_cases h : n < j
      · right; rw [if_neg (by omega)]
      · left; rw [if_neg h]
  have hdec : a = trunc p j a + WittVector.verschiebung^[j] (a.shift j) := WittVector.ext fun n => by
    rw [WittVector.coeff_add_of_disjoint n _ _ (hdisj _), trunc_coeff', iterate_verschiebung_coeff']
    by_cases h : n < j
    · rw [if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg h, if_pos (by omega), zero_add, WittVector.shift_coeff, Nat.add_sub_cancel' (by omega)]
  conv_lhs => rw [hdec]
  rw [add_assoc, ← iterate_verschiebung_add, WittVector.coeff_add_of_disjoint j _ _ (hdisj _), trunc_coeff',
    if_neg (lt_irrefl j), zero_add, iterate_verschiebung_coeff', if_pos le_rfl, Nat.sub_self,
    WittVector.add_coeff_zero, WittVector.shift_coeff, add_zero]

end WittDigits

section Values
open Classical
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} {dep : ι → ℕ} (K : Type) [Field K]

theorem D_X_eq (u w : elimInr dep) :
    D p K (Finsupp.single u 1 : ProjectiveVarietiesCondition dep) (X w) =
      ((((X0e (p := p) K + pert u.1.1 u.1.2 (WittVector.teichmuller p (X 0 : SE K dep))) : Pt p ι (SE K dep))
        w.1.1).coeff w.1.2).coeff (Finsupp.single 0 1) := by
  have := coeff_iter (p := p) K u.1.1 u.1.2 u.2 1 (X w)
  rw [Finset.sum_range_one, Function.iterate_one, show mlin 1 = Finsupp.single 0 1 by
    rw [mlin_succ, show mlin 0 = 0 by simp [mlin], zero_add], ev_def, aeval_X] at this
  exact this.symm

theorem coeff_single_C (a : idealMvPowerSeries K dep) : (C a : SE K dep).coeff (Finsupp.single 0 1) = 0 := by
  rw [coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm]

theorem D_X_other (u w : elimInr dep) (hw : w.1.1 ≠ u.1.1) :
    D p K (Finsupp.single u 1 : ProjectiveVarietiesCondition dep) (X w) = 0 := by
  rw [D_X_eq, Pi.add_apply, show pert u.1.1 u.1.2 (WittVector.teichmuller p (X 0 : SE K dep)) w.1.1 = 0 by
    unfold pert; rw [if_neg hw], add_zero, X0e_coeff, coeff_single_C]

theorem D_X_below (u w : elimInr dep) (hw : w.1.2 < u.1.2) :
    D p K (Finsupp.single u 1 : ProjectiveVarietiesCondition dep) (X w) = 0 := by
  rw [D_X_eq, Pi.add_apply, coeff_add_low _ _ _ fun i hi => by
      rw [pert_teich_coeff, if_neg (fun h => by omega)], X0e_coeff, coeff_single_C]

theorem D_X_self (u : elimInr dep) :
    D p K (Finsupp.single u 1 : ProjectiveVarietiesCondition dep) (X u) = 1 := by
  rw [D_X_eq, Pi.add_apply]
  unfold pert
  rw [if_pos rfl, coeff_add_verschiebung, WittVector.teichmuller_coeff_zero, X0e_coeff, MvPolynomial.coeff_add,
    coeff_single_C, zero_add, coeff_X']
  exact if_pos rfl

/-- **The unitriangular step**: all digit derivatives of `F` vanish ⇒ all partial derivatives vanish. -/
theorem pderiv_zero (F : idealMvPowerSeries K dep)
    (hall : ∀ u : elimInr dep, D p K (Finsupp.single u 1 : ProjectiveVarietiesCondition dep) F = 0)
    (w : elimInr dep) : pderiv w F = 0 := by
  suffices h : ∀ N, ∀ w : elimInr dep, dep w.1.1 - w.1.2 ≤ N → pderiv w F = 0 from h _ w le_rfl
  intro N
  induction N with
  | zero => intro w hw; have := w.2; omega
  | succ N ih =>
    intro w hw
    have h := D_expand (p := p) K w F
    rw [hall, Finset.sum_eq_single w, D_X_self, one_mul] at h
    · exact h.symm
    · intro w' _ hne
      by_cases hl : w'.1.1 = w.1.1
      · rcases lt_trichotomy w'.1.2 w.1.2 with hlt | heq | hgt
        · rw [D_X_below K w w' hlt, zero_mul]
        · exact absurd (Subtype.ext (Prod.ext hl heq)) hne
        · rw [ih w' (by rw [hl]; omega), mul_zero]
      · rw [D_X_other K w w' hl, zero_mul]
    · intro h; rw [pderiv_eq_zero_of_notMem_vars h, mul_zero]

end Values

section PthPower
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [IsAlgClosed K] [CharP K p] {σ : Type*}

/-- All partial derivatives zero ⇒ `F` is a `p`-th power. -/
theorem exists_pth_root (F : MvPolynomial σ K) (h : ∀ w, pderiv w F = 0) : ∃ G, F = G ^ p := by
  classical
  have hdiv : ∀ d ∈ F.support, ∀ i, p ∣ d i := by
    intro d hd i
    by_cases h0 : d i = 0
    · rw [h0]; exact dvd_zero p
    have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0)
    have := congrArg (fun P : MvPolynomial σ K => P.coeff (d - Finsupp.single i 1)) (h i)
    rw [coeff_pderiv, tsub_add_cancel_of_le hle, Finsupp.tsub_apply, Finsupp.single_eq_same] at this
    have e : ((d i - 1 : ℕ) : K) + 1 = (d i : K) := by
      rw [← Nat.cast_succ]; congr 1; omega
    have this' : F.coeff d * (d i : K) = 0 := by rw [← e]; exact this
    have hc := (mul_eq_zero.1 this').resolve_left (mem_support_iff.1 hd)
    exact (CharP.cast_eq_zero_iff K p _).1 (by rw [← hc])
  have hr : ∀ c : K, ∃ r, r ^ p = c := fun c => IsAlgClosed.exists_pow_nat_eq c hp.out.pos
  choose r hr using hr
  refine ⟨∑ d ∈ F.support, monomial (Finsupp.mapRange (· / p) (Nat.zero_div p) d) (r (F.coeff d)), ?_⟩
  rw [sum_pow_char]
  conv_lhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have he : p • Finsupp.mapRange (· / p) (Nat.zero_div p) d = d := Finsupp.ext fun i => by
    rw [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, Nat.mul_div_cancel' (hdiv d hd i)]
  rw [monomial_pow, hr, he]

end PthPower

/-- **Input 17**, ours. -/
theorem input17 : PrimeIsAlgClosedCondition_4 := by
  intro p _ K _ _ _ r n F hF
  by_contra hcon
  push Not at hcon
  have hall : ∀ v : elimInr (depInProof r n),
      D p K (Finsupp.single v 1 : ProjectiveVarietiesCondition (depInProof r n)) F = 0 := by
    rintro ⟨⟨l, j⟩, hj⟩
    induction j with
    | zero => exact hcon _ rfl
    | succ j ih =>
      have hj' : j + 1 < depInProof r n l := hj
      rw [← pow_identity K l j (by omega) hj' F]
      have key : ∀ m, 0 < m → (⇑(D p K (Finsupp.single (⟨(l, j), show j < depInProof r n l by omega⟩ : elimInr (depInProof r n)) 1 :
          ProjectiveVarietiesCondition (depInProof r n))))^[m] F = 0 := by
        intro m hm
        obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
        rw [Function.iterate_succ_apply, ih (show j < depInProof r n l by omega), D_iterate_zero]
      exact key p (Fact.out : p.Prime).pos
  obtain ⟨G, hG⟩ := exists_pth_root (p := p) F (pderiv_zero K F hall)
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).one_le).symm⟩
  have hq0 : q ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
  rw [hG, hq, pow_succ] at hF
  have hG' : IsUnit G := by
    rcases hF.isUnit_or_isUnit rfl with h | h
    · exact (isUnit_pow_iff hq0).1 h
    · exact h
  exact hF.not_isUnit ((hG'.pow q).mul hG')

end OwnAbc.Step3
