import OwnAbc.Bridge
import P.AbcPolynomialMethod.AbcOverRationals.EncodingVar

/-!
# Step 5d. The contradiction: a good prime and a small radical cannot coexist

Status: **ours**, given two imported inputs (named below). Human proof §5, "Contradiction".

Suppose `log c ≥ B` but `log rad(abc) ≤ (1 − 1/j) log c`. Swap `a, b` so that `a ≤ b`; then `c ≥ e² > 4`.
Encode the triple (step 2, ours) as a point `z` with `z₀ = a`, `z₁ = b`. Apply the prime-vanishing criterion
(step 4, the interface) at scale `J = 4 log c` with the factorization relations, the two stages, and `M = bc`:
it returns a prime `p > k`, `p ∤ bc`, at which every element of the stage-2 null space vanishes at the Witt point of
`z`. The certificate `(X₁(X₀ + X₁))^(2κ+1)` is in that null space (imported). Evaluating a Witt-coordinate form
`grpOver f` at the Witt point of an integer point is `f` at `z^(p^m)` (our lemma `ev_grpOver_wittVector`), so
`(b^(p^m)(a^(p^m) + b^(p^m)))^(2κ+1) = 0` in `F̄_p`. In characteristic `p` that is `(bc)^(p^m(2κ+1)) = 0`, so
`p ∣ bc`, which `M = bc` forbids.

Inputs (hypotheses of `contradiction`):
* `ArithmeticCondition_62`: the encoding polynomials have degree `≤ k` and coefficient heights `≤ J/Q`
  (ours, step 5c, `OwnAbc.encodingPolynomialsAdmissible`).
* `PrimePlaceCarrierCondition_3` (imported): the certificate lies in the stage-2 null space for every `p > k` (the Witt
  Taylor split; not understood by us at the Lean level).
-/

open MvPolynomial
open Arithmetic Arithmetic.RationalAbc
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace OwnAbc

/-- Evaluating `grpOver f` at the Witt point of an integer point `z` (Witt length `m + 1`) is `f(z^(p^m))`. -/
theorem ev_grpOver_wittVector {ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (z : ι → ℤ)
    (f : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) (wittVector_2 p K z) (grpOver p _ K f) = aeval (fun l => (z l : K) ^ p ^ m) f := by
  have h : (ev K (fun _ : ι => m + 1) (wittVector_2 p K z)).comp (grpOver p _ K) =
      aeval (fun l => (z l : K) ^ p ^ m) := by
    apply MvPolynomial.algHom_ext
    intro l
    simp only [AlgHom.comp_apply, grpOver, aeval_X, map_pow, Nat.add_sub_cancel, aevalIdentity,
      WittVector.coeff_mk, Nat.zero_lt_succ, dite_eq_left, ev]
    congr 1
    erw [aeval_X]
    show (wittVector_2 p K z l).coeff 0 = (z l : K)
    simp only [wittVector_2]
    rw [← WittVector.constantCoeff_apply, map_intCast]
  exact DFunLike.congr_fun h f

lemma four_le_of_two_le_log {c : ℕ} (hc : 0 < c) (h : (2 : ℝ) ≤ Real.log c) : 4 ≤ c := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h1 : Real.exp 2 ≤ c := by
    rw [← Real.exp_log hc']; exact Real.exp_le_exp.mpr h
  have h2 : (4 : ℝ) < Real.exp 2 := by
    have := Real.exp_one_gt_d9
    have e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]; nlinarith
  have : (4 : ℝ) < c := lt_of_lt_of_le h2 h1
  exact_mod_cast this.le

/-- The core of the contradiction, for `a ≤ b`. -/
theorem contradiction_core (h62 : ArithmeticCondition_62) (hCert : PrimePlaceCarrierCondition_3)
    {j r m D N κ k B a b c : ℕ} (hj : 0 < j) (hr : 0 < r) (hm : 1 ≤ m) (hDN : 2 * D ≤ N)
    (hadm : Arithmetic.RationalAbc.IsFirstStageAdmissible j r m D N)
    (hk : Arithmetic.RationalAbc.minSize r N κ ≤ k) (hB2 : 2 ≤ B)
    (hSpace : SpacePtsConditionCondition r m D N κ)
    (hIPVC : IntegerPrimeVanishingCriterion (EncodingVar r) (Fin 3) (Place r) (m + 1) 2 k B B)
    (ha : 0 < a) (hab : a ≤ b) (hcop : a.Coprime b) (habc : a + b = c) (hBc : (B : ℝ) ≤ Real.log c)
    (hrad : Real.log (AbcStatement.naturalRadical (a * b * c)) ≤ (1 - 1 / j) * Real.log c) : False := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc0 : 0 < c := by omega
  have hL2 : (2 : ℝ) ≤ Real.log c := le_trans (by exact_mod_cast hB2) hBc
  have hc4 : 4 ≤ c := four_le_of_two_le_log hc0 hL2
  have hL : 0 < Real.log c := by linarith
  obtain ⟨z, τ, hz0, hz1, hτ, hrel, hstage⟩ :=
    Bridge.smallRadicalEncoding j r m D N κ k a b c hj hr hDN hadm hk ha hab hcop habc hc4 hrad
  have hkmin := hk
  unfold Arithmetic.RationalAbc.minSize at hkmin
  have hrk : r ^ 2 + 1 ≤ k := by
    have : r ^ 2 + 1 ≤ (r + 2) ^ 3 := by nlinarith
    have : (r + 2) ^ 3 ≤ (r + 2) ^ 3 * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h2B : 2 * (B : ℝ) ≤ 4 * Real.log c := by linarith
  have hpoly := h62 r k B (4 * Real.log c) hrk h2B
  have hJ4 : 4 * Real.log c / 4 = Real.log c := by ring
  -- the criterion, at `J = 4 log c` and `M = bc`
  obtain ⟨p, hp, hpM, hkp, hvan⟩ := hIPVC (4 * Real.log c) z (factorizationRelation r) (stageFactor r)
    (stageMultiplicity r m D κ) τ (stageDegreeBound D N κ τ) ((b * c : ℕ) : ℤ)
    (by linarith) (fun l => ⟨(hτ l).2.1, (hτ l).2.2⟩) (fun i => ⟨hpoly.1 i, hrel i⟩)
    (fun s hs => by
      obtain ⟨hf, hpair, hγ0, hγ⟩ := hstage s hs
      refine ⟨fun f => ⟨hpoly.2 s f, (hf f).1, (hf f).2.1, ?_⟩, hpair, hγ0, hγ⟩
      rw [hJ4]; exact (hf f).2.2)
    (by have : 0 < b * c := Nat.mul_pos hb hc0; exact_mod_cast this.ne')
    (by
      have hbc : 0 < b * c := Nat.mul_pos hb hc0
      rw [show ((b * c : ℕ) : ℤ) = ((b * c : ℕ) : ℤ) from rfl]
      have h := OwnAbc.intLogHeight_natCast hbc
      rw [← Bridge.intLogHeight_eq, h]
      push_cast
      rw [Real.log_mul (by exact_mod_cast hb.ne') (by exact_mod_cast hc0.ne')]
      have : Real.log b ≤ Real.log c := Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast (show b ≤ c by omega))
      nlinarith)
  -- the certificate is in the null space, so it vanishes at the Witt point of `z`
  have hmem := hCert p r m D N κ k τ hSpace hm hDN hk hkp (fun l => ⟨(hτ l).1, (hτ l).2.2⟩)
  have h0 := hvan _ hmem
  rw [ev_grpOver_wittVector] at h0
  simp only [map_pow, map_mul, map_add, aeval_X, hz0, hz1] at h0
  -- characteristic `p`
  set K := PrimeFieldClosure p
  have h1 := pow_eq_zero_iff (n := 2 * κ + 1) (by omega) |>.mp h0
  have hfrob : ((a : ℤ) : K) ^ p ^ m + ((b : ℤ) : K) ^ p ^ m = (((a : ℤ) : K) + ((b : ℤ) : K)) ^ p ^ m := by
    rw [add_pow_char_pow]
  rw [hfrob, ← mul_pow] at h1
  have h2 := pow_eq_zero_iff (n := p ^ m) (pow_ne_zero _ hp.out.ne_zero) |>.mp h1
  have h3 : (((b * c : ℕ) : ℤ) : K) = 0 := by
    rw [← habc]; exact_mod_cast h2
  exact hpM ((CharP.intCast_eq_zero_iff K p _).mp h3)

/-- **Step 5d.** Given the two imported inputs, the criterion at the encoding's shape gives the radical bound. -/
theorem contradiction (h62 : ArithmeticCondition_62) (hCert : PrimePlaceCarrierCondition_3) :
    PlaceCarrierPlaceCondition := by
  intro j r m D N κ k B hj hr hm hDN hadm hk hB2 hSpace hIPVC a b c ha hb hcop habc hBc
  by_contra hcon
  push Not at hcon
  rcases le_total a b with hab | hba
  · exact contradiction_core h62 hCert hj hr hm hDN hadm hk hB2 hSpace hIPVC ha hab hcop habc hBc hcon
  · exact contradiction_core h62 hCert hj hr hm hDN hadm hk hB2 hSpace hIPVC hb hba hcop.symm
      (by omega) hBc (by rw [show b * a * c = a * b * c by ring]; exact hcon)

end OwnAbc
