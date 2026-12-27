import OwnAbc.S04Members
import OwnAbc.S04System
import OwnAbc.S04Sizes
import P.AbcPolynomialMethod.AbcOverRationals.TripleLogb

/-!
# Step 4: a coprime budget gives a criterion budget

Status: **ours** (Mathlib + release *definitions*). The assembly of `step4-math.md` §6:
1. apply the coprime budget to the extended system (`Ext`, `ExtR`) at scale `J' = 4kJ`, `k' = 1000k⁸`, with the
   divisors `w_{jf} = u_{jf}(z)` of `M' = M ∏ w`; it gives the auxiliary prime `q`;
2. rescale at `q` (`L = ⌈J/(c log q)⌉`) and feed the integer point `y`, exponents `e` and relations `ρ'`; it gives
   the prime `p` and the vanishing of the extended null space at every `z' ≡ y/q^e (mod p^n)`;
3. map the original null space into the extended one (`null_map`) and transfer the vanishing back (`transfer`).
-/

noncomputable section

namespace OwnAbc.Step4
open MvPolynomial WittVector Finset OwnAbc.WittTaylor OwnAbc.WittWeight
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic (submoduleInProof_15 null intLogHeight)

section Helpers
variable {p : ℕ} [hp : Fact p.Prime]

theorem lam_cancel {n : ℕ} (hn : 0 < n) (X : ℕ) : ((X * p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = X := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have : (p : ℝ) ^ n = (p : ℝ) * (p : ℝ) ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  push_cast; rw [this]; field_simp

variable (K : Type) [Field K] {σ κ φ : Type} (n k : ℕ)

omit hp in
/-- The null spaces lie in `W_{1,k}`. -/
theorem null_le_W (r : κ → WittVector p (idealMvPowerSeries K (fun _ : σ => n))) (τ : σ → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → idealMvPowerSeries K (fun _ : σ => n)) :
    ∀ j, null p K n k r τ γ U j ≤ submoduleDep p (fun _ : σ => n) K 1 k
  | 0 => bot_le
  | j + 1 => sup_le (null_le_W r τ γ U j) (inf_le_left.trans inf_le_left)

omit hp in
/-- A product with a factor vanishing at a point vanishes there. -/
theorem ev_mul_zero {S : Type} [CommRing S] [Algebra K S] (y : Pt p σ S)
    {A B : Submodule K (idealMvPowerSeries K (fun _ : σ => n))} (hA : ∀ a ∈ A, ev K (fun _ : σ => n) y a = 0)
    {x : idealMvPowerSeries K (fun _ : σ => n)} (hx : x ∈ A * B) : ev K (fun _ : σ => n) y x = 0 := by
  refine Submodule.mul_induction_on (C := fun x => ev K (fun _ : σ => n) y x = 0) hx (fun a ha b _ => ?_)
    (fun a b ha hb => ?_)
  · rw [map_mul, hA a ha, zero_mul]
  · rw [map_add, ha, hb, add_zero]

theorem intCast_coeff_zero (m : ℤ) : ((m : WittVector p K)).coeff 0 = (m : K) :=
  map_intCast (WittVector.constantCoeff (p := p) (R := K)) m

end Helpers

section Data
variable {ι φ : Type} (s : ℕ)

/-- The digit weight of the extended variables: `d_l` on `x̃_l`, `1` on `t`, `0` on the gadgets. -/
def wEx (d : ι → ℕ) : Ext ι φ s → ℕ
  | Sum.inl l => d l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

/-- The extended `τ'`. -/
def tauE (k : ℕ) (c β : ℝ) (D : ℕ) (d : ι → ℕ) : Ext ι φ s → ℝ
  | Sum.inl l => β * d l
  | Sum.inr (Sum.inl _) => β
  | Sum.inr (Sum.inr (_, _, ⟨0, _⟩)) => 1 / (16 * k)
  | Sum.inr (Sum.inr (_, _, ⟨1, _⟩)) => β * D
  | Sum.inr (Sum.inr (_, _, ⟨2, _⟩)) => (1 / 4 + 1 / (40 * k ^ 6)) / (4 * k)
  | Sum.inr (Sum.inr (_, _, ⟨_ + 3, _⟩)) => (1 / c + 2 / (40 * k ^ 6)) / (4 * k)

end Data

theorem nat_params {k n C0 D A M0 e0 Bc : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) (hC0 : C0 = (n + 1) * k ^ 2)
    (hD : D = C0 * k) (hA : A = (C0 + n) * k) (hM0 : M0 = C0 * k ^ 2 + n * k + 1) (he0 : e0 = A + M0)
    (hBc : Bc = k * (k + D) + 2 * n * k + e0 + k) :
    Bc + 3 * e0 + 2 * k ≤ 1000 * k ^ 8 ∧ 3 * k + 2 * e0 + n * k + M0 ≤ 1000 * k ^ 8 := by
  subst hC0 hD hA hM0 he0 hBc
  have h1 : 1 ≤ k ^ 5 := Nat.one_le_pow _ _ hk
  have hk1 : k ≤ k ^ 5 := Nat.le_self_pow (by norm_num) k
  have hk2 : k ^ 2 ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
  have hk3 : k ^ 3 ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
  have hk4 : k ^ 4 ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
  have hk58 : k ^ 5 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have hn1 : n + 1 ≤ 2 * k := by omega
  have a1 : (n + 1) * k ^ 2 * k ^ 2 ≤ 2 * k ^ 5 := by
    calc (n + 1) * k ^ 2 * k ^ 2 ≤ 2 * k * k ^ 2 * k ^ 2 := by gcongr
      _ = 2 * k ^ 5 := by ring
  have a2 : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 4 := by
    calc (n + 1) * k ^ 2 * k ≤ 2 * k * k ^ 2 * k := by gcongr
      _ = 2 * k ^ 4 := by ring
  have a3 : n * k ≤ k ^ 2 := by nlinarith
  have a4 : ((n + 1) * k ^ 2 + n) * k ≤ 3 * k ^ 4 := by
    have : n * k ≤ k ^ 4 := a3.trans (Nat.pow_le_pow_right hk (by norm_num))
    nlinarith
  have a5 : k * (k + (n + 1) * k ^ 2 * k) ≤ 3 * k ^ 5 := by
    have : k * (k + (n + 1) * k ^ 2 * k) = k ^ 2 + (n + 1) * k ^ 2 * k ^ 2 := by ring
    rw [this]; omega
  have a6 : 2 * n * k ≤ 2 * k ^ 5 := by nlinarith
  constructor <;> omega

theorem nat_stage {k n C0 D A M0 e0 Bc g : ℕ} (hn : 1 ≤ n) (hC0 : C0 = (n + 1) * k ^ 2)
    (hD : D = C0 * k) (hA : A = (C0 + n) * k) (hM0 : M0 = C0 * k ^ 2 + n * k + 1) (he0 : e0 = A + M0)
    (hBc : Bc = k * (k + D) + 2 * n * k + e0 + k) (hg : g ≤ k) :
    (C0 + (n - 1)) * k + g * D ≤ e0 ∧ (n - 1) * k + (C0 + (n - 1)) * k + D * k ≤ e0 ∧
    g + n * k + e0 ≤ Bc ∧ g * (k + D) + n * k + e0 ≤ Bc ∧ (n - 1) * k + n * k + e0 ≤ Bc ∧ n * k + e0 ≤ Bc ∧
    (C0 + (n - 1)) * k ≤ A := by
  have F1 : (C0 + (n - 1)) * k ≤ A := by rw [hA]; exact Nat.mul_le_mul_right _ (by omega)
  have F2 : g * D ≤ k * D := Nat.mul_le_mul_right _ hg
  have F3 : k * D = C0 * k ^ 2 := by rw [hD]; ring
  have F4 : D * k = k * D := Nat.mul_comm _ _
  have F5 : (n - 1) * k ≤ n * k := Nat.mul_le_mul_right _ (Nat.sub_le n 1)
  have F6 : 2 * n * k = n * k + n * k := by ring
  have F7 : g * (k + D) ≤ k * (k + D) := Nat.mul_le_mul_right _ hg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, F1⟩ <;> omega

section Facts

/-- `q^μ ≤ w < q^(μ+1)` and its logarithmic form. -/
theorem mu_facts {q : ℕ} (hq : 2 ≤ q) {W : ℤ} (hW : 0 < W) :
    ((q : ℤ) ^ muE q W ≤ W ∧ W < (q : ℤ) ^ (muE q W + 1)) ∧
    (muE q W : ℝ) * Real.log q ≤ Real.log W ∧ Real.log W ≤ ((muE q W : ℝ) + 1) * Real.log q := by
  have hWn : (W.toNat : ℤ) = W := Int.toNat_of_nonneg hW.le
  have h0 : W.toNat ≠ 0 := by omega
  have h1 := Nat.pow_log_le_self q h0
  have h2 := Nat.lt_pow_succ_log_self (show 1 < q by omega) W.toNat
  have i1 : (q : ℤ) ^ muE q W ≤ W := by rw [← hWn, muE]; exact_mod_cast h1
  have i2 : W < (q : ℤ) ^ (muE q W + 1) := by rw [← hWn, muE]; exact_mod_cast h2
  refine ⟨⟨i1, i2⟩, ?_, ?_⟩
  · rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast i1)
  · rw [← Nat.cast_succ, ← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast hW) (by exact_mod_cast i2.le)

/-- The quotient `⌊q^(L+μ+1)/w⌋` lies in `[0, q^(L+1)]`. -/
theorem y3_facts {q : ℕ} {W : ℤ} (hW : 0 < W) {L μ : ℕ} (hμ : (q : ℤ) ^ μ ≤ W) :
    0 ≤ (q : ℤ) ^ (L + μ + 1) / W ∧ (q : ℤ) ^ (L + μ + 1) / W ≤ (q : ℤ) ^ (L + 1) := by
  have hq0 : (0 : ℤ) ≤ q := Nat.cast_nonneg q
  refine ⟨Int.ediv_nonneg (pow_nonneg hq0 _) hW.le, ?_⟩
  rcases (pow_nonneg hq0 μ).lt_or_eq with hqμ | hqμ
  · have h1 : (q : ℤ) ^ (L + μ + 1) / W * W ≤ (q : ℤ) ^ (L + μ + 1) := Int.ediv_mul_le _ hW.ne'
    have h2 : (q : ℤ) ^ (L + μ + 1) / W * (q : ℤ) ^ μ ≤ (q : ℤ) ^ (L + 1) * (q : ℤ) ^ μ := by
      have h3 := mul_le_mul_of_nonneg_left hμ (Int.ediv_nonneg (pow_nonneg hq0 (L + μ + 1)) hW.le)
      calc _ ≤ (q : ℤ) ^ (L + μ + 1) / W * W := h3
        _ ≤ (q : ℤ) ^ (L + μ + 1) := h1
        _ = (q : ℤ) ^ (L + 1) * (q : ℤ) ^ μ := by ring
    exact le_of_mul_le_mul_right h2 hqμ
  · have hq : (q : ℤ) = 0 := by
      rcases eq_or_ne (q : ℤ) 0 with h | h
      · exact h
      · exact absurd hqμ.symm (pow_ne_zero _ h)
    rw [hq, zero_pow (by omega), Int.zero_ediv, zero_pow (by omega)]

/-- **The size of the stage value.** `log u(z) ≤ log #monomials + J/B + D·J/c`. -/
theorem logw_bound {ι : Type} (P : MvPolynomial ι ℤ) (z : ι → ℤ) (τ : ι → ℝ) (d : ι → ℕ) {J B c : ℝ} {D : ℕ}
    (hc : 0 < c) (hJ : 0 ≤ J) (hP : ∀ a, intLogHeight (P.coeff a) ≤ J / B)
    (hz : ∀ l, intLogHeight (z l) ≤ τ l * J) (hd : ∀ l, c * τ l ≤ d l)
    (hD : ∀ a ∈ P.support, Finsupp.weight d a ≤ D) (hw : 0 < eval z P) :
    Real.log (eval z P : ℤ) ≤ Real.log P.support.card + J / B + D * (J / c) := by
  have hW : ∀ a ∈ P.support, ∑ i ∈ a.support, (a i : ℝ) * intLogHeight (z i) ≤ D * (J / c) := by
    intro a ha
    have hτd : ∀ i, intLogHeight (z i) ≤ d i * (J / c) := by
      intro i
      refine (hz i).trans ?_
      have : τ i ≤ d i / c := by rw [le_div_iff₀ hc]; linarith [hd i]
      calc τ i * J ≤ d i / c * J := mul_le_mul_of_nonneg_right this hJ
        _ = d i * (J / c) := by ring
    calc ∑ i ∈ a.support, (a i : ℝ) * intLogHeight (z i) ≤ ∑ i ∈ a.support, (a i : ℝ) * (d i * (J / c)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hτd i) (Nat.cast_nonneg _)
      _ = (Finsupp.weight d a : ℝ) * (J / c) := by
          rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_eq_mul]; push_cast; ring
      _ ≤ D * (J / c) := mul_le_mul_of_nonneg_right (by exact_mod_cast hD a ha) (by positivity)
  have h := abs_eval_le P z hP hW
  rw [abs_of_pos (by exact_mod_cast hw)] at h
  have hcard : (0 : ℝ) < P.support.card := by
    rcases (Nat.cast_nonneg (α := ℝ) P.support.card).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_mul] at h; exact absurd h (not_le.2 (by exact_mod_cast hw))
  have := Real.log_le_log (by exact_mod_cast hw) h
  rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  linarith

/-- `log #monomials ≤ k²` for a polynomial of degree `≤ k` in at most `k` variables. -/
theorem log_card_support_le {ι : Type} [Fintype ι] (P : MvPolynomial ι ℤ) {k : ℕ} (hP : P.totalDegree ≤ k)
    (hι : Fintype.card ι ≤ k) : Real.log P.support.card ≤ (k : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos P.support.card with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
  have h := card_support_le P hP
  have h1 : Real.log P.support.card ≤ Real.log ((k + 1 : ℕ) ^ Fintype.card ι : ℕ) :=
    Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast h)
  push_cast at h1
  rw [Real.log_pow] at h1
  have h2 : Real.log ((k : ℝ) + 1) ≤ k := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity); linarith
  have h3 : (Fintype.card ι : ℝ) ≤ k := by exact_mod_cast hι
  have h4 : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  nlinarith

/-- The null spaces only see the stage factors below the stage. -/
theorem null_congr {p : ℕ} [Fact p.Prime] (K : Type) [Field K] {σ κ φ : Type} (n k : ℕ)
    (r : κ → WittVector p (idealMvPowerSeries K (fun _ : σ => n))) (τ : σ → ℝ) (γ : ℕ → ℝ)
    (U U' : ℕ → φ → idealMvPowerSeries K (fun _ : σ => n)) (s : ℕ) (h : ∀ j < s, U j = U' j) :
    ∀ j ≤ s, null p K n k r τ γ U j = null p K n k r τ γ U' j := by
  have key : ∀ (V : ℕ → φ → idealMvPowerSeries K (fun _ : σ => n)) j, null p K n k r τ γ V (j + 1) =
      null p K n k r τ γ V j ⊔ submoduleDep p _ K 1 k ⊓ submoduleDep p _ K τ (γ j) ⊓
        ⨅ f, (Submodule.span K {V j f} ⊔ submoduleInProof_15 p K n k r ⊔ null p K n k r τ γ V j) *
          submoduleDep p _ K 1 k := fun _ _ => rfl
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [key, key, ih (Nat.le_of_succ_le hj), h j hj]

end Facts

end OwnAbc.Step4

namespace OwnAbc.Step4
open MvPolynomial WittVector Finset OwnAbc.WittTaylor OwnAbc.WittWeight
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic (submoduleInProof_15 null intLogHeight CharZeroCondition)
open Arithmetic.RationalAbc (UniformCriterionBudget arithmeticInProof_16)

set_option maxHeartbeats 8000000 in
/-- **Step 4, ours.** A coprime-form budget `F` gives a criterion budget `(10⁴ k⁸ (F((4s+2)a, s, n, 1000k⁸) + 1))²`. -/
theorem criterionBudget_of_coprime (F : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hF : UniformCriterionBudget Arithmetic.E.PairwiseIsCoprimeCondition F) :
    UniformCriterionBudget Arithmetic.IntegerPrimeVanishingCriterion (arithmeticInProof_16 F) := by
  intro ι κ φ _ _ _ n s a k hι hκ hφ ha0 hak hn0 hnk hsk
  intro J z ρ u g τ γ M hJ hz hρ hu hM0 hMh
  classical
  have hk1 : 1 ≤ k := le_trans ha0 hak
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk0R : (0 : ℝ) < k := by linarith
  have hnR : (n : ℝ) ≤ k := by exact_mod_cast hnk
  -- the scales
  set k' : ℕ := 1000 * k ^ 8 with hk'
  set F' : ℕ := F ((4 * s + 2) * a) s n k' with hF'
  set Bn : ℕ := (10 ^ 4 * k ^ 8 * (F' + 1)) ^ 2 with hBn
  have hBdef : arithmeticInProof_16 F a s n k = Bn := rfl
  have hJB : (Bn : ℝ) ≤ J := by rw [← hBdef]; exact hJ
  have hFBn : F' ≤ Bn := by
    have h1 : F' + 1 ≤ 10 ^ 4 * k ^ 8 * (F' + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    have h2 : 10 ^ 4 * k ^ 8 * (F' + 1) ≤ Bn := Nat.le_self_pow (by norm_num) _
    omega
  have hFk : F' * k ^ 2 ≤ Bn := by
    have h1 : F' * k ^ 2 ≤ (F' + 1) * k ^ 8 :=
      Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right hk1 (by norm_num))
    have h2 : (F' + 1) * k ^ 8 ≤ 10 ^ 4 * k ^ 8 * (F' + 1) := by nlinarith
    have h3 : 10 ^ 4 * k ^ 8 * (F' + 1) ≤ Bn := Nat.le_self_pow (by norm_num) _
    omega
  have hB1 : (1 : ℝ) ≤ Bn := by
    have : 1 ≤ Bn := Nat.one_le_pow _ _ (by positivity)
    exact_mod_cast this
  have hJ0 : 0 < J := lt_of_lt_of_le (by linarith) hJB
  have hFJ : (F' : ℝ) ≤ J := le_trans (by exact_mod_cast hFBn) hJB
  have hFkJ : (F' : ℝ) * k ^ 2 ≤ J := le_trans (by exact_mod_cast hFk) hJB
  have hF0 : (0 : ℝ) ≤ F' := Nat.cast_nonneg _
  set J' : ℝ := 4 * k * J with hJ'
  have hJ'0 : 0 ≤ J' := by positivity
  -- the original data
  have hτ0 : ∀ l, 0 ≤ τ l := fun l => by
    have h1 := (hz l).1; have h2 := ih_nonneg (z l)
    by_contra h; push_neg at h; nlinarith
  have hτ4 : ∀ l, τ l ≤ 1 / 4 := fun l => (hz l).2
  have hρk : ∀ i, (ρ i).totalDegree ≤ k := fun i => (hρ i).1.1
  have hρH : ∀ i a, intLogHeight ((ρ i).coeff a) ≤ J / Bn := fun i a => by
    rw [le_div_iff₀ (by linarith), mul_comm]; exact (hρ i).1.2 a
  have hgk : ∀ j < s, ∀ f, g j f ≤ k := fun j hj f => ((hu j hj).1 f).2.1
  set u'' : ℕ → φ → MvPolynomial ι ℤ := fun j f => if j < s then u j f else 0 with hu''
  have hu''e : ∀ j < s, ∀ f, u'' j f = u j f := fun j hj f => if_pos hj
  have huk : ∀ j < s, ∀ f, (u'' j f).totalDegree ≤ k := fun j hj f => by rw [hu''e j hj]; exact ((hu j hj).1 f).1.1
  have huH : ∀ j < s, ∀ f a, intLogHeight ((u'' j f).coeff a) ≤ J / Bn := fun j hj f a => by
    rw [hu''e j hj, le_div_iff₀ (by linarith), mul_comm]; exact ((hu j hj).1 f).1.2 a
  set w : ℕ → φ → ℤ := fun j f => eval z (u j f) with hw
  have hw0 : ∀ j < s, ∀ f, 0 < w j f := fun j hj f => ((hu j hj).1 f).2.2.1
  have hwJ : ∀ j < s, ∀ f, intLogHeight (w j f) ≤ J / 4 := fun j hj f => ((hu j hj).1 f).2.2.2
  have hγ0 : ∀ j < s, 0 ≤ γ j := fun j hj => (hu j hj).2.2.1
  have hγk : ∀ j < s, γ j ≤ k ^ 2 / 4 := by
    intro j hj
    have h1 := (hu j hj).2.2.2
    have h2 : ∑ f, (g j f : ℝ) * (intLogHeight (eval z (u j f)) / J) ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
      Finset.sum_le_sum fun f _ => mul_le_mul (by exact_mod_cast hgk j hj f)
        (by rw [div_le_iff₀ hJ0]; linarith [hwJ j hj f]) (div_nonneg (ih_nonneg _) hJ0.le) (Nat.cast_nonneg _)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    have h3 : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ.trans hak
    have h4 : (0 : ℝ) < 1 / k := by positivity
    nlinarith
  -- the parameters
  set C0 : ℕ := (n + 1) * k ^ 2 with hC0
  set D : ℕ := C0 * k with hD
  set c : ℝ := 4 * (C0 : ℝ) with hc
  have hC0R : (C0 : ℝ) = ((n : ℝ) + 1) * k ^ 2 := by rw [hC0]; push_cast; ring
  have hc0 : 0 < c := by rw [hc, hC0R]; positivity
  have hc8 : 8 ≤ c := by
    rw [hc, hC0R]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hkR
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    nlinarith
  set d : ι → ℕ := fun l => ⌈c * τ l⌉₊ with hd
  have hdl : ∀ l, d l ≤ C0 := fun l => Nat.ceil_le.2 (by rw [hc]; nlinarith [hτ4 l])
  have hdc : ∀ l, (d l : ℝ) ≤ c * τ l + 1 := fun l => (Nat.ceil_lt_add_one (by nlinarith [hτ0 l])).le
  have hcd : ∀ l, c * τ l ≤ d l := fun l => Nat.le_ceil _
  have hwt_le : ∀ (P : MvPolynomial ι ℤ), P.totalDegree ≤ k → ∀ a ∈ P.support, Finsupp.weight d a ≤ D :=
    fun P hP a ha => (weight_le_degree d hdl a).trans (by rw [hD]; exact Nat.mul_le_mul_left _ ((le_totalDegree ha).trans hP))
  have hDρ : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight d a ≤ D := fun i => hwt_le _ (hρk i)
  have hDu : ∀ j f, ∀ a ∈ (u'' j f).support, Finsupp.weight d a ≤ D := by
    intro j f
    by_cases hj : j < s
    · exact hwt_le _ (huk j hj f)
    · intro a ha; simp [hu'', hj] at ha
  set β : ℝ := (1 / c + 1 / (40 * k ^ 6)) / (4 * k) with hβ
  have hβ0 : 0 ≤ β := by positivity
  set m : ℕ → ℕ := fun j => ⌈c * γ j + n * k⌉₊ with hm
  set γ' : ℕ → ℝ := fun j => β * m j with hγ'
  set τ' : Ext ι φ s → ℝ := tauE s k c β D d with hτ'
  set M' : ℤ := M * ∏ j ∈ range s, ∏ f, w j f with hM'
  -- step 1: the coprime budget for the extended system
  have hcι : Fintype.card (Ext ι φ s) ≤ (4 * s + 2) * a := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    have h1 : s * (Fintype.card φ * 4) ≤ s * (a * 4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hφ)
    have e : (4 * s + 2) * a = s * (a * 4) + 2 * a := by ring
    omega
  have hcκ : Fintype.card (ExtR κ φ s) ≤ (4 * s + 2) * a := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have h1 : s * (Fintype.card φ * 2) ≤ s * (a * 4) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hφ (by norm_num))
    have e : (4 * s + 2) * a = s * (a * 4) + 2 * a := by ring
    omega
  have hcφ : Fintype.card φ ≤ (4 * s + 2) * a := hφ.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hak' : (4 * s + 2) * a ≤ k' := by
    have h1 : (4 * s + 2) * a ≤ 6 * k ^ 2 := by nlinarith
    have h2 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk1 (by norm_num)
    omega
  have hkk' : k ≤ k' := by
    have : k ≤ k ^ 8 := Nat.le_self_pow (by norm_num) k
    omega
  have hcop := hF (Ext ι φ s) (ExtR κ φ s) φ n s ((4 * s + 2) * a) k' hcι hcκ hcφ (by positivity) hak' hn0
    (hnk.trans hkk') (hsk.trans hkk')
  have hτ'b : ∀ v, 0 ≤ τ' v ∧ τ' v ≤ 1 / 4 := by
    have hβC : β * (C0 * k) ≤ 1 / 4 := by
      have := sz_tau hk1 hnk
      rw [hβ, hc, hC0R]
      convert this using 2
    have hβd : ∀ l, β * d l ≤ 1 / 4 := fun l => by
      have h1 : (d l : ℝ) ≤ C0 * k := by
        have : (d l : ℝ) ≤ C0 := by exact_mod_cast hdl l
        calc (d l : ℝ) ≤ C0 := this
          _ = C0 * 1 := (mul_one _).symm
          _ ≤ C0 * k := mul_le_mul_of_nonneg_left hkR (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_left h1 hβ0).trans hβC
    have hC0k : (1 : ℝ) ≤ C0 * k := by
      have : 1 ≤ C0 * k := Nat.one_le_iff_ne_zero.2 (by positivity)
      exact_mod_cast this
    have hk6 : (1 : ℝ) ≤ k ^ 6 := one_le_pow₀ hkR
    rintro (l | _ | ⟨j, f, ⟨_ | _ | _ | i, hi⟩⟩)
    · exact ⟨by simp only [hτ', tauE]; positivity, by simp only [hτ', tauE]; exact hβd l⟩
    · refine ⟨by simp only [hτ', tauE]; positivity, ?_⟩
      simp only [hτ', tauE]
      calc β = β * 1 := (mul_one _).symm
        _ ≤ β * (C0 * k) := mul_le_mul_of_nonneg_left hC0k hβ0
        _ ≤ 1 / 4 := hβC
    · refine ⟨by simp only [hτ', tauE]; positivity, ?_⟩
      simp only [hτ', tauE]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    · refine ⟨by simp only [hτ', tauE]; positivity, ?_⟩
      simp only [hτ', tauE]; push_cast [hD]; exact hβC
    · refine ⟨by simp only [hτ', tauE]; positivity, ?_⟩
      simp only [hτ', tauE]
      rw [div_le_iff₀ (by positivity)]
      have : 1 / (40 * (k : ℝ) ^ 6) ≤ 1 / 40 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    · refine ⟨by simp only [hτ', tauE]; positivity, ?_⟩
      simp only [hτ', tauE]
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 / c ≤ 1 / 8 := by rw [div_le_div_iff₀ hc0 (by norm_num)]; linarith
      have h2 : 2 / (40 * (k : ℝ) ^ 6) ≤ 1 / 20 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
  have hM'0 : M' ≠ 0 := mul_ne_zero hM0 (Finset.prod_ne_zero_iff.2 fun j hj =>
    Finset.prod_ne_zero_iff.2 fun f _ => (hw0 j (Finset.mem_range.1 hj) f).ne')
  have hwM : ∀ j < s, ∀ f, w j f ∣ M' := fun j hj f =>
    Dvd.dvd.mul_left ((Finset.dvd_prod_of_mem (fun f => w j f) (Finset.mem_univ f)).trans
      (Finset.dvd_prod_of_mem (fun j => ∏ f, w j f) (Finset.mem_range.2 hj))) M
  have hM'h : intLogHeight M' ≤ k' * J' := by
    have h1 : intLogHeight M' ≤ intLogHeight M + ∑ j ∈ range s, ∑ f, intLogHeight (w j f) := by
      refine (ih_mul M _).trans ?_
      have : intLogHeight (∏ j ∈ range s, ∏ f, w j f) ≤ ∑ j ∈ range s, ∑ f, intLogHeight (w j f) :=
        (ih_prod _ _).trans (Finset.sum_le_sum fun j _ => ih_prod _ _)
      linarith
    have h2 : ∑ j ∈ range s, ∑ f, intLogHeight (w j f) ≤ ∑ _j ∈ range s, ∑ _f : φ, J / 4 :=
      Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun f _ => hwJ j (Finset.mem_range.1 hj) f
    simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, nsmul_eq_mul] at h2
    have h3 : (s : ℝ) * (Fintype.card φ * (J / 4)) ≤ k * (k * (J / 4)) := by
      have hs : (s : ℝ) ≤ k := by exact_mod_cast hsk
      have hφ' : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ.trans hak
      have : (0 : ℝ) ≤ J / 4 := by positivity
      have : (Fintype.card φ : ℝ) * (J / 4) ≤ k * (J / 4) := mul_le_mul_of_nonneg_right hφ' this
      nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s), (Nat.cast_nonneg (Fintype.card φ) : (0 : ℝ) ≤ Fintype.card φ)]
    have h4 : (k : ℝ) * J + k * (k * (J / 4)) ≤ (k' : ℝ) * J' := by
      rw [hk', hJ']; push_cast
      have : (k : ℝ) ≤ k ^ 8 := le_self_pow₀ hkR (by norm_num)
      have : (k : ℝ) ^ 2 ≤ k ^ 8 := pow_le_pow_right₀ hkR (by norm_num)
      nlinarith [pow_pos hk0R 8]
    linarith [hMh]
  have hstage : ∀ j < s, (∀ f, g j f ≤ k' ∧ 0 < w j f ∧ w j f ∣ M' ∧ intLogHeight (w j f) ≤ J' / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f')) ∧ 0 ≤ γ' j ∧
      γ' j + 1 / (k' : ℝ) ≤ ∑ f, g j f * (intLogHeight (w j f) / J') := by
    intro j hj
    refine ⟨fun f => ⟨(hgk j hj f).trans hkk', hw0 j hj f, hwM j hj f, (hwJ j hj f).trans ?_⟩,
      (hu j hj).2.1, by positivity, ?_⟩
    · rw [hJ']; nlinarith
    · have hS : ∑ f, (g j f : ℝ) * (intLogHeight (w j f) / J') =
          (∑ f, (g j f : ℝ) * (intLogHeight (w j f) / J)) / (4 * k) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun f _ => ?_
        rw [hJ']; field_simp
      rw [hS]
      have hm0 : (m j : ℝ) ≤ c * γ j + n * k + 1 := (Nat.ceil_lt_add_one (show 0 ≤ c * γ j + n * k by
          have := hγ0 j hj; positivity)).le
      have hm1 : (m j : ℝ) ≤ 4 * ((n + 1) * k ^ 2) * γ j + n * k + 1 := by
        rw [hc, hC0R] at hm0; exact hm0
      have := sz_gamma (γ := γ j) (m := (m j : ℝ)) hk1 hnk (hγ0 j hj) (hγk j hj) hm1 (hu j hj).2.2.2
      rw [hγ', hβ, hc, hC0R]
      convert this using 3
  obtain ⟨q, hqp, hqM, hq2, hq⟩ := hcop J' (gad s 0) w g τ' γ' M' (by rw [hJ']; nlinarith)
    (fun v => hτ'b v) hstage hM'0 hM'h
  -- step 2: rescale at `q`
  have hq2le : 2 ≤ q := hqp.two_le
  set Λ : ℝ := Real.log q with hΛ
  have hΛ0 : 0 < Λ := Real.log_pos (by exact_mod_cast hq2le)
  obtain ⟨hΛJ, hFΛ⟩ := log_q_bound (F := F') hk1 hJB (by omega) hq2
  set L : ℕ := ⌈J / (c * Λ)⌉₊ with hL
  have hLlow : J / c ≤ L * Λ :=
    calc J / c = J / (c * Λ) * Λ := by field_simp
      _ ≤ L * Λ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hΛ0.le
  have hLhigh : L * Λ ≤ J / c + Λ :=
    calc (L : ℝ) * Λ ≤ (J / (c * Λ) + 1) * Λ :=
          mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hΛ0.le
      _ = J / c + Λ := by field_simp
  set y : Ext ι φ s → ℤ := yE s q L z w with hy
  set e : Ext ι φ s → ℕ := eE s q L d D w with he
  set ρ' : ExtR κ φ s → MvPolynomial (Ext ι φ s) ℤ := rhoE s d D ρ u'' with hρ'
  have hDk : (D : ℝ) * (J / c) ≤ D * (J / c) := le_rfl
  have hsize : ∀ v, (e v : ℝ) * Real.log q ≤ τ' v * J' ∧
      (F' : ℝ) * (intLogHeight (y v) - e v * Real.log q) ≤ J' := by
    rintro (l | _ | ⟨j, f, ⟨_ | _ | _ | i, hi⟩⟩)
    · simp only [he, eE, hy, yE, hτ', tauE]
      push_cast
      constructor
      · have h := sz_scaled (c := c) (L := (L : ℝ)) (x := (d l : ℝ)) hk1 (Nat.cast_nonneg _) hLhigh hΛJ
        rw [← hβ, ← hJ'] at h; exact h
      · refine sz_paid hF0 ?_ hJ'0
        have h1 : τ l ≤ d l / c := by rw [le_div_iff₀ hc0]; linarith [hcd l]
        calc intLogHeight (z l) ≤ τ l * J := (hz l).1
          _ ≤ d l / c * J := mul_le_mul_of_nonneg_right h1 hJ0.le
          _ = d l * (J / c) := by ring
          _ ≤ d l * (L * Λ) := mul_le_mul_of_nonneg_left hLlow (Nat.cast_nonneg _)
          _ = L * d l * Λ := by ring
    · simp only [he, eE, hy, yE, hτ', tauE]
      constructor
      · have h := sz_scaled (c := c) (L := (L : ℝ)) (x := 1) hk1 zero_le_one hLhigh hΛJ
        rw [← hβ, ← hJ', mul_one, mul_one] at h; exact h
      · refine sz_paid hF0 ?_ hJ'0
        rw [ih_one]; positivity
    · have hwp := hw0 j j.2 f
      obtain ⟨_, hμ1, hμ2⟩ := mu_facts hq2le hwp
      simp only [he, eE, hy, yE, hτ', tauE]
      rw [ih_of_pos hwp]
      exact sz_X0 hk1 hJ0.le hμ1 hμ2 (by rw [← ih_of_pos hwp]; exact hwJ j j.2 f) hFΛ
    · have hwp := hw0 j j.2 f
      obtain ⟨⟨hqμ, _⟩, hμ1, _⟩ := mu_facts hq2le hwp
      simp only [he, eE, hy, yE, hτ', tauE]
      push_cast
      constructor
      · have h := sz_scaled (c := c) (L := (L : ℝ)) (x := (D : ℝ)) hk1 (Nat.cast_nonneg _) hLhigh hΛJ
        rw [← hβ, ← hJ'] at h; exact h
      · rw [ih_of_pos (pow_pos (by exact_mod_cast hqp.pos) _)]
        push_cast
        rw [Real.log_pow]
        have hev : eval z (u'' j f) = w j f := by rw [hu''e j j.2]
        have hlw := logw_bound (u'' j f) z τ d hc0 hJ0.le (huH j j.2 f) (fun l => (hz l).1) hcd (hDu j f)
          (by rw [hev]; exact hwp)
        rw [hev] at hlw
        have hls := log_card_support_le (u'' j f) (huk j j.2 f) (hι.trans hak)
        have hls' : (F' : ℝ) * Real.log (u'' j f).support.card ≤ J :=
          (mul_le_mul_of_nonneg_left hls hF0).trans hFkJ
        exact sz_X1 hk1 (Nat.cast_nonneg D) hLlow hμ1 hlw (by linarith) (by exact_mod_cast hFBn) hF0 hJ0.le hls'
    · have hwp := hw0 j j.2 f
      obtain ⟨_, hμ1, hμ2⟩ := mu_facts hq2le hwp
      simp only [he, eE, hy, yE, hτ', tauE]
      push_cast
      constructor
      · have h := sz_X2 hk1 hμ1 (by rw [← ih_of_pos hwp]; exact hwJ j j.2 f) hΛJ
        rw [← hJ'] at h; exact h
      · refine sz_paid hF0 ?_ hJ'0
        have h0 : 0 ≤ (q : ℤ) ^ (L + muE q (w j f) + 1) % w j f := Int.emod_nonneg _ hwp.ne'
        have h1 : (q : ℤ) ^ (L + muE q (w j f) + 1) % w j f < w j f := Int.emod_lt_of_pos _ hwp
        have h2 : |(((q : ℤ) ^ (L + muE q (w j f) + 1) % w j f : ℤ) : ℝ)| ≤ (w j f : ℝ) := by
          rw [abs_of_nonneg (by exact_mod_cast h0)]; exact_mod_cast h1.le
        have h3 := ih_le_of_abs_le (by exact_mod_cast hwp) h2
        linarith
    · have hwp := hw0 j j.2 f
      obtain ⟨⟨hqμ, _⟩, _, _⟩ := mu_facts hq2le hwp
      obtain ⟨h0, h1⟩ := y3_facts (L := L) hwp hqμ
      simp only [he, eE, hy, yE, hτ', tauE]
      push_cast
      constructor
      · exact sz_X3 hk1 hLhigh hΛJ
      · refine sz_paid hF0 ?_ hJ'0
        have h2 : |(((q : ℤ) ^ (L + muE q (w j f) + 1) / w j f : ℤ) : ℝ)| ≤ (q : ℝ) ^ (L + 1) := by
          rw [abs_of_nonneg (by exact_mod_cast h0)]; exact_mod_cast h1
        have h3 := ih_le_of_abs_le (one_le_pow₀ (by exact_mod_cast hqp.one_lt.le)) h2
        rw [Real.log_pow] at h3; push_cast at h3; exact h3
  have hkD : 2 ≤ k + D := by
    have : 2 ≤ D := by
      rw [hD, hC0]
      have : 2 ≤ (n + 1) * k ^ 2 := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
      exact le_trans this (Nat.le_mul_of_pos_right _ (by omega))
    omega
  have hkDk' : k + D ≤ k' := by
    obtain ⟨h1, _⟩ := nat_params (C0 := C0) (D := D) (A := (C0 + n) * k) (M0 := C0 * k ^ 2 + n * k + 1)
      (e0 := (C0 + n) * k + (C0 * k ^ 2 + n * k + 1))
      (Bc := k * (k + D) + 2 * n * k + ((C0 + n) * k + (C0 * k ^ 2 + n * k + 1)) + k) hk1 hnk rfl rfl rfl rfl rfl rfl
    have : k + D ≤ k * (k + D) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hrel : ∀ i, CharZeroCondition k' F' J' (ρ' i) ∧
      aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ' i) = 0 := by
    intro i
    obtain ⟨hdeg, hco⟩ := rhoE_charZero s d D ρ u'' hkD hρk huk (by positivity) hρH huH i
    refine ⟨⟨hdeg.trans hkDk', fun b => ?_⟩, ?_⟩
    · have h1 := hco b
      have h2 : (F' : ℝ) * (J / Bn) ≤ J := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        have := mul_le_mul_of_nonneg_right (show (F' : ℝ) ≤ Bn by exact_mod_cast hFBn) hJ0.le
        linarith
      calc (F' : ℝ) * intLogHeight ((ρ' i).coeff b) ≤ F' * (J / Bn + 2) := mul_le_mul_of_nonneg_left h1 hF0
        _ = F' * (J / Bn) + 2 * F' := by ring
        _ ≤ J + 2 * J := by linarith
        _ ≤ J' := by rw [hJ']; nlinarith
    · exact rhoE_vanish s d D ρ u'' hDρ hDu q L (by omega) z (fun i => (hρ i).2) w
        (fun j hj f => by rw [hu''e j hj]) hw0 i
  have hpl : ∀ j < s, ∀ f, y (gad s 0 j f) = w j f := by
    intro j hj f
    show y (gad s 0 ((⟨j, hj⟩ : Fin s) : ℕ) f) = _
    rw [gad_of_lt]; rfl
  obtain ⟨p, hpF, hpqM, hkp, hnull⟩ := hq y e ρ' hsize hrel hpl
  haveI := hpF
  refine ⟨p, hpF, ?_, by omega, ?_⟩
  · intro hpM
    exact hpqM (Dvd.dvd.mul_left (Dvd.dvd.mul_right hpM _) _)
  intro P hP
  set K := ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p with hK
  -- the inverse of `q` mod `p^n`
  have hpq : ¬ (p : ℤ) ∣ q := fun h => hpqM (Dvd.dvd.mul_right h _)
  have hcopq : IsCoprime (q : ℤ) ((p : ℤ) ^ n) := by
    have h1 : Nat.Coprime p q := (Nat.Prime.coprime_iff_not_dvd hpF.out).2 (by exact_mod_cast hpq)
    have h2 : Nat.Coprime q (p ^ n) := (Nat.Coprime.pow_left n h1).symm
    have := Nat.isCoprime_iff_coprime.2 h2
    push_cast at this; exact this
  obtain ⟨qinv, bb, hqb⟩ := hcopq
  have hqinvM : (q : ℤ) * qinv ≡ 1 [ZMOD (p : ℤ) ^ n] := by
    rw [Int.modEq_iff_dvd]; exact ⟨bb, by linear_combination -hqb⟩
  have hpqinv : ¬ (p : ℤ) ∣ qinv := by
    intro h
    have h1 : (p : ℤ) ∣ qinv * q + bb * (p : ℤ) ^ n :=
      dvd_add (Dvd.dvd.mul_right h _) (Dvd.dvd.mul_left (dvd_pow_self _ hn0.ne') _)
    rw [hqb] at h1
    have := Int.eq_one_of_dvd_one (by positivity) h1
    have h2 := hpF.out.one_lt
    omega
  set z' : Ext ι φ s → ℤ := fun v => y v * qinv ^ e v with hz'
  have hZ : Arithmetic.E.ZMODCondition q ((p : ℤ) ^ n) y e z' := by
    intro v
    show (q : ℤ) ^ (e v) * (y v * qinv ^ (e v)) ≡ y v [ZMOD _]
    have : (q : ℤ) ^ (e v) * (y v * qinv ^ (e v)) = y v * ((q : ℤ) * qinv) ^ (e v) := by ring
    rw [this]
    calc y v * ((q : ℤ) * qinv) ^ (e v) ≡ y v * 1 ^ (e v) [ZMOD _] := (hqinvM.pow _).mul_left _
      _ = y v := by rw [one_pow, mul_one]
  have hNS := hnull z' hZ
  -- step 3: map the original null space into the extended one
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = (C0 + n) * k := ⟨_, rfl⟩
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, M0 = C0 * k ^ 2 + n * k + 1 := ⟨_, rfl⟩
  obtain ⟨e0, he0⟩ : ∃ e0 : ℕ, e0 = A + M0 := ⟨_, rfl⟩
  obtain ⟨Bc, hBc⟩ : ∃ Bc : ℕ, Bc = k * (k + D) + 2 * n * k + e0 + k := ⟨_, rfl⟩
  obtain ⟨hpar1, hpar2⟩ := nat_params (C0 := C0) (D := D) (A := A) (M0 := M0) (e0 := e0) (Bc := Bc)
    hk1 hnk rfl rfl hA hM0 he0 hBc
  have hmM : ∀ j < s, m j ≤ M0 := by
    intro j hj
    have h1 : (m j : ℝ) < c * γ j + n * k + 1 := Nat.ceil_lt_add_one (by have := hγ0 j hj; positivity)
    have h2 : c * γ j ≤ C0 * k ^ 2 := by
      rw [hc]
      have := mul_le_mul_of_nonneg_left (hγk j hj) (show (0 : ℝ) ≤ 4 * C0 by positivity)
      linarith
    have h3 : (m j : ℝ) < (M0 : ℝ) := by rw [hM0]; push_cast; linarith
    exact_mod_cast h3.le
  have hDk : k * D = C0 * k ^ 2 := by rw [hD]; ring
  have hn1 : n - 1 ≤ n := Nat.sub_le n 1
  have hCn : (C0 + (n - 1)) * k ≤ A := by rw [hA]; exact Nat.mul_le_mul_right _ (by omega)
  have hn1k : (n - 1) * k ≤ n * k := Nat.mul_le_mul_right _ hn1
  have hEl : ((e0 * p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = e0 := lam_cancel hn0 e0
  have hNl : ∀ j, ((m j * p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = m j := fun j => lam_cancel hn0 (m j)
  set r' : ExtR κ φ s → WittVector p (idealMvPowerSeries K (fun _ : Ext ι φ s => n)) :=
    fun i => aeval (aevalIdentity p (fun _ : Ext ι φ s => n) K) (ρ' i) with hr'
  have hP'' : P ∈ null p K n k (rOrig (p := p) K n ρ) τ γ
      (fun j f => grpOver p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) (u'' j f)) ^ g j f) s := by
    rw [← null_congr K n k _ τ γ (fun j f => grpOver p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K)
      (u j f)) ^ g j f) _ s (fun j hj => by funext f; rw [hu''e j hj f]) s le_rfl]
    exact hP
  have hone : (1 : idealMvPowerSeries K (fun _ : ι => n)) ∈ submoduleDep p (fun _ : ι => n) K 1 k := by
    rw [mem_submoduleDep_iff, mem_polyF]
    intro a ha
    have : a = 0 := by
      by_contra h
      exact (mem_support_iff.1 ha) (by rw [coeff_one, if_neg (Ne.symm h)])
    subst this
    simp [wt]
  have hmap := null_map K n hn0 Sum.inl (tvE s) d (wEx s d) k k' D ρ (fun _ => D) τ γ u'' g (fun _ _ => D) r' τ' γ'
    (gad s 0) (gad s 1) (e0 * p ^ (n - 1)) s (dmax := (C0 : ℝ)) (δ' := ((k + D : ℕ) : ℝ)) (BN := 0)
    (Bc := (Bc : ℝ))
    (fun _ => rfl) rfl (fun l => inl_ne_tvE s l) (fun l => by exact_mod_cast hdl l) (Nat.cast_nonneg _)
    hDρ (fun _ => le_rfl) hDu
    (fun w h1 h2 G hG => RM_mem_S K n k' r' _ Sum.inl (fun i => rfl) h1 (h2.trans (by exact_mod_cast hkk')) hG)
    (fun j hj f => grpOver_mem_S K n k' r' hn0 (by omega) ρ' (fun i => rfl) (Sum.inr (⟨j, hj⟩, f, ⟨0, by norm_num⟩)))
    (fun j hj f => by
      exact_mod_cast (rhoE_charZero s d D ρ u'' hkD hρk huk (by positivity) hρH huH
        (Sum.inr (⟨j, hj⟩, f, ⟨0, by norm_num⟩))).1)
    (by exact_mod_cast hkD)
    (fun j hj f => by
      rw [hEl]; exact_mod_cast (nat_stage hn0 rfl rfl hA hM0 he0 hBc (hgk j hj f)).1)
    (by
      rw [hEl]
      rcases Nat.eq_zero_or_pos s with hs | hs
      · exact_mod_cast (nat_stage (g := 0) hn0 rfl rfl hA hM0 he0 hBc (Nat.zero_le _)).2.1
      · exact_mod_cast (nat_stage (g := 0) hn0 rfl rfl hA hM0 he0 hBc (Nat.zero_le _)).2.1)
    (fun j hj f => by
      rw [hEl]; exact_mod_cast (nat_stage hn0 rfl rfl hA hM0 he0 hBc (hgk j hj f)).2.2.1)
    (fun j hj f => by
      rw [hEl]; exact_mod_cast (nat_stage hn0 rfl rfl hA hM0 he0 hBc (hgk j hj f)).2.2.2.1)
    (by
      rw [hEl]; exact_mod_cast (nat_stage (g := 0) hn0 rfl rfl hA hM0 he0 hBc (Nat.zero_le _)).2.2.2.2.1)
    (by
      rw [hEl]; exact_mod_cast (nat_stage (g := 0) hn0 rfl rfl hA hM0 he0 hBc (Nat.zero_le _)).2.2.2.2.2.1)
    (gad s 2) (gad s 3)
    (fun j hj f => grpOver_mem_S K n k' r' hn0 (by omega) ρ' (fun i => rfl) (Sum.inr (⟨j, hj⟩, f, ⟨1, by norm_num⟩)))
    hc0.le hdc hβ0 (fun l => rfl) rfl (fun j => m j * p ^ (n - 1)) (fun j => e0 - m j)
    (fun j hj => by
      have := hmM j hj
      rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)])
    (fun j hj => by
      have : (C0 + (n - 1)) * k ≤ e0 - m j := by have := hmM j hj; omega
      exact_mod_cast this)
    (fun j _ => by rw [hNl]; exact Nat.le_ceil _)
    (fun j _ => by rw [hNl])
    (fun j hj => by
      rw [hNl]
      have : n * k + m j ≤ k' := by have := hmM j hj; omega
      exact_mod_cast this)
    (fun j hj f => by
      have : Bc + (e0 - m j + g j f) * 2 + (e0 - m j) ≤ k' := by have := hgk j hj f; omega
      exact_mod_cast this)
    (fun j hj f => by
      rw [hNl]
      have : g j f + (e0 - m j + g j f) * 2 + (n * k + m j) ≤ k' := by
        have := hgk j hj f; have := hmM j hj; omega
      exact_mod_cast this)
    s le_rfl P hP'' 1 hone
  have h0 := ev_mul_zero K n (wittVector_2 p K z') hNS hmap
  rw [mul_one] at h0
  -- step 4: transfer the vanishing back
  have hPW : P ∈ submoduleDep p (fun _ : ι => n) K 1 k := null_le_W K n k _ τ γ _ s hP
  rw [mem_submoduleDep_iff] at hPW
  have hZΦ := Φ_dwc K n (Sum.inl : ι → Ext ι φ s) (tvE (ι := ι) (φ := φ) s) d (wEx s d) (fun _ => rfl) rfl (dmax := (C0 : ℝ))
    (fun l => by exact_mod_cast hdl l) hPW (by positivity)
  have hN := dw_le_of_mem K n (wEx (ι := ι) (φ := φ) s d) (N := e0 * p ^ (n - 1))
    ((polyFil _ K _).mono (by
      rw [hEl]
      have : (C0 + (n - 1)) * k ≤ e0 := by omega
      exact_mod_cast this) hZΦ)
  have hc0' : ((wittVector_2 p K z') (tvE s)).coeff 0 ≠ 0 := by
    show ((z' (tvE s) : ℤ) : WittVector p K).coeff 0 ≠ 0
    rw [intCast_coeff_zero]
    simp only [hz', hy, yE, he, eE, tvE, one_mul]
    push_cast
    exact pow_ne_zero _ (fun h => hpqinv ((CharP.intCast_eq_zero_iff K p qinv).1 h))
  have hzz : ∀ l, WittVector.truncate n (wittVector_2 p K z' (Sum.inl l)) =
      WittVector.truncate n (wittVector_2 p K z l * wittVector_2 p K z' (tvE s) ^ d l) := by
    intro l
    congr 1
    show ((z' (Sum.inl l) : ℤ) : WittVector p K) = ((z l : ℤ) : WittVector p K) * ((z' (tvE s) : ℤ) : WittVector p K) ^ d l
    simp only [hz', hy, yE, he, eE, tvE]
    rw [one_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow, pow_mul]
  exact transfer K n Sum.inl (tvE s) d (wEx s d) (fun _ => rfl) rfl hn0 P (e0 * p ^ (n - 1)) hN
    (wittVector_2 p K z') hc0' (wittVector_2 p K z) hzz h0

end OwnAbc.Step4
