import OwnAbc.S05AExist
import OwnAbc.S05ADeriv

/-!
# Step 5a: the auxiliary form (assembly, `_141 ⇒ _6`)

Status: **ours** (Mathlib + our `S05A*` files + the release's *definitions*). `step5a-math.md`, §5. Proves the
release's statement `PrimeCharPCondition_6` (`auxiliaryForm`).

Run the existence step with the three matrices `B'_0 = 1`, `B'_1 = swap`, `B'_2 = [[1, −1], [0, 1]]`, inverses
`B_v`, chosen so that `B'_v (t^e u, s)` is the release's chart point `σ_v`.

* `Q_0 = P` and `Q_1 = P(y, x)` give the two degree bounds (`mdeg_x ≥ D + i` for `P` and for `P(y, x)`, total `N`).
* `_141`'s chart bound for `Q_v`, then `_126` (chart ⇒ divisibility) and `_78` (derivatives), give the `t_0`-order
  of `(D_I P)(σ_v)`: at least `(e−1) D p^m − (e+m)·mdeg I`, which is the release's bound after dividing by `p^m`.
-/

noncomputable section

namespace OwnAbc.Step5A
open MvPolynomial OwnAbc.WittWeight
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.ChartVanishingPolynomial

/-! ## Generic facts -/

theorem le_of_dvd_X_pow_mul {σ R : Type*} [CommRing R] (v : σ) {g k : ℕ} {G : MvPolynomial σ R}
    (h : X v ^ g ∣ X v ^ k * G) {a : σ →₀ ℕ} (ha : a ∈ G.support) : g ≤ a v + k := by
  classical
  obtain ⟨q, hq⟩ := h
  have h1 : (X v ^ k * G).coeff (Finsupp.single v k + a) = G.coeff a := by
    rw [X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  rw [hq, X_pow_eq_monomial, coeff_monomial_mul'] at h1
  split_ifs at h1 with hle
  · have := Finsupp.single_le_iff.1 hle
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    omega
  · exact absurd h1.symm (mem_support_iff.1 ha)

variable {p : ℕ} [hp : Fact p.Prime]

theorem vLt_apply (T : Finset (Fin 2)) (l : Fin 2) : valuationLtOne_2 T l = if l ∈ T then (1 : ℝ) else 0 := rfl

theorem natDB_apply {m : ℕ} (v : elimInr (depInProof 2 (m + 1))) :
    natDegreeBound p v = (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1) := rfl

theorem wW_apply {m : ℕ} (ω : Fin 2 → ℝ) (v : elimInr (depInProof 2 (m + 1))) :
    OwnAbc.WittTaylor.wW p (depInProof 2 (m + 1)) ω v = ω v.1.1 * natDegreeBound p v := rfl

section Setup
variable (K : Type) [Field K] (m : ℕ)

local notation "σ2" => elimInr (depInProof 2 (m + 1))
local notation "R2" => idealMvPowerSeries K (depInProof 2 (m + 1))
local notation "id2" => aevalIdentity p (depInProof 2 (m + 1)) K

theorem ev_ident (Q : R2) : ev K (depInProof 2 (m + 1)) id2 Q = Q := by
  rw [OwnAbc.WittTaylor.ev_def]
  have : (fun v : σ2 => (id2 v.1.1).coeff v.1.2) = X := funext fun v => by
    rw [OwnAbc.WittTaylor.aevalIdentity_coeff, dif_pos v.2]
    rfl
  rw [this, aeval_X_left_apply]

/-- `ev z ∘ (B'·)` is evaluation at `B'·z`. -/
theorem ev_comp_act {S : Type} [CommRing S] [Algebra K S] (z : Pt p (Fin 2) S)
    (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (Q : R2) :
    ev K (depInProof 2 (m + 1)) z (arithmeticActionAevalIdentity p K m B' Q) = ev K (depInProof 2 (m + 1)) (act B' z) Q := by
  rw [action_eq_ev, map_ev]
  refine ev_congr (fun l => ?_) Q
  show Agree (m + 1) (WittVector.map _ (act B' id2 l)) _
  rw [map_act]
  refine Agree.act B' (fun k j hj => ?_) l
  rw [WittVector.map_coeff, OwnAbc.WittTaylor.aevalIdentity_coeff, dif_pos hj]
  exact ev_X (K := K) (dep := depInProof 2 (m + 1)) z ⟨(k, j), hj⟩

/-! ## The three matrices -/

/-- The swap. -/
def swapM (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] : Matrix (Fin 2) (Fin 2) (WittVector p K) := !![0, 1; 1, 0]

/-- `[[1, −1], [0, 1]]`. -/
def shearM (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] : Matrix (Fin 2) (Fin 2) (WittVector p K) := !![1, -1; 0, 1]

/-- `[[1, 1], [0, 1]]`. -/
def shearI (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] : Matrix (Fin 2) (Fin 2) (WittVector p K) := !![1, 1; 0, 1]

/-- `B'_v`. -/
def Bp (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] : Fin 3 → Matrix (Fin 2) (Fin 2) (WittVector p K) :=
  ![1, swapM p K, shearM p K]

/-- `B_v = B'_v⁻¹`. -/
def Bi (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] : Fin 3 → Matrix (Fin 2) (Fin 2) (WittVector p K) :=
  ![1, swapM p K, shearI p K]

theorem Bp_0 : Bp p K 0 = 1 := rfl
theorem Bp_1 : Bp p K 1 = swapM p K := rfl
theorem Bp_2 : Bp p K 2 = shearM p K := rfl
theorem Bi_0 : Bi p K 0 = 1 := rfl
theorem Bi_1 : Bi p K 1 = swapM p K := rfl
theorem Bi_2 : Bi p K 2 = shearI p K := rfl

theorem Bp_mul (v : Fin 3) : Bp p K v * Bi p K v = 1 := by
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 by fin_cases v <;> simp) with rfl | rfl | rfl
  · rw [Bp_0, Bi_0, mul_one]
  · rw [Bp_1, Bi_1, swapM, Matrix.mul_fin_two, Matrix.one_fin_two]; simp
  · rw [Bp_2, Bi_2, shearM, shearI, Matrix.mul_fin_two, Matrix.one_fin_two]; simp

theorem act_one_mat {S : Type} [CommRing S] [Algebra K S] (z : Pt p (Fin 2) S) : act (Bp p K 0) z = z := by
  funext l
  rw [act_apply, Fin.sum_univ_two, Bp_0]
  rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl <;> simp [Matrix.one_apply]

theorem act_swap {S : Type} [CommRing S] [Algebra K S] (z : Pt p (Fin 2) S) :
    act (Bp p K 1) z = ![z 1, z 0] := by
  funext l
  rw [act_apply, Fin.sum_univ_two, Bp_1, swapM]
  fin_cases l <;> simp

/-- `B'_v (t^e u, s)` is the release's chart point `σ_v`. -/
theorem act_sig (v : Fin 3) (e : ℕ) : act (Bp p K v) (supportMatrix p K m e) = sigInProof p K m v e := by
  funext l
  rw [act_apply, Fin.sum_univ_two]
  have s0 : supportMatrix p K m e 0 = id3 (p := p) (m := m) K 1 ^ e * id3 (p := p) (m := m) K 2 := rfl
  have s1 : supportMatrix p K m e 1 = id3 (p := p) (m := m) K 0 := rfl
  rw [s0, s1]
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 by fin_cases v <;> simp) with rfl | rfl | rfl <;>
    rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl
  · show _ = id3 (p := p) (m := m) K 1 ^ e * id3 (p := p) (m := m) K 2
    rw [Bp_0]; simp
  · show _ = id3 (p := p) (m := m) K 0
    rw [Bp_0]; simp
  · show _ = id3 (p := p) (m := m) K 0
    rw [Bp_1, swapM]; simp
  · show _ = id3 (p := p) (m := m) K 1 ^ e * id3 (p := p) (m := m) K 2
    rw [Bp_1, swapM]; simp
  · show _ = id3 (p := p) (m := m) K 1 ^ e * id3 (p := p) (m := m) K 2 - id3 (p := p) (m := m) K 0
    rw [Bp_2, shearM]; simp; ring
  · show _ = id3 (p := p) (m := m) K 0
    rw [Bp_2, shearM]; simp

/-! ## The degree bounds -/

theorem asIdeal_split (a : σ2 →₀ ℕ) :
    asIdealEqP p (1 : Fin 2 → ℝ) a = asIdealEqP p (valuationLtOne_2 {0}) a + asIdealEqP p (valuationLtOne_2 {1}) a := by
  rw [OwnAbc.WittTaylor.asIdealEqP_eq, OwnAbc.WittTaylor.asIdealEqP_eq, OwnAbc.WittTaylor.asIdealEqP_eq, ← wt_add_fun]
  congr 1; funext v
  rw [wW_apply, wW_apply, wW_apply, vLt_apply, vLt_apply, Pi.one_apply]
  rcases Fin.exists_fin_two.1 ⟨v.1.1, rfl⟩ with h | h <;> simp [h]

/-- From `P(y, x)`'s bound on `x` to `P`'s bound on `y`. -/
theorem swap_bound [CharP K p] {γ : ℝ} {P : R2}
    (hQ : ∀ b ∈ (arithmeticActionAevalIdentity p K m (Bp p K 1) P).support, γ ≤ asIdealEqP p (valuationLtOne_2 {0}) b)
    {a : σ2 →₀ ℕ} (ha : a ∈ P.support) : γ ≤ asIdealEqP p (valuationLtOne_2 {1}) a := by
  set Q := arithmeticActionAevalIdentity p K m (Bp p K 1) P
  have hPQ : P = ev K (depInProof 2 (m + 1)) (act (Bp p K 1) id2) Q := by
    rw [ev_comp_act]
    conv_rhs => rw [show act (Bp p K 1) (act (Bp p K 1) id2) = act (Bp p K 1) (act (Bi p K 1) id2) by
      rw [Bp_1, Bi_1]]
    rw [act_act (Bp_mul K 1), ev_ident]
  have hQ' : Q ∈ polyF (fun v => -OwnAbc.WittTaylor.wW p (depInProof 2 (m + 1)) (valuationLtOne_2 {0}) v) (-γ) :=
    (mem_polyF _ _ _).2 fun b hb => by
      rw [neg_wt, ← OwnAbc.WittTaylor.asIdealEqP_eq]; linarith [hQ b hb]
  have hP : P ∈ polyF (fun v => -OwnAbc.WittTaylor.wW p (depInProof 2 (m + 1)) (valuationLtOne_2 {1}) v) (-γ) := by
    rw [hPQ]
    refine ev_mem p K (polyFil σ2 K _) (fun r => C_mem_polyF _ r) _ _ (fun t => ?_) hQ'
    rw [act_swap]
    obtain ⟨⟨l, j⟩, hj⟩ := t
    rcases Fin.exists_fin_two.1 ⟨l, rfl⟩ with rfl | rfl
    · show (id2 1).coeff j ∈ _
      rw [OwnAbc.WittTaylor.aevalIdentity_coeff, dif_pos hj]
      refine (polyFil σ2 K _).mono (le_of_eq ?_) (X_mem_polyF _ _)
      show -(valuationLtOne_2 {1} (1 : Fin 2) * natDegreeBound p _) = -(valuationLtOne_2 {0} (0 : Fin 2) * natDegreeBound p _)
      rw [vLt_apply, vLt_apply]; simp only [Finset.mem_singleton, if_true, one_mul]; rfl
    · show (id2 0).coeff j ∈ _
      rw [OwnAbc.WittTaylor.aevalIdentity_coeff, dif_pos hj]
      refine (polyFil σ2 K _).mono (le_of_eq ?_) (X_mem_polyF _ _)
      show -(valuationLtOne_2 {1} (0 : Fin 2) * natDegreeBound p _) = -(valuationLtOne_2 {0} (1 : Fin 2) * natDegreeBound p _)
      rw [vLt_apply, vLt_apply]; simp
  have := (mem_polyF _ _ _).1 hP a ha
  rw [neg_wt, ← OwnAbc.WittTaylor.asIdealEqP_eq] at this
  linarith

end Setup

/-! ## The release's `_6` -/

/-- **The auxiliary form** (release `PrimeCharPCondition_6`). -/
theorem auxiliaryForm_own : PrimeCharPCondition_6 := by
  intro p _ K _ _ m D i N T hT hm hi hpar
  obtain ⟨P, hP0, hPN, hQ⟩ := existence_own p K m 3 D i N T (Bp p K) (by norm_num) hT hm hi hpar
  refine ⟨P, hP0, hPN, ?_, ?_⟩
  · intro j
    show P ∈ restrictSupport K {a | asIdealEqP p (valuationLtOne_2 {j}) a ≤ (N : ℝ) - D - i}
    rw [mem_restrictSupport_iff]
    intro a ha
    have hN : asIdealEqP p (1 : Fin 2 → ℝ) a = N := by
      have : P ∈ restrictSupport K {a | asIdealEqP p (1 : Fin 2 → ℝ) a = N} := hPN
      exact ((mem_restrictSupport_iff K).1 this) ha
    have hlow : ∀ v : Fin 3, ∀ b ∈ (arithmeticActionAevalIdentity p K m (Bp p K v) P).support,
        ((D : ℝ) + i) ≤ asIdealEqP p (valuationLtOne_2 {0}) b := fun v b hb => by
      have : arithmeticActionAevalIdentity p K m (Bp p K v) P ∈
          restrictSupport K {a | ((D : ℝ) + i) ≤ asIdealEqP p (valuationLtOne_2 {0}) a} := by
        have h := (hQ v).1
        push_cast at h
        exact h
      exact ((mem_restrictSupport_iff K).1 this) hb
    have h0 : ((D : ℝ) + i) ≤ asIdealEqP p (valuationLtOne_2 {0}) a := by
      have e0 : arithmeticActionAevalIdentity p K m (Bp p K 0) P = P := by
        rw [action_eq_ev]
        show ev K _ (act (Bp p K 0) (aevalIdentity p (depInProof 2 (m + 1)) K)) P = P
        rw [act_one_mat, ev_ident]
      exact hlow 0 a (by rw [e0]; exact ha)
    have h1 := swap_bound K m (hlow 1) ha
    have hs := asIdeal_split (p := p) m a
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;> simp only [Set.mem_setOf_eq] <;> linarith
  · intro v e hpe
    have he1 : 1 ≤ e := Nat.pos_of_ne_zero fun h => hpe (h ▸ dvd_zero p)
    set g := (e - 1) * (D * p ^ m)
    have hc := (hQ v).2 e he1
    have hdiv := chartDiv_own p K m e g _ hpe hc
    rw [ev_comp_act] at hdiv
    refine (Submodule.mem_iInf _).2 fun I => Submodule.mem_comap.2 ?_
    have hd := deriv_own p K m (Bi p K v) (Bp p K v) e g P I (Bp_mul K v) hdiv
    rw [show WittVectorDegrees.arithmeticActionImpl (Bp p K v) (supportMatrix p K m e) = sigInProof p K m v e from
      act_sig K m v e] at hd
    show (ev K (depInProof 2 (m + 1)) (sigInProof p K m v e))
      (ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.D p K I P) ∈
      restrictSupport K {a | (((e : ℝ) - 1) * D - ((e : ℝ) + m + 1) * asIdealEqP p 1 I) ≤
      (a (succPos m) : ℝ) / (p : ℝ) ^ m}
    rw [mem_restrictSupport_iff]
    intro a ha
    have hle := le_of_dvd_X_pow_mul (succPos m) hd ha
    have hk : asIdealEqP p (1 : Fin 2 → ℝ) I * (p : ℝ) ^ m =
        ((mapDomainEqDegree p I 0 + mapDomainEqDegree p I 1 : ℕ) : ℝ) := by
      rw [asIdeal_mul, ← mdegT_eq, mdegT, natWeight_cast]
      congr 1; funext v; simp
    have hpm : (0 : ℝ) < (p : ℝ) ^ m := by
      have := (Fact.out : p.Prime).pos; positivity
    have hA : 0 ≤ asIdealEqP p (1 : Fin 2 → ℝ) I := by
      have : (0 : ℝ) ≤ ((mapDomainEqDegree p I 0 + mapDomainEqDegree p I 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [← hk] at this
      exact nonneg_of_mul_nonneg_left this hpm
    have hle' : ((e : ℝ) - 1) * D * (p : ℝ) ^ m ≤
        (a (succPos m) : ℝ) + ((e : ℝ) + m) * (asIdealEqP p (1 : Fin 2 → ℝ) I * (p : ℝ) ^ m) := by
      rw [hk]
      have : ((g : ℕ) : ℝ) ≤ ((a (succPos m) + (e + m) * (mapDomainEqDegree p I 0 + mapDomainEqDegree p I 1) : ℕ) : ℝ) := by
        exact_mod_cast hle
      simp only [g] at this
      push_cast [Nat.cast_sub he1] at this
      push_cast
      linarith [this, mul_assoc ((e : ℝ) - 1) (D : ℝ) ((p : ℝ) ^ m)]
    simp only [Set.mem_setOf_eq]
    rw [le_div_iff₀ hpm]
    nlinarith

end OwnAbc.Step5A
