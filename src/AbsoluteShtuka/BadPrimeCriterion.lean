import Mathlib
import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep

/-!
# `p = 11` is an admissible but bad prime for `Arithmetic.IntegerPrimeVanishingCriterion`

Data (research memo `bad-primes-n2`): `ι = Unit` (one variable `x`), `κ = Empty` (no relations),
`φ = Fin 2`, Witt length `n = 1`, `s = 1` stage, `k = 8`, `z = 10⁶`, stage-0 factors
`u₀ = (X³ - X² - X - 1, X² + X - 1)` with `g = 2`, `τ = 1/12`, `γ₀ = 2/3`, `M = 1`, `J = 72 log 10`.

* `admissible`: these data satisfy every hypothesis of the criterion (any `Q`, any `J₀ ≤ 144`).
* `not_goodAt_eleven`: the per-prime clause fails at `p = 11`. The witness is
  `W = (x² + 6x + 8)² (x² + x - 1)² = lcm(u₁², u₂²) mod 11 = u₁² u₂² / (x - 7)²` (degree 8, `τ`-weight `2/3`).
  It lies in `null … 1` because `W = u₁² (x + 8)² = u₂² (x² + 6x + 8)²` in characteristic 11, and
  `W(10⁶) ≡ W(1) = (15 · 1)² ≢ 0 mod 11`.
* `criterion_prime_ne_eleven`: so any prime the criterion supplies for these data is `≠ 11`.

`GoodAt` is copied verbatim from `AbsoluteShtuka.Criterion.GoodAt` (`CriterionBasics.lean`), to avoid importing
that file; it is the per-prime clause of the criterion (`criterion_prime_ne_eleven` feeds the criterion's output
straight into it, which checks the match).

With `n = 1` (`dep = 1`), `asIdealEqP p ω a = ω () · a(x)` (`asIdealEqP_eq`), so `submoduleDep … ω c` is
"every monomial has `ω`-weighted degree `≤ c`", and `grpOver` sends `X ()` to `x` (`grpOver_X`).
-/

noncomputable section
namespace AbsoluteShtuka.BadPrimeCriterion

open MvPolynomial
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

local notation "K" => ResidueGeometry.PrimeFieldClosure 11

abbrev dep : Unit → ℕ := fun _ => 1

def v0 : elimInr dep := ⟨((), 0), Nat.one_pos⟩

theorem eq_v0 (v : elimInr dep) : v = v0 :=
  Subtype.ext (Prod.ext rfl (by have := v.2; simp only [dep] at this; simp [v0]; omega))

instance : Unique (elimInr dep) := ⟨⟨v0⟩, eq_v0⟩

abbrev x : idealMvPowerSeries K dep := X v0

theorem asIdealEqP_eq (ω : Unit → ℝ) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP 11 ω a = ω () * (a v0 : ℝ) := by
  unfold asIdealEqP
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by intros; simp), Fintype.sum_unique]
  change (a v0 : ℕ) • (ω () * natDegreeBound 11 v0) = _
  have : natDegreeBound 11 v0 = 1 := by
    simp [natDegreeBound, v0]
  rw [this, nsmul_eq_mul]
  ring

theorem mem_submoduleDep (ω : Unit → ℝ) (c : ℝ) (P : idealMvPowerSeries K dep) (hω : 0 ≤ ω ())
    (h : ω () * (P.totalDegree : ℝ) ≤ c) : P ∈ submoduleDep 11 dep K ω c := by
  rw [submoduleDep, mem_restrictSupport_iff]
  intro a ha
  have h1 := le_totalDegree (Finset.mem_coe.1 ha)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_unique] at h1
  show asIdealEqP 11 ω a ≤ c
  rw [asIdealEqP_eq]
  refine le_trans ?_ h
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hω


/-- Verbatim copy of `AbsoluteShtuka.Criterion.GoodAt`: the per-prime clause of
`Arithmetic.IntegerPrimeVanishingCriterion`. -/
def GoodAt (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (z : ι → ℤ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (M : ℤ) (p : ℕ) [Fact p.Prime] : Prop :=
  ¬ (p : ℤ) ∣ M ∧ k < p ∧
    ∀ F ∈ Arithmetic.null p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) n k
        (fun i => MvPolynomial.aeval
          (ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.aevalIdentity p (fun _ : ι => n)
            (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) (ρ i)) τ γ
        (fun j f => ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.grpOver p _ _
          (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
      ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev
        (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n)
        (ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.wittVector_2 p
          (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) z) F = 0

def u1 : MvPolynomial Unit ℤ := X () ^ 3 - X () ^ 2 - X () - 1
def u2 : MvPolynomial Unit ℤ := X () ^ 2 + X () - 1
def uData : ℕ → Fin 2 → MvPolynomial Unit ℤ := fun _ => ![u1, u2]
def zData : Unit → ℤ := fun _ => 10 ^ 6
def ρData : Empty → MvPolynomial Unit ℤ := fun i => i.elim
def gData : ℕ → Fin 2 → ℕ := fun _ _ => 2
def τData : Unit → ℝ := fun _ => 1 / 12
def γData : ℕ → ℝ := fun _ => 2 / 3

theorem grpOver_X : grpOver 11 dep K (X ()) = x := by
  simp [grpOver, aevalIdentity, x, v0]

theorem U_zero : grpOver 11 dep K (MvPolynomial.map (Int.castRingHom K) u1) = x ^ 3 - x ^ 2 - x - 1 := by
  simp [u1, grpOver_X]

theorem U_one : grpOver 11 dep K (MvPolynomial.map (Int.castRingHom K) u2) = x ^ 2 + x - 1 := by
  simp [u2, grpOver_X]


/-- `u₁ ≡ (x - 7)(x² + 6x + 8)` mod 11. -/
def q1 : idealMvPowerSeries K dep := x ^ 2 + 6 * x + 8
/-- `u₂ ≡ (x - 7)(x + 8)` mod 11. -/
def q2 : idealMvPowerSeries K dep := x + 8

theorem eleven_eq_zero : (11 : idealMvPowerSeries K dep) = 0 := by
  exact_mod_cast CharP.cast_eq_zero (idealMvPowerSeries K dep) 11

theorem u1_factor : x ^ 3 - x ^ 2 - x - 1 = (x - 7) * q1 := by
  unfold q1; linear_combination (3 * x + 5) * eleven_eq_zero

theorem u2_factor : x ^ 2 + x - 1 = (x - 7) * q2 := by
  unfold q2; linear_combination 5 * eleven_eq_zero

/-- The witness `lcm(u₁², u₂²) mod 11 = u₁² u₂² / (x - 7)²`. -/
def W : idealMvPowerSeries K dep := (q1 * (x ^ 2 + x - 1)) ^ 2

theorem W_eq_U0 : W = (x ^ 3 - x ^ 2 - x - 1) ^ 2 * q2 ^ 2 := by
  rw [W, u1_factor, u2_factor]; ring

theorem W_eq_U1 : W = (x ^ 2 + x - 1) ^ 2 * q1 ^ 2 := by
  rw [W]; ring

theorem totalDegree_x : x.totalDegree = 1 := totalDegree_X _

theorem totalDegree_ofNat (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : idealMvPowerSeries K dep).totalDegree = 0 := by
  rw [← map_ofNat C n, totalDegree_C]

theorem totalDegree_one' : (1 : idealMvPowerSeries K dep).totalDegree = 0 := totalDegree_one

theorem totalDegree_q1 : q1.totalDegree ≤ 2 := by
  unfold q1
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_x])
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_x, totalDegree_ofNat]; omega)
  · rw [totalDegree_ofNat]; omega

theorem totalDegree_q2 : q2.totalDegree ≤ 1 := by
  unfold q2
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_x]
  · rw [totalDegree_ofNat]; omega

theorem totalDegree_u2 : (x ^ 2 + x - 1).totalDegree ≤ 2 := by
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_x])
  · rw [totalDegree_x]; omega
  · rw [totalDegree_one']; omega

theorem totalDegree_W : W.totalDegree ≤ 8 := by
  unfold W
  refine (totalDegree_pow _ _).trans ?_
  have := (totalDegree_mul q1 (x ^ 2 + x - 1)).trans (Nat.add_le_add totalDegree_q1 totalDegree_u2)
  omega


theorem mem_deg (P : idealMvPowerSeries K dep) (d : ℕ) (hP : P.totalDegree ≤ d) (hd : d ≤ 8) :
    P ∈ submoduleDep 11 dep K 1 8 :=
  mem_submoduleDep _ _ _ zero_le_one (by
    rw [Pi.one_apply, one_mul]; exact_mod_cast hP.trans hd)

theorem W_mem_null :
    W ∈ Arithmetic.null 11 K 1 8
        (fun i => MvPolynomial.aeval (aevalIdentity 11 (fun _ : Unit => 1) K) (ρData i)) τData γData
        (fun j f => grpOver 11 _ _ (MvPolynomial.map (Int.castRingHom _) (uData j f)) ^ gData j f) 1 := by
  rw [Arithmetic.null]
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩)
  · exact mem_deg W 8 totalDegree_W le_rfl
  · refine mem_submoduleDep _ _ _ (by norm_num [τData]) ?_
    have := totalDegree_W
    have h8 : (W.totalDegree : ℝ) ≤ 8 := by exact_mod_cast this
    simp only [τData, γData]
    linarith
  · refine Submodule.mem_iInf _ |>.2 fun f => ?_
    fin_cases f
    · have : W = grpOver 11 dep K (MvPolynomial.map (Int.castRingHom K) u1) ^ 2 * q2 ^ 2 := by
        rw [U_zero, W_eq_U0]
      simp only [uData, gData, Fin.zero_eta, Matrix.cons_val_zero]
      rw [this]
      refine Submodule.mul_mem_mul ?_ (mem_deg _ 2 ((totalDegree_pow _ _).trans ?_) (by norm_num))
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      · have := totalDegree_q2; omega
    · have : W = grpOver 11 dep K (MvPolynomial.map (Int.castRingHom K) u2) ^ 2 * q1 ^ 2 := by
        rw [U_one, W_eq_U1]
      simp only [uData, gData, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [this]
      refine Submodule.mul_mem_mul ?_ (mem_deg _ 4 ((totalDegree_pow _ _).trans ?_) (by norm_num))
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      · have := totalDegree_q1; omega


theorem ev_x : ev K dep (wittVector_2 11 K zData) x = ((10 ^ 6 : ℤ) : K) := by
  rw [ev, x, aeval_X]
  change WittVector.constantCoeff ((10 ^ 6 : ℤ) : WittVector 11 K) = _
  rw [map_intCast]

theorem ev_W_ne_zero :
    ev (ResidueGeometry.PrimeFieldClosure 11) (fun _ : Unit => 1)
      (wittVector_2 11 (ResidueGeometry.PrimeFieldClosure 11) zData) W ≠ 0 := by
  have h : ev K dep (wittVector_2 11 K zData) W =
      (((((10 ^ 6) ^ 2 + 6 * 10 ^ 6 + 8) * ((10 ^ 6) ^ 2 + 10 ^ 6 - 1)) ^ 2 : ℤ) : K) := by
    simp only [W, q1, map_pow, map_mul, map_add, map_sub, map_one, map_ofNat, ev_x]
    push_cast
    ring
  rw [h, Ne, CharP.intCast_eq_zero_iff K 11]
  norm_num

/-- **The prime `p = 11` is not good** for the data `ι = Unit`, `κ = Empty`, `φ = Fin 2`, `n = 1`, `s = 1`,
`k = 8`, `z = 10⁶`, no relations, `u₀ = (X³ - X² - X - 1, X² + X - 1)`, `g = 2`, `τ = 1/12`, `γ₀ = 2/3`,
`M = 1`. -/
theorem not_goodAt_eleven :
    ¬ GoodAt Unit Empty (Fin 2) 1 1 8 zData ρData uData gData τData γData 1 11 := by
  rintro ⟨-, -, h⟩
  exact ev_W_ne_zero (h W W_mem_null)


/-! ## Admissibility of the data -/

/-- `J = 72 log 10`. -/
def JData : ℝ := 72 * Real.log 10

theorem log10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)

theorem two_le_log10 : 2 ≤ Real.log 10 := by
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h := Real.log_two_gt_d9
  have h810 : Real.log 8 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
  linarith

theorem height_bounds (c : ℤ) (a b : ℕ) (ha : (10 : ℤ) ^ a ≤ c) (hb : c ≤ 10 ^ b) :
    a * Real.log 10 ≤ Arithmetic.intLogHeight c ∧ Arithmetic.intLogHeight c ≤ b * Real.log 10 := by
  have ha' : (10 : ℝ) ^ a ≤ c := by exact_mod_cast ha
  have hb' : (c : ℝ) ≤ 10 ^ b := by exact_mod_cast hb
  have h1 : (1 : ℝ) ≤ c := le_trans (one_le_pow₀ (by norm_num)) ha'
  have hc : max 1 |(c : ℝ)| = c := by
    rw [abs_of_nonneg (by linarith), max_eq_right h1]
  unfold Arithmetic.intLogHeight
  rw [hc]
  constructor
  · rw [← Real.log_pow]; exact Real.log_le_log (by positivity) ha'
  · rw [← Real.log_pow]; exact Real.log_le_log (by linarith) hb'

theorem height_eq_zero (c : ℤ) (h : |c| ≤ 1) : Arithmetic.intLogHeight c = 0 := by
  have h' : |(c : ℝ)| ≤ 1 := by exact_mod_cast h
  unfold Arithmetic.intLogHeight
  rw [max_eq_left h', Real.log_one]

theorem eval_u1 : eval zData u1 = 999998999998999999 := by
  simp [u1, zData]

theorem eval_u2 : eval zData u2 = 1000000999999 := by
  simp [u2, zData]

theorem height_u1 : 17 * Real.log 10 ≤ Arithmetic.intLogHeight (eval zData u1) ∧
    Arithmetic.intLogHeight (eval zData u1) ≤ 18 * Real.log 10 := by
  rw [eval_u1]; exact_mod_cast height_bounds _ 17 18 (by norm_num) (by norm_num)

theorem height_u2 : 12 * Real.log 10 ≤ Arithmetic.intLogHeight (eval zData u2) ∧
    Arithmetic.intLogHeight (eval zData u2) ≤ 13 * Real.log 10 := by
  rw [eval_u2]; exact_mod_cast height_bounds _ 12 13 (by norm_num) (by norm_num)

theorem height_z : Arithmetic.intLogHeight (zData ()) = 6 * Real.log 10 := by
  unfold Arithmetic.intLogHeight zData
  push_cast
  rw [abs_of_nonneg (by norm_num), max_eq_right (by norm_num), show (1000000 : ℝ) = 10 ^ 6 by norm_num,
    Real.log_pow]
  norm_num

theorem totalDegree_u1Z : u1.totalDegree ≤ 8 := by
  unfold u1
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le
    ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)) ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X]; omega)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X]; omega)
  · rw [totalDegree_X]; omega
  · rw [totalDegree_one]; omega

theorem totalDegree_u2Z : u2.totalDegree ≤ 8 := by
  unfold u2
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X]; omega)
  · rw [totalDegree_X]; omega
  · rw [totalDegree_one]; omega

theorem zero_eq_single (n : ℕ) : (0 : Unit →₀ ℕ) = Finsupp.single () n ↔ n = 0 := by
  rw [eq_comm, Finsupp.single_eq_zero]

theorem coeff_u1 (a : Unit →₀ ℕ) : |u1.coeff a| ≤ 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, Finsupp.single () n = a := ⟨a (), by ext; simp⟩
  simp only [u1, coeff_sub, coeff_X_pow, coeff_X, coeff_one, Finsupp.single_eq_single_iff, zero_eq_single,
    true_and]
  rw [abs_le]
  constructor <;> split_ifs <;> (try simp only [false_and, or_false] at *) <;> omega

theorem coeff_u2 (a : Unit →₀ ℕ) : |u2.coeff a| ≤ 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, Finsupp.single () n = a := ⟨a (), by ext; simp⟩
  simp only [u2, coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_X_pow, coeff_X,
    coeff_one, Finsupp.single_eq_single_iff, zero_eq_single, true_and]
  rw [abs_le]
  constructor <;> split_ifs <;> (try simp only [false_and, or_false] at *) <;> omega


theorem charZero_u1 (Q : ℕ) : Arithmetic.CharZeroCondition 8 Q JData u1 :=
  ⟨totalDegree_u1Z, fun a => by
    rw [height_eq_zero _ (coeff_u1 a), mul_zero]; unfold JData; nlinarith [log10_pos]⟩

theorem charZero_u2 (Q : ℕ) : Arithmetic.CharZeroCondition 8 Q JData u2 :=
  ⟨totalDegree_u2Z, fun a => by
    rw [height_eq_zero _ (coeff_u2 a), mul_zero]; unfold JData; nlinarith [log10_pos]⟩

/-- The data satisfy every hypothesis of `Arithmetic.IntegerPrimeVanishingCriterion Unit Empty (Fin 2) 1 1 8 J₀ Q`
(for any `Q` and any `J₀ ≤ 144`), with `J = 72 log 10` and `M = 1`. The conjuncts are copied, in order, from
the criterion's definition with `k = 8`, `s = 1`. -/
theorem admissible (J₀ Q : ℕ) (hJ₀ : J₀ ≤ 144) :
    (J₀ : ℝ) ≤ JData ∧
    (∀ l, Arithmetic.intLogHeight (zData l) ≤ τData l * JData ∧ τData l ≤ 1 / 4) ∧
    (∀ i, Arithmetic.CharZeroCondition 8 Q JData (ρData i) ∧ eval zData (ρData i) = 0) ∧
    (∀ j < 1, (∀ f, Arithmetic.CharZeroCondition 8 Q JData (uData j f) ∧ gData j f ≤ 8 ∧
        0 < eval zData (uData j f) ∧ Arithmetic.intLogHeight (eval zData (uData j f)) ≤ JData / 4) ∧
      Pairwise (fun f f' => IsCoprime (eval zData (uData j f)) (eval zData (uData j f'))) ∧
      0 ≤ γData j ∧ γData j + 1 / (8 : ℕ) ≤ ∑ f, gData j f * (Arithmetic.intLogHeight (eval zData (uData j f)) / JData)) ∧
    (1 : ℤ) ≠ 0 ∧ Arithmetic.intLogHeight 1 ≤ (8 : ℕ) * JData := by
  have hL := log10_pos
  have hL2 := two_le_log10
  have hJpos : 0 < JData := by unfold JData; positivity
  have h1 := height_u1
  have h2 := height_u2
  refine ⟨?_, fun l => ?_, fun i => i.elim, fun j hj => ?_, one_ne_zero, ?_⟩
  · have : (J₀ : ℝ) ≤ 144 := by exact_mod_cast hJ₀
    unfold JData; linarith
  · rcases l with ⟨⟩
    rw [height_z]; unfold τData JData; constructor <;> norm_num; linarith
  · obtain rfl : j = 0 := by omega
    refine ⟨fun f => ?_, ?_, by norm_num [γData], ?_⟩
    · fin_cases f
      · simp only [uData, gData, Fin.zero_eta, Matrix.cons_val_zero]
        refine ⟨charZero_u1 Q, by norm_num, by rw [eval_u1]; norm_num, ?_⟩
        unfold JData; linarith [h1.2]
      · simp only [uData, gData, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        refine ⟨charZero_u2 Q, by norm_num, by rw [eval_u2]; norm_num, ?_⟩
        unfold JData; linarith [h2.2]
    · intro f f' hff
      have hc : IsCoprime (eval zData u1) (eval zData u2) := by
        rw [Int.isCoprime_iff_gcd_eq_one, eval_u1, eval_u2]; norm_num
      fin_cases f <;> fin_cases f'
      · exact absurd rfl hff
      · exact hc
      · exact hc.symm
      · exact absurd rfl hff
    · simp only [Fin.sum_univ_two, uData, gData, γData, Matrix.cons_val_zero, Matrix.cons_val_one]
      have e1 : 17 / 72 ≤ Arithmetic.intLogHeight (eval zData u1) / JData := by
        rw [le_div_iff₀ hJpos]; unfold JData; linarith [h1.1]
      have e2 : 12 / 72 ≤ Arithmetic.intLogHeight (eval zData u2) / JData := by
        rw [le_div_iff₀ hJpos]; unfold JData; linarith [h2.1]
      push_cast
      linarith
  · unfold Arithmetic.intLogHeight
    simp only [Int.cast_one, abs_one, max_self, Real.log_one]
    positivity

/-- `not_goodAt_eleven` for any proof of primality of `p = 11`. -/
theorem not_goodAt_of_eq_eleven (p : ℕ) [Fact p.Prime] (h : p = 11) :
    ¬ GoodAt Unit Empty (Fin 2) 1 1 8 zData ρData uData gData τData γData 1 p := by
  subst h
  exact not_goodAt_eleven

/-- Whatever prime the criterion produces for these admissible data, it is not `11`. -/
theorem criterion_prime_ne_eleven (J₀ Q : ℕ) (hJ₀ : J₀ ≤ 144)
    (h : Arithmetic.IntegerPrimeVanishingCriterion Unit Empty (Fin 2) 1 1 8 J₀ Q) :
    ∃ (p : ℕ) (_ : Fact p.Prime), p ≠ 11 ∧ GoodAt Unit Empty (Fin 2) 1 1 8 zData ρData uData gData τData γData 1 p := by
  obtain ⟨hJ, hz, hρ, hu, hM, hM'⟩ := admissible J₀ Q hJ₀
  obtain ⟨p, hp, hgood⟩ := h JData zData ρData uData gData τData γData 1 hJ hz hρ hu hM hM'
  exact ⟨p, hp, fun h11 => not_goodAt_of_eq_eleven p h11 hgood, hgood⟩

end AbsoluteShtuka.BadPrimeCriterion
