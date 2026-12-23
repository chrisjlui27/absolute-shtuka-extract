import Mathlib
import P.LocalDegreesAtPrimes.LipschitzStepBounds.RelGrpOver
import AbsoluteShtuka.PrimeSelectionCounting
import AbsoluteShtuka.BadPrimeCriterion
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound

/-!
# The global prime-ranking object (candidate definition, Dec 19 2026)

The Witt translation derivative (`WittDerivative.lean`) handles elimination but cannot choose the prime
(`shift_does_not_choose_prime`). This file isolates the object that does choose it in the release.

**Candidate definition.** A *prime-ranking degree* on a lattice `L` of subspaces is
* a degree `deg : L → ℝ`, nonpositive on admissible elements, and
* for every prime `ℓ` a join defect `jd ℓ a b ≥ 0`, log-summable over `ℓ`,
* tied together by *saturated supermodularity*
  `deg a + deg b + ∑' ℓ, log ℓ · jd ℓ a b - C ≤ deg (a ⊔ b) + deg (a ⊓ b)`.

Classical model (Schmidt 1967, Struppeck–Vaaler 1990): `L` = rational subspaces of `ℚⁿ`,
`deg U = -log covol (U ∩ ℤⁿ)`, `jd ℓ U U'` = `ℓ`-adic length of `((U+U') ∩ ℤⁿ) / (U ∩ ℤⁿ + U' ∩ ℤⁿ)`; there
the inequality holds with `C = 0` and the slack is the archimedean angle term. The *ranking* of a prime `ℓ` is
its weight in the torsion divisor `∑_ℓ jd ℓ a b · [ℓ]` of the finitely many pairs a proof uses.

What is proved here (no `sorry`):
* `PrimeRankingDegree.budget`: `∑' ℓ, log ℓ · jd ℓ a b ≤ C - deg a - deg b`.
* `PrimeRankingDegree.card_bad_mul_le`: Markov in a set of primes `≥ m`.
* `PrimeRankingDegree.exists_good_prime`: selection. If the total budget over `η log m`, plus
  `log |M| / log m`, is below `#s`, some `ℓ ∈ s` has `ℓ ∤ M` and every defect `≤ η`.
* `ofArakelovDegree`: **every release `ArakelovDegree` of every geometry is a prime-ranking degree** on the
  step-generated subspaces, with `jd = localJoinDefect` and `C = 4 · #ι` (from `degBoundInProof`,
  `summableGtLog_3`, `nonpos`).
* `syl_det`, `classicalDefect_ne_zero_iff`, `bad_prime_is_ranked`: in the bad-prime example
  (`u₁ = X³ - X² - X - 1`, `u₂ = X² + X - 1`) the Sylvester determinant is `11`, so the classical torsion divisor
  of the Sylvester pair is exactly `[11]`, and `11` is the prime where the criterion fails (`not_goodAt_eleven`).

Not proved: that the release's selection uses the Sylvester pair as one of its formulas, or that every prime
outside the support is good for the criterion (numerics: research/prime-ranking-object/).
-/

noncomputable section
namespace AbsoluteShtuka.PrimeRanking

open scoped BigOperators

/-- Candidate definition of the global prime-ranking object. -/
structure PrimeRankingDegree (L : Type*) [Lattice L] where
  adm : L → Prop
  adm_sup : ∀ {a b : L}, adm a → adm b → adm (a ⊔ b)
  adm_inf : ∀ {a b : L}, adm a → adm b → adm (a ⊓ b)
  deg : L → ℝ
  jd : Nat.Primes → L → L → ℝ
  C : ℝ
  jd_nonneg : ∀ ℓ a b, 0 ≤ jd ℓ a b
  summable : ∀ {a b : L}, adm a → adm b → Summable (fun ℓ : Nat.Primes => Real.log ℓ * jd ℓ a b)
  nonpos : ∀ {a : L}, adm a → deg a ≤ 0
  supermod : ∀ {a b : L}, adm a → adm b →
    deg a + deg b + (∑' ℓ : Nat.Primes, Real.log ℓ * jd ℓ a b) - C ≤ deg (a ⊔ b) + deg (a ⊓ b)

namespace PrimeRankingDegree

variable {L : Type*} [Lattice L] (R : PrimeRankingDegree L)

theorem logw_nonneg (ℓ : Nat.Primes) (a b : L) : 0 ≤ Real.log ℓ * R.jd ℓ a b :=
  mul_nonneg (Real.log_natCast_nonneg _) (R.jd_nonneg ℓ a b)

/-- The product-formula budget: the log-weighted torsion divisor of a pair is paid by the degrees. -/
theorem budget {a b : L} (ha : R.adm a) (hb : R.adm b) :
    (∑' ℓ : Nat.Primes, Real.log ℓ * R.jd ℓ a b) ≤ R.C - R.deg a - R.deg b := by
  have h := R.supermod ha hb
  have h1 := R.nonpos (R.adm_sup ha hb)
  have h2 := R.nonpos (R.adm_inf ha hb)
  linarith

/-- The budget on any finite set of primes. -/
theorem finset_budget {a b : L} (ha : R.adm a) (hb : R.adm b) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * R.jd ℓ a b ≤ R.C - R.deg a - R.deg b :=
  (R.summable ha hb).sum_le_tsum s (fun ℓ _ => R.logw_nonneg ℓ a b) |>.trans (R.budget ha hb)

/-- Markov: in a set of primes all `≥ m`, the primes with defect `> η` number at most
`(C - deg a - deg b) / (η log m)`. -/
theorem card_bad_mul_le {a b : L} (ha : R.adm a) (hb : R.adm b) (s : Finset Nat.Primes) (m : ℕ)
    (hm1 : 1 < m) (hm : ∀ ℓ ∈ s, m ≤ (ℓ : ℕ)) {η : ℝ} :
    ((s.filter fun ℓ => η < R.jd ℓ a b).card : ℝ) * (η * Real.log m) ≤ R.C - R.deg a - R.deg b := by
  have hlogm : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm1)
  have key : ∀ ℓ ∈ s.filter (fun ℓ => η < R.jd ℓ a b), η * Real.log m ≤ Real.log ℓ * R.jd ℓ a b := by
    intro ℓ hℓ
    obtain ⟨hs, hlt⟩ := Finset.mem_filter.1 hℓ
    have hlog : Real.log m ≤ Real.log ℓ :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hm ℓ hs)
    calc η * Real.log m ≤ R.jd ℓ a b * Real.log ℓ :=
          mul_le_mul hlt.le hlog hlogm.le (R.jd_nonneg ℓ a b)
      _ = Real.log ℓ * R.jd ℓ a b := mul_comm _ _
  have h1 : ((s.filter fun ℓ => η < R.jd ℓ a b).card : ℝ) * (η * Real.log m) ≤
      ∑ ℓ ∈ s.filter (fun ℓ => η < R.jd ℓ a b), Real.log ℓ * R.jd ℓ a b := by
    have := Finset.card_nsmul_le_sum _ _ _ key
    rwa [nsmul_eq_mul] at this
  have h2 : ∑ ℓ ∈ s.filter (fun ℓ => η < R.jd ℓ a b), Real.log ℓ * R.jd ℓ a b ≤
      ∑ ℓ ∈ s, Real.log ℓ * R.jd ℓ a b :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun ℓ _ _ => R.logw_nonneg ℓ a b)
  exact h1.trans (h2.trans (R.finset_budget ha hb s))

/-- Selection: finitely many admissible pairs `(a i, b i)`, an integer `M ≠ 0`, and a set `s` of primes all
`≥ m > 1`. If `∑ (C - deg a i - deg b i) / (η log m) + log |M| / log m < #s`, some prime of `s` divides
no `M` and has every defect `≤ η`. -/
theorem exists_good_prime {ι : Type*} (I : Finset ι) (a b : ι → L) (hab : ∀ i ∈ I, R.adm (a i) ∧ R.adm (b i))
    (s : Finset Nat.Primes) (m : ℕ) (hm1 : 1 < m) (hm : ∀ ℓ ∈ s, m ≤ (ℓ : ℕ)) (M : ℤ) (hM : M ≠ 0)
    {η : ℝ} (hη : 0 < η)
    (hcount : (∑ i ∈ I, (R.C - R.deg (a i) - R.deg (b i))) / (η * Real.log m) +
      Real.log (M.natAbs : ℝ) / Real.log m < (s.card : ℝ)) :
    ∃ ℓ ∈ s, ¬ ((ℓ : ℕ) : ℤ) ∣ M ∧ ∀ i ∈ I, R.jd ℓ (a i) (b i) ≤ η := by
  classical
  have hlogm : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm1)
  have hε : 0 < η * Real.log m := mul_pos hη hlogm
  -- transport to a finset of naturals
  let e : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let s' : Finset ℕ := s.map e
  let f : ι → ℕ → ℝ := fun i p =>
    if h : p.Prime then Real.log m * R.jd ⟨p, h⟩ (a i) (b i) else 0
  have hs' : ∀ p ∈ s', p.Prime := by
    intro p hp
    obtain ⟨ℓ, -, rfl⟩ := Finset.mem_map.1 hp
    exact ℓ.2
  have hm' : ∀ p ∈ s', m ≤ p := by
    intro p hp
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_map.1 hp
    exact hm ℓ hℓ
  have hf_eq : ∀ i (ℓ : Nat.Primes), f i ℓ = Real.log m * R.jd ℓ (a i) (b i) := by
    intro i ℓ
    simp only [f, ℓ.2, ↓reduceDIte]
    rfl
  have hf0 : ∀ i ∈ I, ∀ p ∈ s', 0 ≤ f i p := by
    intro i _ p hp
    obtain ⟨ℓ, -, rfl⟩ := Finset.mem_map.1 hp
    rw [show e ℓ = (ℓ : ℕ) from rfl, hf_eq]
    exact mul_nonneg hlogm.le (R.jd_nonneg _ _ _)
  have hT : ∀ i ∈ I, ∑ p ∈ s', f i p ≤ R.C - R.deg (a i) - R.deg (b i) := by
    intro i hi
    rw [Finset.sum_map]
    have hle : ∀ ℓ ∈ s, f i (e ℓ) ≤ Real.log ℓ * R.jd ℓ (a i) (b i) := by
      intro ℓ hℓ
      rw [show e ℓ = (ℓ : ℕ) from rfl, hf_eq]
      have hlog : Real.log m ≤ Real.log ℓ :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hm ℓ hℓ)
      exact mul_le_mul_of_nonneg_right hlog (R.jd_nonneg _ _ _)
    exact (Finset.sum_le_sum hle).trans (R.finset_budget (hab i hi).1 (hab i hi).2 s)
  have hcard : (s'.card : ℝ) = s.card := by simp [s']
  have hcount' : (∑ i ∈ I, (R.C - R.deg (a i) - R.deg (b i))) / (η * Real.log m) +
      Real.log (M.natAbs : ℝ) / Real.log (m : ℝ) < (s'.card : ℝ) := by
    rw [hcard]; exact hcount
  obtain ⟨p, hp, hpM, hpf⟩ := AbsoluteShtuka.PrimeSelection.exists_prime_good s' hs' m hm1 hm' M hM I f
    (fun i => R.C - R.deg (a i) - R.deg (b i)) hε hf0 hT hcount'
  obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_map.1 hp
  refine ⟨ℓ, hℓ, hpM, fun i hi => ?_⟩
  have h := hpf i hi
  rw [show e ℓ = (ℓ : ℕ) from rfl, hf_eq] at h
  have h' : R.jd ℓ (a i) (b i) * Real.log m ≤ η * Real.log m := by linarith [mul_comm (Real.log m) (R.jd ℓ (a i) (b i))]
  exact le_of_mul_le_mul_right h' hlogm

end PrimeRankingDegree

/-! ## The release's Arakelov degree is a prime-ranking degree -/

section Release
open ArithmeticProofFramework

/-- Every `ArakelovDegree` of every `ArithmeticGaussianGeometry` gives a prime-ranking degree on the
subspaces `A.M.Sub ι`, admissible = step-generated, `jd = localJoinDefect`, `C = 4 · #ι`. -/
def ofArakelovDegree (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (ι : Type) [Fintype ι] :
    PrimeRankingDegree (A.M.Sub ι) where
  adm := A.IsStepGenerated
  adm_sup := fun ha hb => ArithmeticGaussianGeometry.submoduleSystemSup ha hb
  adm_inf := fun ha hb => ArithmeticGaussianGeometry.submoduleSystemInf ha hb
  deg := d.deg
  jd := fun ℓ U U' => A.localJoinDefect ℓ U U'
  C := 4 * Fintype.card ι
  jd_nonneg := fun _ _ _ => ENNReal.toReal_nonneg
  summable := fun ha hb => AddNeTopToRealLeAddTheory.summableGtLog_3 d ha hb
  nonpos := fun ha => d.nonpos _ ha
  supermod := fun ha hb => d.degBoundInProof ha hb

/-- Hence the release's budget, restated through the candidate definition. -/
theorem release_budget (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) {ι : Type} [Fintype ι]
    {U U' : A.M.Sub ι} (hU : A.IsStepGenerated U) (hU' : A.IsStepGenerated U') :
    (∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ U U') ≤ 4 * Fintype.card ι - d.deg U - d.deg U' :=
  (ofArakelovDegree A d ι).budget hU hU'

end Release

/-! ## The classical model on the bad-prime example -/

/-- Sylvester matrix of `u₁ = X³ - X² - X - 1`, `u₂ = X² + X - 1`: rows `u₁, X u₁, u₂, X u₂, X² u₂`,
columns the coefficients of `1, X, …, X⁴`. Its rows span `u₁·ℤ[X]_{<2} + u₂·ℤ[X]_{<3}` inside `ℤ[X]_{<5}`. -/
def syl : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1, -1, -1, 1, 0;
     0, -1, -1, -1, 1;
     -1, 1, 1, 0, 0;
     0, -1, 1, 1, 0;
     0, 0, -1, 1, 1]

theorem syl_det : syl.det = 11 := by
  simp [syl, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  decide

/-- The classical join defect of the Sylvester pair at `ℓ`: the `ℓ`-adic length of `ℤ⁵ / (U + U')`,
i.e. `v_ℓ (det syl)` (both modules are saturated, being spanned by shifts of a polynomial with a unit
leading coefficient). -/
def classicalDefect (ℓ : Nat.Primes) : ℕ := padicValInt ℓ syl.det

theorem classicalDefect_ne_zero_iff (ℓ : Nat.Primes) : classicalDefect ℓ ≠ 0 ↔ (ℓ : ℕ) = 11 := by
  have h11 : Nat.Prime 11 := by norm_num
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [classicalDefect, syl_det]
  constructor
  · intro h
    have hdvd : (ℓ : ℕ) ∣ 11 := by
      have : ((ℓ : ℕ) : ℤ) ∣ (11 : ℤ) := by
        by_contra hnd
        exact h (padicValInt.eq_zero_of_not_dvd hnd)
      exact_mod_cast this
    exact (Nat.prime_dvd_prime_iff_eq ℓ.2 h11).1 hdvd
  · intro h
    have : padicValInt (ℓ : ℕ) (11 : ℤ) = 1 := by
      rw [h]
      have : Fact (Nat.Prime 11) := ⟨h11⟩
      exact padicValInt.self (by norm_num)
    rw [this]; exact one_ne_zero

/-- The prime where the vanishing criterion fails on the bad-prime data is the unique prime ranked bad
by the classical torsion divisor of the Sylvester pair. -/
theorem bad_prime_is_ranked :
    ¬ AbsoluteShtuka.BadPrimeCriterion.GoodAt Unit Empty (Fin 2) 1 1 8
        AbsoluteShtuka.BadPrimeCriterion.zData AbsoluteShtuka.BadPrimeCriterion.ρData
        AbsoluteShtuka.BadPrimeCriterion.uData AbsoluteShtuka.BadPrimeCriterion.gData
        AbsoluteShtuka.BadPrimeCriterion.τData AbsoluteShtuka.BadPrimeCriterion.γData 1 11 ∧
      ∀ ℓ : Nat.Primes, classicalDefect ℓ ≠ 0 ↔ (ℓ : ℕ) = 11 :=
  ⟨AbsoluteShtuka.BadPrimeCriterion.not_goodAt_eleven, classicalDefect_ne_zero_iff⟩

/-- Conversely, any prime the criterion supplies on these admissible data has classical rank `0`: it lies
outside the support of the Sylvester pair's torsion divisor. -/
theorem criterion_prime_unranked (J₀ Q : ℕ) (hJ₀ : J₀ ≤ 144)
    (h : Arithmetic.IntegerPrimeVanishingCriterion Unit Empty (Fin 2) 1 1 8 J₀ Q) :
    ∃ (ℓ : Nat.Primes), classicalDefect ℓ = 0 ∧
      @AbsoluteShtuka.BadPrimeCriterion.GoodAt Unit Empty (Fin 2) _ _ _ 1 1 8
        AbsoluteShtuka.BadPrimeCriterion.zData AbsoluteShtuka.BadPrimeCriterion.ρData
        AbsoluteShtuka.BadPrimeCriterion.uData AbsoluteShtuka.BadPrimeCriterion.gData
        AbsoluteShtuka.BadPrimeCriterion.τData AbsoluteShtuka.BadPrimeCriterion.γData 1 (ℓ : ℕ) ⟨ℓ.2⟩ := by
  obtain ⟨p, hp, hne, hgood⟩ := AbsoluteShtuka.BadPrimeCriterion.criterion_prime_ne_eleven J₀ Q hJ₀ h
  refine ⟨⟨p, hp.out⟩, ?_, ?_⟩
  · by_contra h0
    exact hne ((classicalDefect_ne_zero_iff ⟨p, hp.out⟩).1 h0)
  · convert hgood

end AbsoluteShtuka.PrimeRanking
