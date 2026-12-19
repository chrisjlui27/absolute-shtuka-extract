import Mathlib
import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep

/-!
# Basic facts about the prime-vanishing criterion

`Arithmetic.IntegerPrimeVanishingCriterion ι κ φ n s k J₀ Q`
(`P/AbcPolynomialMethod/SubspaceAuxiliaryPolynomial/RulesDep.lean`) is the elementary statement that the
geometry is used to prove: for admissible data there is a prime `p > k`, `p ∤ M`, such that every element of the
`s`-stage submodule `null … s` vanishes at the Witt lift of `z`.

* `criterion_zero_stages`: with `s = 0` the criterion holds for free. `null … 0 = ⊥` (first equation of `null`),
  so the only polynomial to check is `0`, and a prime `p > k + |M|` exists (`Nat.exists_infinite_primes`).
  All the content of the criterion is in the stages `s ≥ 1`.
* `GoodAt`: the per-prime clause of the criterion. `criterion_iff_forall_exists_goodAt` restates the
  criterion as "for all admissible data, some prime is good"; it holds by `Iff.rfl`.
-/

noncomputable section
namespace AbsoluteShtuka.Criterion

/-- With zero stages (`s = 0`) the criterion is trivially true: `null … 0 = ⊥`, and any prime
`p > k + |M|` satisfies `p ∤ M` and `k < p`. -/
theorem criterion_zero_stages (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n k J₀ Q : ℕ) :
    Arithmetic.IntegerPrimeVanishingCriterion ι κ φ n 0 k J₀ Q := by
  intro J z ρ u g τ γ M _ _ _ _ hM _
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (k + M.natAbs + 1)
  have hMpos : 0 < M.natAbs := Int.natAbs_pos.mpr hM
  have hndvd : ¬ (p : ℤ) ∣ M := by
    intro hdvd
    have h1 : p ∣ M.natAbs := Int.natCast_dvd.mp hdvd
    have h2 : p ≤ M.natAbs := Nat.le_of_dvd hMpos h1
    omega
  have hkp : k < p := by omega
  refine ⟨p, ⟨hp⟩, hndvd, hkp, ?_⟩
  intro F hF
  have hF0 : F = 0 := by
    exact (Submodule.mem_bot _).mp hF
  rw [hF0, _root_.map_zero]

/-- The per-prime clause of `IntegerPrimeVanishingCriterion`: `p ∤ M`, `k < p`, and every element of the
`s`-stage submodule `null … s` at `p` vanishes at the Witt lift of `z`. (Copied from the criterion's
definition with names qualified.) -/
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

/-- The criterion is "for all admissible data there is a good prime". Definitional. -/
theorem criterion_iff_forall_exists_goodAt (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ]
    (n s k J₀ Q : ℕ) :
    Arithmetic.IntegerPrimeVanishingCriterion ι κ φ n s k J₀ Q ↔
      ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
        (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), (J₀ : ℝ) ≤ J →
        (∀ l, Arithmetic.intLogHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
        (∀ i, Arithmetic.CharZeroCondition k Q J (ρ i) ∧ MvPolynomial.eval z (ρ i) = 0) →
        (∀ j < s, (∀ f, Arithmetic.CharZeroCondition k Q J (u j f) ∧ g j f ≤ k ∧
            0 < MvPolynomial.eval z (u j f) ∧ Arithmetic.intLogHeight (MvPolynomial.eval z (u j f)) ≤ J / 4) ∧
          Pairwise (fun f f' => IsCoprime (MvPolynomial.eval z (u j f)) (MvPolynomial.eval z (u j f'))) ∧
          0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (Arithmetic.intLogHeight (MvPolynomial.eval z (u j f)) / J)) →
        M ≠ 0 → Arithmetic.intLogHeight M ≤ k * J →
        ∃ (p : ℕ) (_ : Fact p.Prime), GoodAt ι κ φ n s k z ρ u g τ γ M p := by
  exact Iff.rfl

/-- At zero stages the vanishing clause is empty (`null … 0 = ⊥`): a prime is good as soon as `p ∤ M` and
`k < p`. -/
theorem goodAt_zero_stages {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] (n k : ℕ) (z : ι → ℤ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (M : ℤ) (p : ℕ) [Fact p.Prime] (hM : ¬ (p : ℤ) ∣ M) (hk : k < p) :
    GoodAt ι κ φ n 0 k z ρ u g τ γ M p := by
  refine ⟨hM, hk, ?_⟩
  intro F hF
  have hF0 : F = 0 := by
    exact (Submodule.mem_bot _).mp hF
  rw [hF0, _root_.map_zero]

end AbsoluteShtuka.Criterion
