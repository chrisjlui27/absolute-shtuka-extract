import ExplicitCone.Imports
import Mathlib.Analysis.Real.Cardinality

/-!
# Rotations exclude atomic laws

In Sernau's `GaussianModel` (and in mirefek's extract of it) a profile `x` has a filtration `F(x)`
of a rank module `W`, and the rotations `x ↦ c₀ x ⊕ c₁ x` (`c₀, c₁ ≥ 0`, `c₀² + c₁² = 1`) act on
`W` by isometric embeddings. With additivity and homogeneity this gives

  `law F(x) = law (c₀ F(x₀) ∔ c₁ F(x₁))`,

where `x₀`, `x₁` are the two copies of `x`, each with the law of `F(x)`. Two filtrations of a
modular lattice generate a distributive sublattice (Birkhoff), so the law of a sum `y ∔ z` is the
law of `U + V` for a coupling `(U, V)` of the laws of `y` and `z`; for flags of a finite-dimensional
space this is the common adapted basis.

So the law `μ` of `F(x)` satisfies: for every rotation there is a coupling `π` of `μ` with itself
such that `c₀ U + c₁ V` has the law `μ` again. This file proves that no such `μ` is purely atomic
unless it is the point mass at `0`. The only input is that the rotated law charges no point outside
the atoms of `μ`.

* `atoms_eq_zero`: if the atoms `S` of `μ` form a countable set, and for uncountably many rotations
  every atom `a` has a partner atom `b` with `c₀ a + c₁ b` again an atom, then `S ⊆ {0}`.
* `atoms_eq_zero_of_finite`: the same with `S` finite and infinitely many rotations.
* `exists_partner_of_coupling`: a coupling of an atomic law with itself whose rotated law is
  carried by the same atoms gives the partners, in the measure-free form used here.

Consequence (in the memo, not formalized here): no Gaussian model lives on a finite-dimensional
space, nor on any rank module whose dimension function has countable range, since the law of
every filtration there is purely atomic; the normalisation `‖F(fair coin)‖² = log 2` then fails.
-/

open Polynomial

namespace ExplicitCone

/-- The rotation polynomial. If `c₀ a + t b = s` and `c₀² + t² = 1`, then `t` is a root of
`(a² + b²) X² - 2 s b X + (s² - a²)`. -/
noncomputable def rotPoly (a b s : ℝ) : ℝ[X] :=
  C (a ^ 2 + b ^ 2) * X ^ 2 - C (2 * s * b) * X + C (s ^ 2 - a ^ 2)

theorem rotPoly_coeff_two (a b s : ℝ) : (rotPoly a b s).coeff 2 = a ^ 2 + b ^ 2 := by
  simp only [rotPoly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

theorem rotPoly_ne_zero {a : ℝ} (ha : a ≠ 0) (b s : ℝ) : rotPoly a b s ≠ 0 := by
  intro h
  have h2 := rotPoly_coeff_two a b s
  rw [h, coeff_zero] at h2
  have : 0 < a ^ 2 + b ^ 2 := by positivity
  linarith

theorem rotPoly_eval {a b s c t : ℝ} (hc : c ^ 2 + t ^ 2 = 1) (h : c * a + t * b = s) :
    (rotPoly a b s).eval t = 0 := by
  have hca : c * a = s - t * b := by linarith
  have hsq : c ^ 2 * a ^ 2 = (s - t * b) ^ 2 := by rw [← hca]; ring
  have hc' : c ^ 2 = 1 - t ^ 2 := by linarith
  rw [hc'] at hsq
  simp only [rotPoly, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  nlinarith [hsq]

/-- For a fixed atom `a ≠ 0` and a fixed pair `(b, s)`, only finitely many rotations put
`c₀ a + t b` at `s`. -/
theorem finite_rotations {a : ℝ} (ha : a ≠ 0) (b s : ℝ) (c : ℝ → ℝ) (T : Set ℝ)
    (hc : ∀ t ∈ T, c t ^ 2 + t ^ 2 = 1) :
    {t ∈ T | c t * a + t * b = s}.Finite := by
  refine (Polynomial.finite_setOfPred_isRoot (rotPoly_ne_zero ha b s)).subset ?_
  intro t ⟨htT, hts⟩
  exact rotPoly_eval (hc t htT) hts

/-- **Rotations exclude countably many atoms.** Let `S` (the atoms of a law) be countable and `T`
(the sines `c₁ = t` of the rotations) uncountable, with cosines `c t`, `c t ^ 2 + t ^ 2 = 1`. If for
every rotation every atom `a` has a partner atom `b` such that `c t * a + t * b` is an atom, then
every atom is `0`. -/
theorem atoms_eq_zero {S T : Set ℝ} (hS : S.Countable) (hT : ¬ T.Countable) (c : ℝ → ℝ)
    (hc : ∀ t ∈ T, c t ^ 2 + t ^ 2 = 1)
    (partner : ∀ t ∈ T, ∀ a ∈ S, ∃ b ∈ S, c t * a + t * b ∈ S) : S ⊆ {0} := by
  intro a ha
  by_contra hne
  have ha0 : a ≠ 0 := hne
  apply hT
  have cover : T ⊆ ⋃ p ∈ S ×ˢ S, {t ∈ T | c t * a + t * p.1 = p.2} := by
    intro t ht
    obtain ⟨b, hb, hs⟩ := partner t ht a ha
    exact Set.mem_biUnion (x := (b, c t * a + t * b)) ⟨hb, hs⟩ ⟨ht, rfl⟩
  refine Set.Countable.mono cover ?_
  exact (hS.prod hS).biUnion fun p _ => (finite_rotations ha0 p.1 p.2 c T hc).countable

/-- **Finitely many atoms need only infinitely many rotations.** -/
theorem atoms_eq_zero_of_finite {S T : Set ℝ} (hS : S.Finite) (hT : T.Infinite) (c : ℝ → ℝ)
    (hc : ∀ t ∈ T, c t ^ 2 + t ^ 2 = 1)
    (partner : ∀ t ∈ T, ∀ a ∈ S, ∃ b ∈ S, c t * a + t * b ∈ S) : S ⊆ {0} := by
  intro a ha
  by_contra hne
  have ha0 : a ≠ 0 := hne
  apply hT
  have cover : T ⊆ ⋃ p ∈ S ×ˢ S, {t ∈ T | c t * a + t * p.1 = p.2} := by
    intro t ht
    obtain ⟨b, hb, hs⟩ := partner t ht a ha
    exact Set.mem_biUnion (x := (b, c t * a + t * b)) ⟨hb, hs⟩ ⟨ht, rfl⟩
  refine Set.Finite.subset ?_ cover
  exact (hS.prod hS).biUnion fun p _ => finite_rotations ha0 p.1 p.2 c T hc

/-! ### From couplings to partners

A purely atomic law is a weight function `μ` on `ℝ`, positive exactly on its atoms `S`. A coupling
of `μ` with itself is a weight function `π` on `ℝ × ℝ`, nonnegative, whose rows have the masses of
`μ` and which charges only pairs of atoms (its second marginal is `μ`). Its rotated law is carried
by `S` if `π (a, b) > 0` forces `c₀ a + c₁ b ∈ S`. We use exactly these consequences of
`map fst π = μ`, `map snd π = μ` and `map (rot) π = μ`, so that the statement is measure-free. -/

/-- The part of a coupling that the argument uses. -/
structure AtomicCoupling (S : Set ℝ) (c₀ c₁ : ℝ) where
  /-- The weights of the coupling. -/
  π : ℝ → ℝ → ℝ
  /-- Weights are nonnegative. -/
  nonneg : ∀ a b, 0 ≤ π a b
  /-- Each atom carries mass in its row (first marginal = `μ`, which is positive on `S`). -/
  row_pos : ∀ a ∈ S, ∃ b, 0 < π a b
  /-- Only pairs of atoms are charged (second marginal = `μ`, which vanishes off `S`). -/
  snd_mem : ∀ a b, 0 < π a b → b ∈ S
  /-- The rotated law charges only atoms (it equals `μ`). -/
  rot_mem : ∀ a b, 0 < π a b → c₀ * a + c₁ * b ∈ S

theorem exists_partner_of_coupling {S : Set ℝ} {c₀ c₁ : ℝ} (π : AtomicCoupling S c₀ c₁) :
    ∀ a ∈ S, ∃ b ∈ S, c₀ * a + c₁ * b ∈ S := by
  intro a ha
  obtain ⟨b, hb⟩ := π.row_pos a ha
  exact ⟨b, π.snd_mem a b hb, π.rot_mem a b hb⟩

/-- **No rotation-stable atomic law but the point mass at `0`.** A purely atomic law with countably
many atoms that, for uncountably many rotations, is the law of `c₀ U + c₁ V` for a coupling of
itself with itself, has all its atoms at `0`. -/
theorem atomic_rotation_stable_law_eq_dirac_zero {S T : Set ℝ} (hS : S.Countable)
    (hT : ¬ T.Countable) (c : ℝ → ℝ) (hc : ∀ t ∈ T, c t ^ 2 + t ^ 2 = 1)
    (coupling : ∀ t ∈ T, AtomicCoupling S (c t) t) : S ⊆ {0} :=
  atoms_eq_zero hS hT c hc fun t ht => exists_partner_of_coupling (coupling t ht)

/-- The quarter circle has uncountably many rotations: the sines `t ∈ (0, 1)`. -/
theorem not_countable_Ioo : ¬ (Set.Ioo (0 : ℝ) 1).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1)]
  exact Cardinal.aleph0_lt_continuum.not_ge

/-- The form used by a Gaussian model: all rotations `(√(1 - t²), t)`, `0 < t < 1`. -/
theorem atomic_law_of_all_rotations {S : Set ℝ} (hS : S.Countable)
    (coupling : ∀ t ∈ Set.Ioo (0 : ℝ) 1, AtomicCoupling S (Real.sqrt (1 - t ^ 2)) t) :
    S ⊆ {0} :=
  atomic_rotation_stable_law_eq_dirac_zero hS not_countable_Ioo (fun t => Real.sqrt (1 - t ^ 2))
    (fun t ht => by
      have : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      rw [Real.sq_sqrt this]; ring) coupling

/-- A nonzero second moment is impossible for a law with all atoms at `0`: if the atoms are in
`{0}`, the second moment `∑ μ a a²` over any finite set of atoms vanishes. This is the last line of
the argument against `norm_sq_eq` (`‖F(fair coin)‖² = log 2 > 0`). -/
theorem second_moment_eq_zero {S : Finset ℝ} (hS : (S : Set ℝ) ⊆ {0}) (μ : ℝ → ℝ) :
    ∑ a ∈ S, μ a * a ^ 2 = 0 := by
  refine Finset.sum_eq_zero fun a ha => ?_
  have : a = 0 := hS ha
  simp [this]

/-- Sanity check that the hypotheses are not vacuous for the point mass at `0`: with `S = {0}` and
the coupling `π (0, 0) = 1`, every rotation keeps the law. -/
noncomputable def diracCoupling (c₀ c₁ : ℝ) : AtomicCoupling {0} c₀ c₁ where
  π a b := if a = 0 ∧ b = 0 then 1 else 0
  nonneg a b := by split_ifs <;> norm_num
  row_pos a ha := ⟨0, by simp [Set.mem_singleton_iff.1 ha]⟩
  snd_mem a b h := by
    split_ifs at h with hab
    · exact Set.mem_singleton_iff.2 hab.2
    · exact absurd h (lt_irrefl 0)
  rot_mem a b h := by
    split_ifs at h with hab
    · simp [hab.1, hab.2]
    · exact absurd h (lt_irrefl 0)

/-- And the hypotheses fail for a fair coin `±1`: the rotation `(√(1/2), √(1/2))` sends the pair
`(1, 1)` to `√2`, so no coupling of the coin with itself can keep the rotated law on `{-1, 1}`
once it charges `(1, 1)`; `atoms_eq_zero` says that every coupling fails for some rotation. -/
theorem coin_not_rotation_stable :
    ¬ ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a ∈ ({-1, 1} : Set ℝ), ∃ b ∈ ({-1, 1} : Set ℝ),
      Real.sqrt (1 - t ^ 2) * a + t * b ∈ ({-1, 1} : Set ℝ) := by
  intro h
  have := atoms_eq_zero (S := {-1, 1}) (T := Set.Ioo 0 1) (Set.toFinite _).countable
    not_countable_Ioo (fun t => Real.sqrt (1 - t ^ 2))
    (fun t ht => by
      have : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      rw [Real.sq_sqrt this]; ring) h
  have h1 : (1 : ℝ) ∈ ({-1, 1} : Set ℝ) := by simp
  have := this h1
  norm_num at this

end ExplicitCone
