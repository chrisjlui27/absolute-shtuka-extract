/-
Lead 4 (Dec 26): the mod 2^b step of the seed (Sernau `New/Seed/Uncrossing/ThinCycles.lean`) over F_q(t).

Two facts, compiled:
1. Where the number-field proof breaks in characteristic p: it reads an integer vector inside the ring of
   integers and uses that `Int.cast` is injective (`vanishes_iff`, via `Int.cast_eq_zero`). In
   characteristic p this fails, so tests by "short integer vectors" carry only mod-p information.
2. What replaces the transference step: over any field F (any characteristic), orthogonality tests by
   vectors over F, or over F[t], put U in the F-span of the Y i *exactly*, so every multiple μ U (μ ∈ F[t])
   is an F[t]-combination of the Y i with error X = 0 and no quotient by t^b. The number-field statement
   `HasThinApproximation` needs Kronecker transference, an error 2^(3k+1) and the modulus 2^b; the
   function-field analogue needs none of them.
-/
import Mathlib

open Matrix Polynomial

namespace FFSeed

/-- In characteristic `p` the integers are not read faithfully: `p ↦ 0`. This is the step of
`IsNetwork.exists_orthogonal_of_imagesInHull` (`vanishes_iff`) that has no analogue over `F_q[t]`. -/
theorem int_cast_not_injective (F : Type*) [Ring F] (p : ℕ) [hp : Fact p.Prime] [CharP F p] :
    ¬ Function.Injective (Int.cast : ℤ → F) := by
  intro h
  have : ((p : ℤ) : F) = ((0 : ℤ) : F) := by simp
  have := h this
  exact hp.out.ne_zero (by exact_mod_cast this)

variable {F : Type*} [Field F] {I ι : Type*} [Fintype I] [DecidableEq I] [Fintype ι]

/-- **Exact transference over a field.** If every vector orthogonal to all `Y i` is orthogonal to `U`,
then `U` is an `F`-combination of the `Y i`. -/
theorem exists_eq_sum_of_orthogonal (U : I → F) (Y : ι → I → F)
    (h : ∀ y : I → F, (∀ i, y ⬝ᵥ Y i = 0) → y ⬝ᵥ U = 0) : ∃ c : ι → F, U = ∑ i, c i • Y i := by
  have hU : U ∈ Submodule.span F (Set.range Y) := by
    by_contra hU
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hU inferInstance
    let y : I → F := fun j => f (Pi.single j 1)
    have hy : ∀ v : I → F, f v = y ⬝ᵥ v := fun v => by
      have := LinearMap.pi_apply_eq_sum_univ f v
      rw [this, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [y, smul_eq_mul, mul_comm]
      congr 2; ext k; simp [Pi.single_apply, eq_comm]
    refine hf ?_
    rw [hy]
    refine h y fun i => ?_
    rw [← hy]
    have : f (Y i) ∈ (Submodule.span F (Set.range Y)).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
    rw [hmap] at this
    simpa using this
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hU
  exact ⟨c, hc.symm⟩

/-- **The function-field `HasThinApproximation`.** Tests by vectors over `F[t]` (of any degree;
constants suffice) give, for every multiple `μ ∈ F[t]`, an exact representation
`μ U = ∑ μ' i • Y i` in `I → F[t]`: error `X = 0`, quotient `Z = 0`, no modulus `t ^ b`. -/
theorem exact_thinApproximation (U : I → F) (Y : ι → I → F)
    (h : ∀ y : I → F[X], (∀ i, y ⬝ᵥ (fun x => C (Y i x)) = 0) → y ⬝ᵥ (fun x => C (U x)) = 0)
    (μ : F[X]) : ∃ μ' : ι → F[X], (fun x => μ * C (U x)) = ∑ i, μ' i • (fun x => C (Y i x)) := by
  -- constant test vectors are enough
  have h' : ∀ y : I → F, (∀ i, y ⬝ᵥ Y i = 0) → y ⬝ᵥ U = 0 := fun y hy => by
    have hC : ∀ v : I → F, (fun x => C (y x)) ⬝ᵥ (fun x => C (v x)) = C (y ⬝ᵥ v) := fun v => by
      simp [dotProduct, map_sum]
    have := h (fun x => C (y x)) fun i => by rw [hC, hy i, map_zero]
    rwa [hC, C_eq_zero] at this
  obtain ⟨c, hc⟩ := exists_eq_sum_of_orthogonal U Y h'
  refine ⟨fun i => μ * C (c i), funext fun x => ?_⟩
  rw [hc]
  simp [Finset.sum_apply, Finset.mul_sum, mul_assoc]

end FFSeed

#print axioms FFSeed.int_cast_not_injective
#print axioms FFSeed.exists_eq_sum_of_orthogonal
#print axioms FFSeed.exact_thinApproximation
