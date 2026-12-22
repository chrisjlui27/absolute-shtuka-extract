import CrossingPoint.Prelude

/-!
# Support-type functionals cannot price a GHZ tensor as a flat does

A flat (Alpöge's `Flat`, EG's Euclidean point, the *planar crossing point* of track 50) prices
the unit (GHZ) tensor with legs at a finite set `S` of the plane by the half-perimeter of the
convex hull of `S` (`vleftIdentity`), and an `N × N` identity (wire) by `N ^ dist`.

Every explicit construction of spectral points that works with *supports* has the form
`T ↦ sup over distributions `P` on (part of) the support of `T` of `Ψ(law of the index vector)`,
possibly after a choice of local bases (Strassen's support functionals; also any entropy-linear
"cut information" variant). This file proves the one combinatorial fact that rules all of them
out as flats:

* `laws_ghz_subset_ghzPair`: the laws of index vectors realised on the unit tensor on all legs
  are realised on the product of two unit tensors on complementary clusters of legs
  (correlate the two symbols).
* `ghz_laws_relabel_mem`: the same holds in *every* choice of bases, for two wires (a nonsingular
  matrix has a nonzero transversal, `exists_perm_ne_zero`), up to relabelling indices on each leg.

So a support-type functional `F` always has `F(GHZ on S₁ ∪ S₂) ≤ F(GHZ on S₁) · F(GHZ on S₂)`
for disjoint clusters, i.e. its GHZ rate is subadditive under disjoint unions. The flat rate
(half-perimeter) is not: two short wires far apart (`not_flat_of_ghz_le_pair`).
Statements and proofs are Mathlib-only.
-/

namespace CrossingPoint

/-- A tensor with unit weights in *sample form*: a set of samples `Ω` (the support) and, for each
leg `i`, the index `κ i ω` at which the sample `ω` sits on that leg. -/
structure SampleTensor (ι α : Type) where
  Ω : Type
  κ : ι → Ω → α

namespace SampleTensor

variable {ι α : Type}

/-- The index vector of a sample. -/
def know (T : SampleTensor ι α) (ω : T.Ω) : ι → α := fun i => T.κ i ω

/-- The laws of the index vector, over all distributions on the samples. A support-type
functional is a supremum of some function of these laws. -/
def laws (T : SampleTensor ι α) : Set (PMF (ι → α)) :=
  Set.range fun P : PMF T.Ω => P.map T.know

/-- A map of samples that preserves index vectors transports laws. -/
theorem laws_subset {T T' : SampleTensor ι α} (f : T.Ω → T'.Ω)
    (hf : ∀ ω, T'.know (f ω) = T.know ω) : T.laws ⊆ T'.laws := by
  rintro _ ⟨P, rfl⟩
  refine ⟨P.map f, ?_⟩
  show (P.map f).map T'.know = P.map T.know
  rw [PMF.map_comp]
  congr 1
  funext ω
  exact hf ω

end SampleTensor

open SampleTensor

/-- The unit (GHZ) tensor with `N` indices on all legs `ι`. -/
def ghz (ι : Type) (N : ℕ) : SampleTensor ι (Fin N) := ⟨Fin N, fun _ a => a⟩

/-- The product of two unit tensors on the clusters `{i | s i}` and `{i | ¬ s i}`: a sample is
a pair of symbols, the first known on the first cluster, the second on the other. For four legs
and two clusters of two this is the product of two wires. -/
def ghzPair {ι : Type} (s : ι → Bool) (N : ℕ) : SampleTensor ι (Fin N) :=
  ⟨Fin N × Fin N, fun i x => if s i then x.1 else x.2⟩

/-- **Coupling.** Every law realised on the GHZ tensor on all legs is realised on the product of
GHZ tensors on two clusters: put the same symbol on both factors. -/
theorem laws_ghz_subset_ghzPair {ι : Type} (s : ι → Bool) (N : ℕ) :
    (ghz ι N).laws ⊆ (ghzPair s N).laws :=
  laws_subset (T := ghz ι N) (T' := ghzPair s N) (fun a => (a, a)) fun a => by
    funext i
    simp only [know, ghzPair, ghz]
    cases s i <;> rfl

/-! ### In every choice of bases -/

/-- A nonsingular matrix has a nonzero transversal. -/
theorem exists_perm_ne_zero {K : Type} [Field K] {N : ℕ} (M : Matrix (Fin N) (Fin N) K)
    (h : M.det ≠ 0) : ∃ σ : Equiv.Perm (Fin N), ∀ a, M (σ a) a ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  obtain ⟨a, ha⟩ := hc σ
  exact smul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ a) ha)

/-- The support of the product of a matrix `M` on legs `0, 1` and a matrix `M'` on legs `2, 3`,
written in some bases: for wires, `M` and `M'` are the identity in those bases, so nonsingular. -/
def pairSupport {K : Type} [Field K] {N : ℕ} (M M' : Matrix (Fin N) (Fin N) K) :
    SampleTensor (Fin 4) (Fin N) where
  Ω := {v : Fin 4 → Fin N // M (v 0) (v 1) * M' (v 2) (v 3) ≠ 0}
  κ i v := v.1 i

/-- Relabel the indices on each leg. Entropies, and every invariant of index laws that does not
depend on the names of indices, are unchanged. -/
def relabel {ι α : Type} (e : ι → Equiv.Perm α) (v : ι → α) : ι → α := fun i => e i (v i)

/-- **Coupling in every basis.** For two wires written in arbitrary bases, the support of their
product realises every GHZ law on the four legs, after relabelling indices on each leg. -/
theorem ghz_laws_relabel_mem {K : Type} [Field K] {N : ℕ} (M M' : Matrix (Fin N) (Fin N) K)
    (hM : M.det ≠ 0) (hM' : M'.det ≠ 0) :
    ∃ e : Fin 4 → Equiv.Perm (Fin N),
      ∀ Q ∈ (ghz (Fin 4) N).laws, Q.map (relabel e) ∈ (pairSupport M M').laws := by
  obtain ⟨σ, hσ⟩ := exists_perm_ne_zero M hM
  obtain ⟨τ, hτ⟩ := exists_perm_ne_zero M' hM'
  refine ⟨![σ, 1, τ, 1], ?_⟩
  rintro _ ⟨P, rfl⟩
  let f : (ghz (Fin 4) N).Ω → (pairSupport M M').Ω := fun (a : Fin N) =>
    ⟨![σ a, a, τ a, a], by
      show M (σ a) a * M' (τ a) a ≠ 0
      exact mul_ne_zero (hσ a) (hτ a)⟩
  refine ⟨P.map f, ?_⟩
  show (P.map f).map (pairSupport M M').know = (P.map (ghz (Fin 4) N).know).map (relabel _)
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext a i
  fin_cases i <;> rfl

/-- So a supremum of any relabelling-invariant function of index laws is at least as large on the
two wires, in any bases, as on the GHZ tensor. -/
theorem le_of_forall_pairSupport {K : Type} [Field K] {N : ℕ}
    (Ψ : PMF (Fin 4 → Fin N) → ℝ) (inv : ∀ e Q, Ψ (Q.map (relabel e)) = Ψ Q)
    (M M' : Matrix (Fin N) (Fin N) K) (hM : M.det ≠ 0) (hM' : M'.det ≠ 0) {c : ℝ}
    (hc : ∀ Q ∈ (pairSupport M M').laws, Ψ Q ≤ c) : ∀ Q ∈ (ghz (Fin 4) N).laws, Ψ Q ≤ c := by
  obtain ⟨e, he⟩ := ghz_laws_relabel_mem M M' hM hM'
  intro Q hQ
  rw [← inv e Q]
  exact hc _ (he Q hQ)

/-! ### The flat prices -/

/-- Exponents can be compared once the base is at least two. -/
theorem le_of_rpow_le {N : ℕ} (hN : 2 ≤ N) {x y : ℝ} (h : (N : ℝ) ^ x ≤ (N : ℝ) ^ y) : x ≤ y := by
  have two : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact (Real.rpow_le_rpow_left_iff (by linarith)).1 h

/-- **No support-type functional is a flat.** Put four legs at the corners of a `w × h` rectangle
with `h < w`, the two wires along the short sides. A flat gives the GHZ tensor `N ^ (w + h)` (half
the perimeter) and the two wires `N ^ (h + h)`. A support-type functional has the first at most
the second (`le_of_forall_pairSupport`, `laws_ghz_subset_ghzPair`). Contradiction. -/
theorem not_flat_of_ghz_le_pair {N : ℕ} (hN : 2 ≤ N) {w h Fghz Fpair : ℝ} (hwh : h < w)
    (flat_ghz : Fghz = (N : ℝ) ^ (w + h)) (flat_pair : Fpair = (N : ℝ) ^ (h + h))
    (support : Fghz ≤ Fpair) : False := by
  rw [flat_ghz, flat_pair] at support
  have := le_of_rpow_le hN support
  linarith

end CrossingPoint
