import Mathlib

/-!
# No finite-dimensional World: the packing axiom alone

gln's `World` has `exists_packing ι : ∃ Φ, IsPacking Φ ∧ …` with
`IsPacking Φ := (∃ Q, Φ.map fst = Q.pow ι) ∧ Φ.map snd = ⊤ ∧ Φ ⊓ ker fst = ⊥ ∧ Φ ⊓ ker snd = ⊥`
(`GaussianModel/Foundations/Defs/TensorSubobjectAxioms.lean`). Here we read it in the naive
finite-dimensional model: subobjects of `W^ι` are `K`-subspaces of `ι → W`, `fst`/`snd` are the
restrictions to the `ι` and `Unit` coordinates, `Q.pow ι` is `Q^ι`. Then packing fails as soon as
`#ι > dim W` (and `W ≠ 0`). No rank function, rotation or Gaussian law is used: `Φ` is the graph of a
linear isomorphism `Q^ι ≅ W`, so `#ι · dim Q = dim W`.
-/

open Module

variable {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [Fintype ι]

/-- restriction to the `ι` coordinates -/
def fstL : ((ι ⊕ Unit) → W) →ₗ[K] (ι → W) := LinearMap.funLeft K W Sum.inl
/-- restriction to the `Unit` coordinate -/
def sndL : ((ι ⊕ Unit) → W) →ₗ[K] (Unit → W) := LinearMap.funLeft K W Sum.inr

structure IsPacking (Φ : Submodule K ((ι ⊕ Unit) → W)) : Prop where
  source : ∃ Q : Submodule K W, Φ.map (fstL (K := K)) = Submodule.pi Set.univ (fun _ : ι => Q)
  target : Φ.map (sndL (K := K) (ι := ι)) = ⊤
  functional : Φ ⊓ LinearMap.ker (fstL (K := K)) = ⊥
  injective : Φ ⊓ LinearMap.ker (sndL (K := K) (ι := ι)) = ⊥

theorem finrank_map_of_inf_ker {V U : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
    [FiniteDimensional K V] (f : V →ₗ[K] U) (Φ : Submodule K V) (h : Φ ⊓ LinearMap.ker f = ⊥) :
    finrank K (Φ.map f) = finrank K Φ := by
  have hinj : Function.Injective (f.domRestrict Φ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_domRestrict, ← Submodule.disjoint_iff_comap_eq_bot]
    exact disjoint_iff.2 h
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj]

theorem finrank_pi_const (Q : Submodule K W) :
    finrank K (Submodule.pi Set.univ (fun _ : ι => Q)) = Fintype.card ι * finrank K Q := by
  classical
  let e : Submodule.pi Set.univ (fun _ : ι => Q) ≃ₗ[K] (ι → Q) :=
    { toFun := fun x i => ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
      invFun := fun y => ⟨fun i => (y i).1, fun i _ => (y i).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp

theorem not_isPacking (hW : Nontrivial W) (hι : finrank K W < Fintype.card ι)
    (Φ : Submodule K ((ι ⊕ Unit) → W)) : ¬ IsPacking Φ := by
  rintro ⟨⟨Q, hQ⟩, ht, hf, hi⟩
  have h1 : finrank K Φ = Fintype.card ι * finrank K Q := by
    rw [← finrank_map_of_inf_ker _ Φ hf, hQ, finrank_pi_const]
  have h2 : finrank K Φ = finrank K W := by
    rw [← finrank_map_of_inf_ker _ Φ hi, ht, finrank_top, Module.finrank_pi_fintype]
    simp
  have hpos : 0 < finrank K W := Module.finrank_pos
  rcases Nat.eq_zero_or_pos (finrank K Q) with h0 | h0
  · rw [h0, mul_zero] at h1; omega
  · have : Fintype.card ι ≤ Fintype.card ι * finrank K Q := Nat.le_mul_of_pos_right _ h0
    omega

/-- In particular no finite-dimensional nonzero `W` satisfies `exists_packing` for every finite `ι`. -/
theorem no_finite_world (hW : Nontrivial W)
    (pack : ∀ (n : ℕ), ∃ Φ : Submodule K ((Fin n ⊕ Unit) → W), IsPacking Φ) : False := by
  obtain ⟨Φ, h⟩ := pack (finrank K W + 1)
  exact not_isPacking hW (by simp) Φ h

#print axioms not_isPacking
#print axioms no_finite_world
