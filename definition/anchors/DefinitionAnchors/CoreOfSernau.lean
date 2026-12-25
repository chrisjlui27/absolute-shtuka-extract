import DefinitionAnchors.Core
import New.Model.Gaussian.ProductFormula.Defs

/-!
# Sernau's height datum has the common core

Sernau's `Gaussian.LocalLogVolumeFamily K` gives a `DefinitionCore.HeightCore`, with his partition
profiles as profiles (all allowed) and the primes of `K` as index: `heightCore`. The integer matrix
is read over `K` for `J` and over the algebraic integers for `Δ 𝔭`.

* `columnRules`: every `ConvexLogVolume` over a commutative ring has the common column rules.
* `convexOn_shifts`: a convex log volume is convex in the shifts alone (Sernau's field is convexity
  in the coefficients and the shifts together).
* `heightCore`: the common core, with `Δ 𝔭 ≤ J` read off the lower end of `sum_loss_mem_Icc`.

The fields of Sernau's structure that are not used: `invariant` (local permutations and
rotations), convexity in the coefficients, `homogeneous`, the two tail bounds
(`pairLogVolume_zero_le`, `le_pairLogVolume_sub`), `hasOrderGE`, and the upper end of
`sum_loss_mem_Icc` (Hadamard's bound).
-/

open Matrix Finset Gaussian Discrete ValuedModule DefinitionCore NumberField IsDedekindDomain

namespace DefinitionAnchors.CoreOfSernau

/-- The label `(x i, β i)` of column `i`. -/
def labels {κ : Type} (x : κ → PartitionProfile) (β : κ → ℝ) (i : κ) : Label := (x i, β i)

theorem labels_elim {κ κ' : Type} (x : κ → PartitionProfile) (β : κ → ℝ) (x' : κ' → PartitionProfile)
    (β' : κ' → ℝ) :
    labels (Sum.elim x x') (Sum.elim β β') = Sum.elim (labels x β) (labels x' β') := by
  funext i
  cases i <;> rfl

section Ring

variable {O : Type} [CommRing O]

/-- A convex log volume over `O` as a function of an integer matrix, profiles and shifts. -/
def toCore (J : ConvexLogVolume O) : ColumnFunction PartitionProfile :=
  fun _ _ _ _ v x β => J.vol (v.map (Int.castRingHom O)) (labels x β)

variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
theorem map_fromBlocks (v : Matrix ρ κ ℤ) (u : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) :
    (fromBlocks v u 0 v').map (Int.castRingHom O) =
      fromBlocks (v.map (Int.castRingHom O)) (u.map (Int.castRingHom O)) 0
        (v'.map (Int.castRingHom O)) := by
  rw [fromBlocks_map]
  congr 1
  ext
  simp

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
theorem map_zero_cast : (0 : Matrix ρ κ' ℤ).map (Int.castRingHom O) = 0 := by ext; simp

/-- An admissible matrix is surjective over every ring: it has every unit vector as a column. -/
theorem surjective_of_admissible [DecidableEq ρ] {Q : PartitionProfile → Prop} {v : Matrix ρ κ ℤ}
    {x : κ → PartitionProfile} (h : Admissible Q v x) :
    (v.map (Int.castRingHom O)).mulVec.Surjective := by
  classical
  choose i hi using h.2
  intro y
  refine ⟨fun k => ∑ j, if k = i j then y j else 0, funext fun j' => ?_⟩
  have key : ∀ j, ∑ k, ((v j' k : ℤ) : O) * (if k = i j then y j else 0) =
      if j' = j then y j else 0 := by
    intro j
    rw [Finset.sum_eq_single (i j)]
    · simp [hi]
    · intro b _ hb; simp [hb]
    · simp
  calc (v.map (Int.castRingHom O) *ᵥ fun k => ∑ j, if k = i j then y j else 0) j'
    _ = ∑ k, ∑ j, ((v j' k : ℤ) : O) * (if k = i j then y j else 0) := by
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
    _ = ∑ j, ∑ k, ((v j' k : ℤ) : O) * (if k = i j then y j else 0) := Finset.sum_comm
    _ = ∑ j, if j' = j then y j else 0 := Finset.sum_congr rfl fun j _ => key j
    _ = y j' := by simp

/-- **Every convex log volume has the common column rules.** -/
theorem columnRules (J : ConvexLogVolume O) : ColumnRules (fun _ => True) (toCore J) where
  add v x β v' x' β' _ _ := by
    simp only [toCore]
    rw [map_fromBlocks, map_zero_cast, labels_elim, J.fromBlocks_eq]
  diag x β _ := by
    simp only [toCore]
    rw [Matrix.map_one _ (map_zero _) (map_one _), J.one]
    rfl
  mono v x β v' x' β' p p' q hv hv' h1 h2 e r := by
    subst e
    have onto := surjective_of_admissible (O := O) hv'
    simp only [toCore]
    rw [Matrix.map_mul, Matrix.map_mul] at onto ⊢
    refine J.mul_mul_le _ _ (fun i i' ne => ?_) (Matrix.square_of_invertible p p' h1 h2)
      (surjective_of_admissible hv) onto
    have : q i i' ≠ 0 := fun h => ne (by simp [h])
    exact ⟨(r i i' this).1.symm, (r i i' this).2⟩
  triangular v x β u v' x' β' hv hv' _ := by
    simp only [toCore]
    rw [map_fromBlocks, map_fromBlocks, map_zero_cast, labels_elim, J.fromBlocks_eq]
    exact J.add_le _ _ _ (surjective_of_admissible hv) (surjective_of_admissible hv')
  raise v x β c hv := J.raise (surjective_of_admissible hv) (labels x β) c

/-- A convex log volume is convex in the shifts alone. -/
theorem convexOn_shifts (J : ConvexLogVolume O) {V : Matrix ρ κ O} (hV : V.mulVec.Surjective)
    (x : κ → PartitionProfile) : ConvexOn ℝ Set.univ fun β : κ → ℝ => J.vol V (labels x β) := by
  obtain ⟨g, a, ha⟩ := exists_frames (labels x 0)
  have conv := J.convexOn hV g
  have eq : ∀ β : κ → ℝ, labels x β = frames g fun i => ((a i).1, β i) := by
    intro β
    funext i
    have := congrArg Prod.fst (congrFun ha i)
    exact Prod.ext this.symm rfl
  refine ⟨convex_univ, fun β _ β' _ s t hs ht hst => ?_⟩
  have lin : (fun i => ((a i).1, (s • β + t • β') i)) =
      s • (fun i => ((a i).1, β i)) + t • fun i => ((a i).1, β' i) := by
    funext i
    refine Prod.ext ?_ ?_
    · simp [← add_smul, hst]
    · simp
  have := conv.2 (Set.mem_univ fun i => ((a i).1, β i)) (Set.mem_univ fun i => ((a i).1, β' i))
    hs ht hst
  simp only [eq]
  rw [lin]
  exact this

end Ring

/-! ### The local log volume family -/

variable {K : Type} [Field K] [NumberField K]

/-- **Sernau's datum has the common core.** -/
theorem heightCore (F : LocalLogVolumeFamily K) :
    HeightCore (fun _ => True) (HeightOneSpectrum (𝓞 K)) (toCore F.toConvexLogVolume)
      fun 𝔭 => toCore (F.Δ 𝔭) where
  global := columnRules _
  atPrime 𝔭 := columnRules _
  le 𝔭 _ _ _ _ _ v x β hv := by
    have hw := surjective_of_admissible (O := 𝓞 K) hv
    have bound := (F.sum_loss_mem_Icc {𝔭} hw (labels x β)).1
    rw [Finset.sum_singleton] at bound
    have loss := (mul_nonneg_iff_of_pos_left 𝔭.normalizedLogNorm_pos).1 bound
    have e1 : (v.map (Int.castRingHom (𝓞 K))).mapAlgebraMap K = v.map (Int.castRingHom K) := by
      ext; simp [Matrix.mapAlgebraMap]
    have e2 : (v.map (Int.castRingHom (𝓞 K))).mapAlgebraMap (𝓞 (AlgebraicClosure K)) =
        v.map (Int.castRingHom (𝓞 (AlgebraicClosure K))) := by
      ext; simp [Matrix.mapAlgebraMap]
    rw [e1, e2] at loss
    simp only [toCore]
    linarith
  convex v x hv := convexOn_shifts _ (surjective_of_admissible hv) x

end DefinitionAnchors.CoreOfSernau
