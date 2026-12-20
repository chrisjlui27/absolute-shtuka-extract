import OAI.NumberTheory.EllipticRank.QBar.Base
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.ArakelovDegree

/-!
# The one-factor shadow: what OpenAI's square and Alpöge's geometry share, checked by Lean

OpenAI's BSD proof (github.com/openai/math @ 25d68c07) keeps one copy of `Spec ℤ` and the data a
pushforward from `Spec ℤ ×_{𝔽₁} Spec ℤ` would give. Its *one-factor* part (no slots, no evaluation, no
lenses) is the reduction gauge `QGauge` under every `Square.Chassis`: a rank world `C` with a height
`ht`, reductions `red p` into a "hot" world `H` of depth `D`, and a grading inequality that pays for
each prime's lost length out of the height.

Alpöge's `ArithmeticGaussianGeometry` (AGG) has the same three things, but split differently:
places `pl ℓ` (ℓ-adic lattices with a shift flow), residue geometries `res P` over `F̄_P`, and an
Arakelov degree `d` (proved to exist from `primeDefectBound`).

This file states both grading inequalities in one schema, `GradesWithRebate`, and proves that each
object satisfies it. The dictionary it checks:

| schema        | square (`QGauge`)                          | AGG (`ArakelovDegree`)                         |
|---------------|--------------------------------------------|------------------------------------------------|
| weight `ht`   | `q.ht` (height, ≥ 0 side)                  | `-d.deg` (degree is ≤ 0 on step subspaces)     |
| kernel        | `U.ker f` (cut by `f = 0`)                 | `flat S` (part of `S` in the right summand)    |
| image         | `U.image f`                                | `firstProjection S`                            |
| rebate        | `Σ_{p ∈ labels} (D·dim im − dim im(red_p))`| `Σ_ℓ log ℓ · rel_ℓ(lattice of image, image of lattice)` |
| fee           | multiplicative, `δ · ht U`                 | additive, `card · log 2`                       |
| admissible    | every zone                                 | step-generated subspaces                       |

The rebate is the same quantity in both: the length (in log units) of the torsion that appears when
one takes the image *after* passing to the prime, summed over primes, i.e. log of an index. The square
truncates it at depth `D` (its hot objects are free of rank `dim` at depth `D`: `free_red`); AGG
keeps the full ℓ-adic lattice in `pl ℓ` and reduces to depth one in `res P`.

We also check that reductions carry images in both (`red_carries` vs `map_red_le_and_rel_le`).

Not shared (outside the shadow): the square has slots, evaluations, lenses and the radix law
(second factor, global digit shift); AGG has the Gaussian layer (partitions → filtrations, renaming
group, `prod`, `dense`), which the square's Lean does not contain at all.
-/

namespace Fold

/-- **Grading with rebate.** For every admissible `U`: the weights of the kernel and image, plus
what the primes rebate, are at most the weight of `U` plus a fee. -/
def GradesWithRebate {R Z Zk Zi : Type*} [Add R] [LE R]
    (ht : Z → R) (htk : Zk → R) (hti : Zi → R) (ker : Z → Zk) (img : Z → Zi)
    (rebate fee : Z → R) (adm : Z → Prop) : Prop :=
  ∀ U, adm U → htk (ker U) + hti (img U) + rebate U ≤ ht U + fee U

/-- **Reductions carry images.** If the image of `U` lies in `V`, the image of the reduction of
`U` lies in the reduction of `V`. -/
def CarriesImages {Z Zt W Wt : Type*} [LE Zt] [LE Wt]
    (red : Z → W) (redt : Zt → Wt) (img : Z → Zt) (imgR : W → Wt) : Prop :=
  ∀ U V, img U ≤ V → imgR (red U) ≤ redt V

section Square
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HX NSA

variable {G : Scale} {P : NSA.Obj.{0}} {labels : HFinset P} [G.Light labels] {D : G.R}
  {sigX : Sig G} (q : QGauge G P labels D sigX)

/-- The square's per-arrow rebate: depth-`D` length of the image minus the length of the image of
the reduction, summed over the internal set of primes. -/
noncomputable def squareRebate {A B : sigX.Wire} (f : sigX.Arr A B) (U : q.C.Zone A) : G.R :=
  Scale.sumOn labels (fun p => D * (U.image f).dim - ((q.red p U).image f).dim)

/-- **The square's one-factor part grades with rebate** (fee `δ · ht U`). -/
theorem square_gradesWithRebate {A B : sigX.Wire} (f : sigX.Arr A B) :
    GradesWithRebate (q.ht (A := A)) (q.ht (A := A)) (q.ht (A := B))
      (fun U => U.ker f) (fun U => U.image f) (squareRebate q f) (fun U => q.δ * q.ht U)
      (fun _ => True) := by
  intro U _
  have h := q.ht_grade U f
  unfold squareRebate
  calc _ ≤ (1 + q.δ) * q.ht U := h
    _ = q.ht U + q.δ * q.ht U := by ring

/-- **The square's reductions carry images** (field `red_carries`). -/
theorem square_carriesImages (p : P) {A B : sigX.Wire} (f : sigX.Arr A B) :
    CarriesImages (q.red p (A := A)) (q.red p (A := B)) (fun U => U.image f)
      (fun W => W.image f) :=
  fun U V h => q.red_carries p U f V h

end Square

section AGG
open ArithmeticProofFramework ArithmeticGaussianGeometry

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (ι κ : Type) [Fintype ι] [Fintype κ]

/-- **AGG grades with rebate**, with weight `-deg`, rebate `Σ_ℓ log ℓ · (local image defect)` and
additive fee `card · log 2`, on step-generated subspaces (from the degree's `cut` field). -/
theorem agg_gradesWithRebate :
    GradesWithRebate (fun S : A.M.Sub (ι ⊕ κ) => -d.deg S) (fun S : A.M.Sub κ => -d.deg S)
      (fun S : A.M.Sub ι => -d.deg S) (fun S => flat S) (fun S => firstProjection S)
      (fun S => A.globalImageDefect (projLeftMatrix ι κ) S)
      (fun _ => (Fintype.card (ι ⊕ κ) : ℝ) * Real.log 2) A.IsStepGenerated := by
  intro S hS
  have h := d.cut S hS
  simp only at h ⊢
  linarith

/-- **AGG's reductions carry images** (first half of `map_red_le_and_rel_le`, plus monotonicity of
`red P`): the square's `red_carries` in AGG's language. -/
theorem agg_carriesImages (P : Nat.Primes) (t : Matrix κ ι ℤ) :
    CarriesImages (A.red P (ι := ι)) (A.red P (ι := κ))
      (fun S => SubmoduleSystem.Sub.map (intMatrixCast ℚ t) S)
      (fun W => SubmoduleSystem.Sub.map (intMatrixCast _ t) W) :=
  fun S V h => le_trans (A.map_red_le_and_rel_le P t S).1 ((A.red P).monotone h)

/-- **AGG's reductions are exact on rank** (`rank_red`), the depth-one case of the square's
`free_red` (hot reduction free of rank `dim U` at depth `D`). -/
theorem agg_rank_red (P : Nat.Primes) (S : A.M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (M := (A.res P).M) (A.red P S) =
      FiniteMassSubmoduleSystem.rank S :=
  A.rank_red P S

end AGG

end Fold
