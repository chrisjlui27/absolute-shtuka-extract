import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Field.ZMod

/-!
# The single carry at three sites reduces to two codes

Setting (Witt grading round 4/5, zl-grading clause §6.2): a dependency `∑ₙ aₙ ⊗ bₙ ⊗ cₙ = 0`
among `N` rank-one tensors over `𝔽₂` is recorded by three binary codes `U, V, W ⊆ 𝔽₂^N`
(the coordinate functions of the `aₙ`, `bₙ`, `cₙ`); the dependency condition is
`τ(u v w) = 0` for all codewords. Lifting the dependency mod 4 is the same as choosing free
`ℤ/4`-lifts `Ũ, Ṽ, W̃` with `τ(ũ ṽ w̃) = 0` in `ℤ/4` (`tensor_coord_eq_dot`).

Main result (`three_site_of_two_code`): if the lifts `Ũ, Ṽ` are such that the `ℤ/4`-span of
the products `ũ ṽ` is *saturated* (a free direct summand: every element with all coordinates
even is twice an element), then for **any** third family `w` satisfying the dependency
condition mod 2 there is a re-lift `w + 2δ` for which the dependency holds exactly mod 4.

So "the single carry is free at three sites" follows from the two-code statement
"Schur products of binary codes lift freely mod 4 for suitable lifts" (`TwoCodeLift`).
-/

namespace CarryCodes

open Finset

variable {N : ℕ}

/-- The standard pairing `τ(x y) = ∑ᵢ xᵢ yᵢ` on `(ℤ/4)^N`. -/
def dot (x y : Fin N → ZMod 4) : ZMod 4 := ∑ i, x i * y i

/-- A submodule of `(ℤ/4)^N` is saturated (equivalently, a free direct summand) if every element
all of whose coordinates are even is twice an element of it. -/
def Saturated (P : Submodule (ZMod 4) (Fin N → ZMod 4)) : Prop :=
  ∀ x ∈ P, 2 • x = 0 → ∃ y ∈ P, x = 2 • y

/-- reduction mod 2 -/
abbrev red : ZMod 4 →+* ZMod 2 := ZMod.castHom (by norm_num) (ZMod 2)

/-- the embedding `𝔽₂ → 2ℤ/4`, `a ↦ 2·â` -/
def twice (a : ZMod 2) : ZMod 4 := 2 * (a.val : ZMod 4)

/-- `twice` as an additive map. -/
def twiceHom : ZMod 2 →+ ZMod 4 where
  toFun := twice
  map_zero' := by decide
  map_add' := by decide

/-- `half` of an even element of `ℤ/4`. -/
def half (x : ZMod 4) : ZMod 2 := ((x.val / 2 : ℕ) : ZMod 2)

lemma twice_half : ∀ x : ZMod 4, 2 * x = 0 → twice (half x) = x := by decide

lemma twice_inj : ∀ a b : ZMod 2, twice a = twice b → a = b := by decide

lemma two_mul_mul_val : ∀ (x : ZMod 4) (b : ZMod 2),
    2 * (x * (b.val : ZMod 4)) = twice (red x * b) := by decide

lemma two_mul_val_mul : ∀ (a : ZMod 2) (x : ZMod 4),
    2 * ((a.val : ZMod 4) * x) = twice (a * red x) := by decide

lemma twice_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    twice (∑ i ∈ s, f i) = ∑ i ∈ s, twice (f i) := map_sum twiceHom f s

lemma val_mul_twice : ∀ (a : ZMod 2) (y : ZMod 4), 2 * y = 0 →
    (a.val : ZMod 4) * y = twice (a * half y) := by decide

lemma dot_add_right (x y z : Fin N → ZMod 4) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, sum_add_distrib]

lemma dot_add_left (x y z : Fin N → ZMod 4) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, sum_add_distrib]

lemma dot_smul_left (c : ZMod 4) (x y : Fin N → ZMod 4) : dot (c • x) y = c * dot x y := by
  simp [dot, mul_sum, mul_assoc]

lemma dot_two_smul_right (x y : Fin N → ZMod 4) : dot x (2 • y) = 2 * dot x y := by
  rw [two_smul, dot_add_right, two_mul]

lemma dot_two_smul_left (x y : Fin N → ZMod 4) : dot (2 • x) y = 2 * dot x y := by
  rw [two_smul, dot_add_left, two_mul]

/-- The pairing as a linear map in the first slot. -/
def dotL (y : Fin N → ZMod 4) : (Fin N → ZMod 4) →ₗ[ZMod 4] ZMod 4 where
  toFun x := dot x y
  map_add' x x' := dot_add_left x x' y
  map_smul' c x := by simp [dot_smul_left]

/-- **Re-lifting lemma.** Let `P = span p` be saturated and let `w` be orthogonal to `P` mod 2.
Then `w` has a re-lift `w + 2δ` orthogonal to `P` mod 4. -/
theorem relift {k : ℕ} (p : Fin k → Fin N → ZMod 4)
    (hP : Saturated (Submodule.span (ZMod 4) (Set.range p)))
    (w : Fin N → ZMod 4) (hw : ∀ j, 2 * dot (p j) w = 0) :
    ∃ δ : Fin N → ZMod 4, ∀ q ∈ Submodule.span (ZMod 4) (Set.range p), dot q (w + 2 • δ) = 0 := by
  classical
  set P := Submodule.span (ZMod 4) (Set.range p) with hPdef
  -- every element of P is orthogonal to w mod 2
  have hwP : ∀ q ∈ P, 2 * dot q w = 0 := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hw j
    | zero => simp [dot]
    | add x y _ _ hx hy => rw [dot_add_left, mul_add, hx, hy, add_zero]
    | smul c x _ hx => rw [dot_smul_left, mul_left_comm, hx, mul_zero]
  -- reduced generators and the linear system over 𝔽₂
  let pb : Fin k → Fin N → ZMod 2 := fun j i => red (p j i)
  let M : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) :=
    { toFun := fun y => ∑ j, y j • pb j
      map_add' := fun y y' => by simp [add_smul, sum_add_distrib]
      map_smul' := fun c y => by simp [smul_sum, smul_smul] }
  let c : Fin k → ZMod 2 := fun j => half (dot (p j) w)
  let C : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun y => ∑ j, y j * c j
      map_add' := fun y y' => by simp [add_mul, sum_add_distrib]
      map_smul' := fun a y => by simp [mul_sum, mul_assoc] }
  -- consistency: ker M ≤ ker C, using saturation
  have hker : LinearMap.ker M ≤ LinearMap.ker C := by
    intro y hy
    rw [LinearMap.mem_ker] at hy ⊢
    let x : Fin N → ZMod 4 := ∑ j, ((y j).val : ZMod 4) • p j
    have hxP : x ∈ P := Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hx2 : 2 • x = 0 := by
      funext i
      have hyi : (∑ j, y j * pb j i) = 0 := by
        have := congrFun hy i
        simpa [M, Finset.sum_apply] using this
      have : (2 • x) i = twice (∑ j, y j * pb j i) := by
        simp only [x, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, two_smul, ← two_mul,
          Finset.mul_sum, twice_sum]
        exact sum_congr rfl fun j _ => two_mul_val_mul (y j) (p j i)
      rw [this, hyi]; rfl
    obtain ⟨z, hzP, hxz⟩ := hP x hxP hx2
    have hdx : dot x w = 0 := by
      rw [hxz, dot_two_smul_left]; exact hwP z hzP
    -- dot x w = twice (C y)
    have hdx' : dot x w = twice (C y) := by
      simp only [x, C, LinearMap.coe_mk, AddHom.coe_mk, c]
      have hsum : dot (∑ j, ((y j).val : ZMod 4) • p j) w
          = ∑ j, ((y j).val : ZMod 4) * dot (p j) w := by
        have := map_sum (dotL w) (fun j => ((y j).val : ZMod 4) • p j) Finset.univ
        simp only [dotL, LinearMap.coe_mk, AddHom.coe_mk, dot_smul_left] at this
        exact this
      rw [hsum, twice_sum]
      exact sum_congr rfl fun j _ => val_mul_twice (y j) _ (hw j)
    rw [hdx'] at hdx
    exact twice_inj _ _ (hdx.trans (by decide : (0 : ZMod 4) = twice 0))
  -- functional on range M, then extend
  let ψ : LinearMap.range M →ₗ[ZMod 2] ZMod 2 :=
    (LinearMap.ker M).liftQ C hker ∘ₗ (M.quotKerEquivRange).symm.toLinearMap
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_extend ψ
  have hΨM : ∀ y, Ψ (M y) = C y := by
    intro y
    have h1 := congrArg (fun f => f ⟨M y, LinearMap.mem_range_self M y⟩) hΨ
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at h1
    rw [h1]
    simp only [ψ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    have : (M.quotKerEquivRange).symm ⟨M y, LinearMap.mem_range_self M y⟩
        = Submodule.Quotient.mk y := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    rw [this, Submodule.liftQ_apply]
  let e : Fin N → ZMod 2 := fun i => Ψ (Pi.single i 1)
  have hΨsum : ∀ x : Fin N → ZMod 2, Ψ x = ∑ i, x i * e i := by
    intro x
    conv_lhs => rw [show x = ∑ i, x i • Pi.single i (1 : ZMod 2) by
      funext t; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, e]
  refine ⟨fun i => ((e i).val : ZMod 4), ?_⟩
  -- check on generators, then span
  have hgen : ∀ j, dot (p j) (w + 2 • fun i => ((e i).val : ZMod 4)) = 0 := by
    intro j
    rw [dot_add_right, dot_two_smul_right]
    have hMj : M (Pi.single j 1) = pb j := by
      simp [M, Pi.single_apply]
    have hCj : C (Pi.single j 1) = c j := by
      simp [C, Pi.single_apply]
    have key : 2 * dot (p j) (fun i => ((e i).val : ZMod 4)) = dot (p j) w := by
      have h1 : Ψ (pb j) = c j := by rw [← hMj, hΨM, hCj]
      rw [hΨsum] at h1
      have : 2 * dot (p j) (fun i => ((e i).val : ZMod 4)) = twice (∑ i, pb j i * e i) := by
        simp only [dot, Finset.mul_sum, twice_sum]
        exact sum_congr rfl fun i _ => two_mul_mul_val (p j i) (e i)
      rw [this, h1]
      exact twice_half _ (hw j)
    rw [key, ← two_mul, hw j]
  intro q hq
  induction hq using Submodule.span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hgen j
  | zero => simp [dot]
  | add x y _ _ hx hy => rw [dot_add_left, hx, hy, add_zero]
  | smul a x _ hx => rw [dot_smul_left, hx, mul_zero]

/-- The coordinate of a lifted three-site tensor `∑ₙ ãₙ ⊗ b̃ₙ ⊗ c̃ₙ` at `(i, j, h)` is the
pairing of the code words `ũᵢ = (ãₙ i)ₙ`, `ṽⱼ`, `w̃ₕ`: the dependency lifts mod 4 iff all these
pairings vanish. -/
lemma tensor_coord_eq_dot {r s t : ℕ} (a : Fin N → Fin r → ZMod 4) (b : Fin N → Fin s → ZMod 4)
    (c : Fin N → Fin t → ZMod 4) (i : Fin r) (j : Fin s) (h : Fin t) :
    (∑ n, a n i * b n j * c n h) = dot ((fun n => a n i) * (fun n => b n j)) (fun n => c n h) := by
  simp [dot]

/-- **Three sites from two codes.** Let `u, v` be lifts of two codes whose Schur product span is
saturated, and let `w` satisfy the dependency condition mod 2. Then each `w h` re-lifts to
`w h + 2 δ h` so that the dependency holds exactly mod 4. -/
theorem three_site_of_two_code {r s t : ℕ} (u : Fin r → Fin N → ZMod 4)
    (v : Fin s → Fin N → ZMod 4) (w : Fin t → Fin N → ZMod 4)
    (hP : Saturated (Submodule.span (ZMod 4) (Set.range fun ij : Fin r × Fin s => u ij.1 * v ij.2)))
    (hdep : ∀ i j h, 2 * dot (u i * v j) (w h) = 0) :
    ∃ δ : Fin t → Fin N → ZMod 4, ∀ i j h, dot (u i * v j) (w h + 2 • δ h) = 0 := by
  classical
  let e := (finProdFinEquiv : Fin r × Fin s ≃ Fin (r * s))
  let p : Fin (r * s) → Fin N → ZMod 4 := fun m => u (e.symm m).1 * v (e.symm m).2
  have hrange : Set.range p = Set.range fun ij : Fin r × Fin s => u ij.1 * v ij.2 := by
    ext x; constructor
    · rintro ⟨m, rfl⟩; exact ⟨e.symm m, rfl⟩
    · rintro ⟨ij, rfl⟩; exact ⟨e ij, by simp [p]⟩
  have hδ : ∀ h, ∃ δ : Fin N → ZMod 4,
      ∀ q ∈ Submodule.span (ZMod 4) (Set.range p), dot q (w h + 2 • δ) = 0 := by
    intro h
    refine relift p (by rw [hrange]; exact hP) (w h) (fun m => ?_)
    exact hdep _ _ h
  choose δ hδ using hδ
  refine ⟨δ, fun i j h => hδ h _ (Submodule.subset_span ⟨e (i, j), by simp [p]⟩)⟩

/-- The two-code statement (open in general): any two families of `𝔽₂`-vectors admit lifts mod 4
whose Schur-product span is saturated. Together with `three_site_of_two_code` it gives the single
carry at three sites. -/
def TwoCodeLift : Prop :=
  ∀ (N r s : ℕ) (ub : Fin r → Fin N → ZMod 2) (vb : Fin s → Fin N → ZMod 2),
    ∃ (u : Fin r → Fin N → ZMod 4) (v : Fin s → Fin N → ZMod 4),
      (∀ i n, red (u i n) = ub i n) ∧ (∀ j n, red (v j n) = vb j n) ∧
      Saturated (Submodule.span (ZMod 4) (Set.range fun ij : Fin r × Fin s => u ij.1 * v ij.2))

end CarryCodes
