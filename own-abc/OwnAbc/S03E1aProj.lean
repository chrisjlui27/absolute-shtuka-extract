import OwnAbc.S03E1aWt
import P.AbcPolynomialMethod.DerivativeIdealElimination.ArithmeticCondition

/-!
# Step 3, E1a: the generic projection, applied

Status: **ours** (Mathlib + release *statements*). `step3-math.md`, §4' (E1a) and §7.

Over a field `L ⊇ K`, in `L[φ][X]` take the `K`-module `SP = span(x_v^(a_v)) + X·U`. Its constant parts span the
`|φ|`-dimensional space of the box powers. The generic-projection lemma (with `π` = the constant part, and
transcendence degree `|φ| + 1`) gives `V' ≤ SP` of dimension `≤ |φ| + 1` with the same constant parts and
`SP^(s+1) ≤ V'·SP^s + Σ_{j ≤ s} SP^j` (spans over `L`). A dimension count shows `V'` is spanned by one element
`X f₀` with zero constant part and one element `x_v^(a_v) + X h_v` for each `v`.
-/

set_option maxSynthPendingDepth 3

noncomputable section

namespace OwnAbc.E1a
open MvPolynomial
open Arithmetic.WittCoordinateVanishing

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]

/-- `span_K(x_v^(a_v)) + X·U`, in `L[φ][X]`. -/
def SP (U : Submodule K (MvPolynomial φ L)) (a : φ → ℕ) : Submodule K (Polynomial (MvPolynomial φ L)) :=
  Submodule.span K (Set.range fun v => Polynomial.C (X v ^ a v)) ⊔ U.map ((Polynomial.monomial 1).restrictScalars K)

theorem linIndep_box (a : φ → ℕ) (ha : ∀ v, a v ≠ 0) :
    LinearIndependent K (fun v => (X v ^ a v : MvPolynomial φ L)) := by
  classical
  have hinj : Function.Injective fun v => Finsupp.single v (a v) := by
    intro v w hvw
    by_contra hne
    have := congrArg (fun f => f v) hvw
    simp [Ne.symm hne] at this
    exact ha v this
  have hL : LinearIndependent L (fun v => (X v ^ a v : MvPolynomial φ L)) := by
    have := (MvPolynomial.basisMonomials φ L).linearIndependent.comp _ hinj
    convert this using 1
    funext v
    simp [X_pow_eq_monomial]
  refine hL.restrict_scalars ?_
  intro c d hcd
  simp only [Algebra.smul_def, mul_one] at hcd
  exact (algebraMap K L).injective hcd

theorem SP_split {U : Submodule K (MvPolynomial φ L)} {a : φ → ℕ} {y : Polynomial (MvPolynomial φ L)} (hy : y ∈ SP U a) :
    y.coeff 0 ∈ Submodule.span K (Set.range fun v => (X v ^ a v : MvPolynomial φ L)) ∧
      ∃ u ∈ U, y = Polynomial.C (y.coeff 0) + Polynomial.monomial 1 u := by
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hq
  have key : p = Polynomial.C (p.coeff 0) ∧
      p.coeff 0 ∈ Submodule.span K (Set.range fun v => (X v ^ a v : MvPolynomial φ L)) := by
    clear hy hq
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      dsimp only
      rw [Polynomial.coeff_C_zero]
      exact ⟨rfl, Submodule.subset_span ⟨v, rfl⟩⟩
    | zero => simp
    | add x y _ _ hx hy =>
      refine ⟨?_, by simpa using Submodule.add_mem _ hx.2 hy.2⟩
      rw [Polynomial.coeff_add, map_add, ← hx.1, ← hy.1]
    | smul c x _ hx =>
      refine ⟨?_, by simpa using Submodule.smul_mem _ c hx.2⟩
      rw [Polynomial.coeff_smul, ← Polynomial.smul_C, ← hx.1]
  have hc : (p + ((Polynomial.monomial 1).restrictScalars K) u).coeff 0 = p.coeff 0 := by simp
  rw [hc]
  exact ⟨key.2, u, hu, by rw [LinearMap.restrictScalars_apply, ← key.1]⟩

/-- **The generic projection, applied to `SP`.** -/
theorem proj_SP [Infinite K] [Fintype φ] (hdep : PolynomialMvPolynomialCondition_7)
    (hnorm : FamAlgebraicIndependentCondition) (U : Submodule K (MvPolynomial φ L)) (hU : U.FG) (a : φ → ℕ)
    (ha : ∀ v, a v ≠ 0) :
    ∃ f₀ ∈ U, ∃ (h : φ → MvPolynomial φ L) (s : ℕ), (∀ v, h v ∈ U) ∧
      Submodule.span L (SP U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
        Submodule.span L (insert (Polynomial.monomial 1 f₀)
            (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
          Submodule.span L (SP U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
        ⨆ j ≤ s, Submodule.span L (SP U a : Set (Polynomial (MvPolynomial φ L))) ^ j := by
  classical
  let π : Polynomial (MvPolynomial φ L) →ₗ[K] MvPolynomial φ L := (Polynomial.lcoeff (MvPolynomial φ L) 0).restrictScalars K
  have hπ : ∀ y, π y = y.coeff 0 := fun y => rfl
  have hli := linIndep_box (K := K) (L := L) a ha
  have hCmem : ∀ v, Polynomial.C (X v ^ a v) ∈ SP U a := fun v =>
    Submodule.mem_sup_left (Submodule.subset_span ⟨v, rfl⟩)
  have hmap : (SP U a).map π = Submodule.span K (Set.range fun v => (X v ^ a v : MvPolynomial φ L)) := by
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact (SP_split hy).1
    · rw [Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      exact ⟨_, hCmem v, by rw [hπ, Polynomial.coeff_C_zero]⟩
  have hrank : Module.finrank K (Submodule.span K (Set.range fun v => (X v ^ a v : MvPolynomial φ L))) =
      Fintype.card φ := finrank_span_eq_card hli
  have hfg : (SP U a).FG := (Submodule.fg_span (Set.finite_range _)).sup (hU.map _)
  obtain ⟨V', s, hV'le, hV'rank, hV'map, hpow⟩ := hnorm K L (Polynomial (MvPolynomial φ L)) (MvPolynomial φ L)
    (Fintype.card φ + 1) (SP U a) π (hdep L φ) hfg (by rw [hmap, hrank]; omega)
  have hq : ∀ v, ∃ q ∈ V', π q = X v ^ a v := fun v => by
    have : X v ^ a v ∈ V'.map π := by rw [hV'map, hmap]; exact Submodule.subset_span ⟨v, rfl⟩
    exact Submodule.mem_map.1 this
  choose q hqV hqπ using hq
  have hh : ∀ v, ∃ u ∈ U, q v = Polynomial.C (X v ^ a v) + Polynomial.monomial 1 u := fun v => by
    obtain ⟨-, u, hu, heq⟩ := SP_split (hV'le (hqV v))
    refine ⟨u, hu, ?_⟩
    rw [← hqπ v, hπ]
    exact heq
  choose h hhU hqh using hh
  have : FiniteDimensional K (SP U a) := Module.Finite.iff_fg.2 hfg
  have : FiniteDimensional K V' := Submodule.finiteDimensional_of_le hV'le
  have hker : Module.finrank K (LinearMap.ker (π.domRestrict V')) ≤ 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict V')
    have h2 : Module.finrank K (LinearMap.range (π.domRestrict V')) = Fintype.card φ := by
      rw [LinearMap.range_domRestrict, hV'map, hmap, hrank]
    omega
  obtain ⟨w, hw⟩ := finrank_le_one_iff.1 hker
  have hw0 : π ((w : V') : Polynomial (MvPolynomial φ L)) = 0 := w.2
  obtain ⟨-, f₀, hf₀, hwf⟩ := SP_split (hV'le (w : V').2)
  rw [← hπ, hw0, map_zero, zero_add] at hwf
  have hspan : Submodule.span L (V' : Set (Polynomial (MvPolynomial φ L))) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
        (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) := by
    rw [Submodule.span_le]
    intro y hy
    apply Submodule.span_le_restrictScalars K L
    have hyS : π y ∈ Submodule.span K (Set.range fun v => (X v ^ a v : MvPolynomial φ L)) := by
      rw [← hmap, ← hV'map]; exact Submodule.mem_map_of_mem hy
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hyS
    have hr : y - ∑ v, c v • q v ∈ V' := V'.sub_mem hy (V'.sum_mem fun v _ => V'.smul_mem _ (hqV v))
    have hrk : (⟨_, hr⟩ : V') ∈ LinearMap.ker (π.domRestrict V') := by
      rw [LinearMap.mem_ker]
      change π (y - ∑ v, c v • q v) = 0
      rw [map_sub, map_sum]
      simp only [map_smul, hqπ]
      rw [hc, sub_self]
    obtain ⟨d, hd⟩ := hw ⟨_, hrk⟩
    have hd' : d • ((w : V') : Polynomial (MvPolynomial φ L)) = y - ∑ v, c v • q v :=
      congrArg (fun z : LinearMap.ker (π.domRestrict V') => ((z : V') : Polynomial (MvPolynomial φ L))) hd
    have hy' : y = d • Polynomial.monomial 1 f₀ +
        ∑ v, c v • (Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v)) := by
      rw [← hwf, hd']
      simp only [← hqh]
      abel
    rw [hy']
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨v, rfl⟩)))
  refine ⟨f₀, hf₀, h, s, hhU, le_trans hpow ?_⟩
  gcongr ?_ * _ ⊔ _

end OwnAbc.E1a
