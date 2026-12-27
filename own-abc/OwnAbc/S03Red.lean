import OwnAbc.S03Proj

/-!
# The reduction lemma: an ideal of `K[σ]` has a reduction by `|σ| + 1` elements

Status: **ours** (Mathlib + release *definitions*). `step3-math.md`, §6.

`J = (f_1, …, f_n)`. In `A = K[σ][X]` take `V = span(f_i X)`; the generic-projection lemma (`S03Proj`, with `π = 0`
and `t = |σ| + 1`, since `A` has transcendence degree `|σ| + 1`) gives `V' ≤ V` of dimension `≤ |σ| + 1` with
`V^(s+1) ≤ V' V^s + Σ_(j≤s) V^j`. Everything in `V^j` is `c X^j` with `c ∈ J^j`; reading off the coefficient of
`X^(s+1)` gives `J^(s+1) ≤ (g) J^s` with `g` the `X`-coefficients of a basis of `V'`, hence `J^(s+j) ≤ (g)^j`.
-/

noncomputable section

namespace OwnAbc.Proj
open MvPolynomial Module
open Arithmetic.WittCoordinateVanishing
open scoped Pointwise

/-- **Transcendence degree** (`PolynomialMvPolynomialCondition_7`): `|σ| + 2` elements of `L[σ][X]` are
algebraically dependent. -/
theorem trdeg_own : PolynomialMvPolynomialCondition_7 := by
  intro L σ _ _ v hv
  have h := hv.cardinalMk_le_trdeg
  rw [← (MvPolynomial.optionEquivLeft L σ).trdeg_eq, MvPolynomial.trdeg_of_isDomain] at h
  simp [Cardinal.mk_fintype] at h

section Red
variable {σ K : Type} [Fintype σ] [Field K]

local notation "R" => MvPolynomial σ K
local notation "A" => Polynomial (MvPolynomial σ K)

/-- The polynomials `c X^j` with `c ∈ I`. -/
def Dm (I : Ideal R) (j : ℕ) : Submodule K A :=
  (I.restrictScalars K).map ((Polynomial.monomial j : R →ₗ[R] A).restrictScalars K)

theorem mem_Dm {I : Ideal R} {j : ℕ} {p : A} : p ∈ Dm I j ↔ ∃ c ∈ I, Polynomial.monomial j c = p := by
  simp [Dm]

theorem Dm_mul (I I' : Ideal R) (a b : ℕ) : Dm I a * Dm I' b ≤ Dm (I * I') (a + b) := by
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨c, hc, rfl⟩ := mem_Dm.1 hx
  obtain ⟨c', hc', rfl⟩ := mem_Dm.1 hy
  exact mem_Dm.2 ⟨c * c', Ideal.mul_mem_mul hc hc', by rw [Polynomial.monomial_mul_monomial]⟩

theorem Dm_pow (J : Ideal R) {E : Submodule K A} (hE : E ≤ Dm J 1) (j : ℕ) : E ^ j ≤ Dm (J ^ j) j := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero, Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    exact mem_Dm.2 ⟨1, by rw [Ideal.one_eq_top]; trivial, rfl⟩
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact (mul_le_mul' ih hE).trans (Dm_mul _ _ _ _)

theorem coeff_of_Dm {I : Ideal R} {j n : ℕ} {p : A} (hp : p ∈ Dm I j) (hn : n ≠ j) : p.coeff n = 0 := by
  obtain ⟨c, -, rfl⟩ := mem_Dm.1 hp
  rw [Polynomial.coeff_monomial, if_neg (Ne.symm hn)]

theorem reduction_aux [Infinite K] (J : Ideal R) :
    ∃ (g : Fin (Fintype.card σ + 1) → R) (s : ℕ), (∀ i, g i ∈ J) ∧
      ∀ j, J ^ (s + j) ≤ Ideal.span (Set.range g) ^ j := by
  classical
  -- generators
  obtain ⟨F, hF⟩ := (isNoetherianRing_iff.1 inferInstance : IsNoetherian R R).noetherian J
  set V : Submodule K A := Submodule.span K ((F : Set R).image fun f => Polynomial.monomial 1 f) with hV
  have hVD : V ≤ Dm J 1 := Submodule.span_le.2 (by
    rintro _ ⟨f, hf, rfl⟩
    exact mem_Dm.2 ⟨f, by rw [← hF]; exact Ideal.subset_span hf, rfl⟩)
  have hfg : V.FG := ⟨F.image fun f => Polynomial.monomial 1 f, by rw [Finset.coe_image]⟩
  obtain ⟨V', s, hV'V, hdim, -, hred⟩ := proj_own K K A A (Fintype.card σ + 1) V 0
    (trdeg_own K σ) hfg (by rw [Submodule.map_zero, finrank_bot]; exact Nat.zero_le _)
  rw [Submodule.span_eq, Submodule.span_eq] at hred
  -- the generators `g`
  have : FiniteDimensional K V := Module.Finite.iff_fg.2 hfg
  have : FiniteDimensional K V' := Submodule.finiteDimensional_of_le hV'V
  have : Module.Free K V' := Module.Free.of_divisionRing K V'
  let b := Module.finBasis K V'
  have hbD : ∀ i, ((b i : V') : A) ∈ Dm J 1 := fun i => hVD (hV'V (b i).2)
  set g : Fin (Fintype.card σ + 1) → R := fun i =>
    if h : (i : ℕ) < finrank K V' then ((b ⟨i, h⟩ : V') : A).coeff 1 else 0 with hgdef
  have hg : ∀ i, g i ∈ J := fun i => by
    rw [hgdef]; dsimp only; split_ifs with h
    · obtain ⟨c, hc, hc'⟩ := mem_Dm.1 (hbD ⟨i, h⟩)
      rw [← hc', Polynomial.coeff_monomial, if_pos rfl]; exact hc
    · exact zero_mem _
  set G : Ideal R := Ideal.span (Set.range g) with hG
  have hbG : ∀ i, ((b i : V') : A) ∈ Dm G 1 := fun i => by
    obtain ⟨c, -, hc'⟩ := mem_Dm.1 (hbD i)
    refine mem_Dm.2 ⟨c, ?_, hc'⟩
    have hi : (i : ℕ) < finrank K V' := i.2
    have : g ⟨i, by omega⟩ = c := by
      rw [hgdef]; dsimp only; rw [dif_pos hi, ← hc', Polynomial.coeff_monomial, if_pos rfl]
    rw [← this]; exact Ideal.subset_span ⟨_, rfl⟩
  have hV'G : V' ≤ Dm G 1 := by
    intro x hx
    have h := congrArg (fun y : V' => (y : A)) (b.sum_repr ⟨x, hx⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [← h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hbG i)
  -- read off the coefficient of `X^(s+1)`
  set T : Submodule K A := Submodule.comap ((Polynomial.lcoeff R (s + 1)).restrictScalars K)
    ((G * J ^ s).restrictScalars K) with hT
  have hRT : V' * V ^ s ⊔ ⨆ j, ⨆ (_ : j ≤ s), V ^ j ≤ T := by
    refine sup_le ?_ (iSup_le fun j => iSup_le fun hj => ?_)
    · refine ((mul_le_mul' hV'G (Dm_pow J hVD s)).trans (Dm_mul _ _ _ _)).trans ?_
      intro p hp
      obtain ⟨c, hc, rfl⟩ := mem_Dm.1 hp
      show (Polynomial.monomial (1 + s) c).coeff (s + 1) ∈ G * J ^ s
      rwa [add_comm, Polynomial.coeff_monomial, if_pos rfl]
    · intro p hp
      show p.coeff (s + 1) ∈ G * J ^ s
      rw [coeff_of_Dm (Dm_pow J hVD j hp) (by omega)]; exact zero_mem _
  have hmon : ∀ n, ∀ x ∈ (F : Set R) ^ n, Polynomial.monomial n x ∈ V ^ n := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [pow_zero, Set.mem_one] at hx
      rw [hx, pow_zero, Polynomial.monomial_zero_one]
      exact Submodule.one_le.1 le_rfl
    | succ n ih =>
      intro x hx
      rw [pow_succ] at hx
      obtain ⟨a, ha, c, hc, rfl⟩ := Set.mem_mul.1 hx
      rw [← Polynomial.monomial_mul_monomial, pow_succ]
      exact Submodule.mul_mem_mul (ih a ha) (Submodule.subset_span ⟨c, hc, rfl⟩)
  have hstep : J ^ (s + 1) ≤ G * J ^ s := by
    rw [← hF]
    show Submodule.span R (F : Set R) ^ (s + 1) ≤ G * Submodule.span R (F : Set R) ^ s
    rw [Submodule.span_pow, Submodule.span_le]
    intro x hx
    have := hRT (hred (hmon _ x hx))
    have h2 : (Polynomial.monomial (s + 1) x).coeff (s + 1) ∈ G * J ^ s := this
    rw [Polynomial.coeff_monomial, if_pos rfl, ← hF] at h2
    exact h2
  refine ⟨g, s, hg, fun j => ?_⟩
  induction j with
  | zero => rw [add_zero, pow_zero, Ideal.one_eq_top]; exact le_top
  | succ j ih =>
    calc J ^ (s + (j + 1)) = J ^ (s + 1) * J ^ j := by rw [← pow_add]; ring_nf
      _ ≤ (G * J ^ s) * J ^ j := mul_le_mul' hstep le_rfl
      _ = G * J ^ (s + j) := by rw [mul_assoc, ← pow_add]
      _ ≤ G * G ^ j := mul_le_mul' le_rfl ih
      _ = G ^ (j + 1) := by rw [pow_succ']

end Red

/-- **The reduction lemma** (`NumberFieldFinrankCondition`), ours. -/
theorem reduction_own : NumberFieldFinrankCondition := fun _ _ _ _ _ J => reduction_aux J

end OwnAbc.Proj
