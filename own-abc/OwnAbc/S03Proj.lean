import Mathlib
import P.AbcPolynomialMethod.DerivativeIdealElimination.ArithmeticCondition

/-!
# The generic-projection lemma (Noether normalisation, in the form the elimination engine uses)

Status: **ours** (Mathlib + release *definitions*). `step3-math.md`, §6.

`K` infinite, `A` an `L`-algebra where any `t + 1` elements are algebraically dependent, `V ⊆ A` a
finite-dimensional `K`-subspace with `dim π(V) ≤ t`. Then a `K`-subspace `V' ≤ V` of dimension `≤ t` with
`π V' = π V` makes `1 + L V'` a *reduction* of `1 + L V`: `Ē^(s+1) ≤ (1 + L V') Ē^s`.

Shrink `V` one dimension at a time. Take `w ∈ V ∩ ker π`, a complement `C`, and `t` basis vectors `c_i` of `C`. An
algebraic relation `P(c, w) = 0` and a `K`-point `ζ` where its top homogeneous part and the last coordinate do not
vanish (combinatorial Nullstellensatz) give `w^d ∈ (1 + L V''') Ē^(d−1)` for `V''' = span(c_j − (ζ_j/ζ_last) w)`:
expand `c_i = x_i + ζ_i u`, `u = w/ζ_last`, monomial by monomial. Reductions compose.
-/

noncomputable section

namespace OwnAbc.Proj
open MvPolynomial Submodule

section Red
variable {L A : Type*} [Field L] [CommRing A] [Algebra L A]

/-- `W` is a reduction of `E`. -/
def IsRed (W E : Submodule L A) : Prop := ∃ s : ℕ, E ^ (s + 1) ≤ W * E ^ s

theorem pow_mono_of_one_le {E : Submodule L A} (h1 : 1 ≤ E) {m n : ℕ} (h : m ≤ n) : E ^ m ≤ E ^ n :=
  pow_le_pow_right' h1 h

theorem red_trans {W₂ W₁ E : Submodule L A} (h21 : W₂ ≤ W₁) (h1E : W₁ ≤ E) (hE : IsRed W₁ E)
    (h1 : IsRed W₂ W₁) : IsRed W₂ E := by
  obtain ⟨a, ha⟩ := hE
  obtain ⟨b, hb⟩ := h1
  have key : ∀ j, E ^ (a + j) ≤ W₁ ^ j * E ^ a := by
    intro j
    induction j with
    | zero => rw [add_zero, pow_zero, one_mul]
    | succ j ih =>
      calc E ^ (a + (j + 1)) = E ^ (a + 1) * E ^ j := by rw [← pow_add]; ring_nf
        _ ≤ (W₁ * E ^ a) * E ^ j := mul_le_mul' ha le_rfl
        _ = W₁ * E ^ (a + j) := by rw [mul_assoc, ← pow_add]
        _ ≤ W₁ * (W₁ ^ j * E ^ a) := mul_le_mul' le_rfl ih
        _ = W₁ ^ (j + 1) * E ^ a := by rw [← mul_assoc, pow_succ']
  refine ⟨a + b, ?_⟩
  calc E ^ (a + b + 1) = E ^ (a + (b + 1)) := by ring_nf
    _ ≤ W₁ ^ (b + 1) * E ^ a := key _
    _ ≤ (W₂ * W₁ ^ b) * E ^ a := mul_le_mul' hb le_rfl
    _ ≤ (W₂ * E ^ b) * E ^ a := mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' h1E b)) le_rfl
    _ = W₂ * E ^ (a + b) := by rw [mul_assoc, ← pow_add, add_comm b a]

theorem sup_pow_le (X Y : Submodule L A) (n : ℕ) : (X ⊔ Y) ^ (n + 1) ≤ X * (X ⊔ Y) ^ n ⊔ Y ^ (n + 1) := by
  induction n with
  | zero => rw [zero_add, pow_one, pow_zero, mul_one, pow_one]
  | succ n ih =>
    calc (X ⊔ Y) ^ (n + 1 + 1) = (X ⊔ Y) ^ (n + 1) * (X ⊔ Y) := pow_succ _ _
      _ ≤ (X * (X ⊔ Y) ^ n ⊔ Y ^ (n + 1)) * (X ⊔ Y) := mul_le_mul' ih le_rfl
      _ ≤ X * (X ⊔ Y) ^ (n + 1) ⊔ Y ^ (n + 1 + 1) := by
        rw [Submodule.sup_mul, Submodule.mul_sup, Submodule.mul_sup]
        refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
        · refine le_sup_of_le_left ?_
          rw [mul_assoc, pow_succ]
          exact mul_le_mul' le_rfl (mul_le_mul' le_rfl le_sup_left)
        · refine le_sup_of_le_left ?_
          rw [mul_assoc, pow_succ]
          exact mul_le_mul' le_rfl (mul_le_mul' le_rfl le_sup_right)
        · refine le_sup_of_le_left ?_
          rw [mul_comm]
          exact mul_le_mul' le_rfl (pow_le_pow_left' le_sup_right _)
        · exact le_sup_of_le_right (by rw [← pow_succ])

end Red

section Good
variable {L A : Type*} [Field L] [CommRing A] [Algebra L A]
variable (X' Eb : Submodule L A) (u : A)

/-- The remainder spaces: `R 0 = 0`, `R (n+1) = X' · Ē^n`. -/
def Rm : ℕ → Submodule L A
  | 0 => ⊥
  | n + 1 => X' * Eb ^ n

/-- `y` is a monomial of degree `n` in elements `x + ζ u`, up to its leading part `c u^n`. -/
def Good (n : ℕ) (c : L) (y : A) : Prop := y ∈ Eb ^ n ∧ y - c • u ^ n ∈ Rm X' Eb n

variable {X' Eb u}

theorem Rm_mul {m n : ℕ} {r y : A} (hr : r ∈ Rm X' Eb m) (hy : y ∈ Eb ^ n) : r * y ∈ Rm X' Eb (m + n) := by
  cases m with
  | zero =>
    have : r = 0 := (Submodule.mem_bot L).1 hr
    rw [this, zero_mul]; exact zero_mem _
  | succ k =>
    rw [show k + 1 + n = (k + n) + 1 by omega]
    show r * y ∈ X' * Eb ^ (k + n)
    have hr' : r ∈ X' * Eb ^ k := hr
    have h := Submodule.mul_mem_mul hr' hy
    rwa [mul_assoc, ← pow_add] at h

theorem good_one : Good X' Eb u 0 1 1 :=
  ⟨by rw [pow_zero]; exact Submodule.one_le.1 le_rfl, by
    rw [pow_zero, one_smul, sub_self]; exact zero_mem _⟩

theorem good_mul {m n : ℕ} {c c' : L} {y y' : A} (h : Good X' Eb u m c y) (h' : Good X' Eb u n c' y')
    (hu : u ∈ Eb) : Good X' Eb u (m + n) (c * c') (y * y') := by
  refine ⟨by rw [pow_add]; exact Submodule.mul_mem_mul h.1 h'.1, ?_⟩
  have e : y * y' - (c * c') • u ^ (m + n) = (y - c • u ^ m) * y' + c • ((y' - c' • u ^ n) * u ^ m) := by
    simp only [Algebra.smul_def, map_mul, pow_add]
    ring
  rw [e]
  refine add_mem (Rm_mul h.2 h'.1) (Submodule.smul_mem _ _ ?_)
  rw [add_comm m n]
  exact Rm_mul h'.2 (pow_mem_pow Eb hu m)

theorem good_pow {n : ℕ} {c : L} {y : A} (h : Good X' Eb u n c y) (hu : u ∈ Eb) (e : ℕ) :
    Good X' Eb u (n * e) (c ^ e) (y ^ e) := by
  induction e with
  | zero => rw [mul_zero, pow_zero, pow_zero]; exact good_one
  | succ e ih => rw [mul_add, mul_one, pow_succ, pow_succ]; exact good_mul ih h hu

theorem good_prod {ι : Type*} (s : Finset ι) (n : ι → ℕ) (c : ι → L) (y : ι → A)
    (h : ∀ i ∈ s, Good X' Eb u (n i) (c i) (y i)) (hu : u ∈ Eb) :
    Good X' Eb u (∑ i ∈ s, n i) (∏ i ∈ s, c i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, Finset.prod_empty]; exact good_one
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact good_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) hu

theorem good_gen {v : A} {ζ : L} (hv : v ∈ Eb) (hx : v - ζ • u ∈ X') : Good X' Eb u 1 ζ v :=
  ⟨by rwa [pow_one], by
    show v - ζ • u ^ 1 ∈ X' * Eb ^ 0
    rwa [pow_zero, mul_one, pow_one]⟩

theorem Rm_le {n d : ℕ} (h1 : 1 ≤ Eb) (h : n ≤ d + 1) : Rm X' Eb n ≤ X' * Eb ^ d := by
  cases n with
  | zero => exact bot_le
  | succ k => exact mul_le_mul' le_rfl (pow_mono_of_one_le h1 (by omega))

/-- **A relation gives a reduction step.** If `P(v) = 0` with `v_i = x_i + ζ_i u` (`x_i ∈ X'`) and the top
homogeneous part of `P` does not vanish at `ζ`, then `u^d ∈ (1 + X') Ē^(d−1)`. -/
theorem pow_mem_of_rel [Nontrivial A] {ι : Type*} [Fintype ι] (v : ι → A) (ζ : ι → L) (P : MvPolynomial ι L)
    (hP : P ≠ 0) (hPv : aeval v P = 0) (hlam : eval ζ (homogeneousComponent P.totalDegree P) ≠ 0)
    (h1 : 1 ≤ Eb) (hX : X' ≤ Eb) (hu : u ∈ Eb) (hv : ∀ i, v i ∈ Eb) (hx : ∀ i, v i - ζ i • u ∈ X') :
    ∃ s : ℕ, u ^ (s + 1) ∈ (1 ⊔ X') * Eb ^ s := by
  classical
  set d := P.totalDegree with hd
  -- `d ≥ 1`
  have hd1 : d ≠ 0 := by
    intro h0
    have hC := totalDegree_eq_zero_iff_eq_C.1 h0
    rw [hC, aeval_C] at hPv
    have hc : P.coeff 0 ≠ 0 := fun hc => hP (by rw [hC, hc, C_0])
    exact hc ((algebraMap L A).injective (by rw [hPv, map_zero]))
  obtain ⟨s, hs⟩ : ∃ s, d = s + 1 := ⟨d - 1, by omega⟩
  refine ⟨s, ?_⟩
  set T := (1 ⊔ X') * Eb ^ s with hT
  have hET : Eb ^ s ≤ T := by
    calc Eb ^ s = 1 * Eb ^ s := (one_mul _).symm
      _ ≤ T := mul_le_mul' le_sup_left le_rfl
  have hXT : X' * Eb ^ s ≤ T := mul_le_mul' le_sup_right le_rfl
  -- monomials
  have hmono : ∀ α : ι →₀ ℕ, Good X' Eb u (α.degree) (∏ i ∈ α.support, ζ i ^ α i) (∏ i ∈ α.support, v i ^ α i) := by
    intro α
    have := good_prod α.support (fun i => 1 * α i) (fun i => ζ i ^ α i) (fun i => v i ^ α i)
      (fun i _ => good_pow (good_gen (hv i) (hx i)) hu (α i)) hu
    simp only [one_mul] at this
    exact this
  -- the expansion of `P(v)`
  have hexp : aeval v P = ∑ α ∈ P.support, P.coeff α • ∏ i ∈ α.support, v i ^ α i := by
    rw [aeval_def, eval₂_eq]
    exact Finset.sum_congr rfl fun α _ => by rw [Algebra.smul_def]
  have hlameq : eval ζ (homogeneousComponent d P) =
      ∑ α ∈ P.support, if α.degree = d then P.coeff α * ∏ i ∈ α.support, ζ i ^ α i else 0 := by
    rw [homogeneousComponent_apply, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · rw [eval_monomial, Finsupp.prod]
    · rfl
  have hdeg : ∀ α ∈ P.support, α.degree ≤ d := fun α hα => by
    rw [hd, totalDegree]
    exact Finset.le_sup (f := fun s : ι →₀ ℕ => s.sum fun _ e => e) hα
  -- `P(v) = λ u^d + (low powers of u) + (remainders)`
  have hsplit : eval ζ (homogeneousComponent d P) • u ^ d =
      aeval v P - ∑ α ∈ P.support, P.coeff α • ((∏ i ∈ α.support, v i ^ α i) -
        (∏ i ∈ α.support, ζ i ^ α i) • u ^ α.degree) -
      ∑ α ∈ P.support, (if α.degree = d then 0 else
        (P.coeff α * ∏ i ∈ α.support, ζ i ^ α i) • u ^ α.degree) := by
    rw [hexp, hlameq, Finset.sum_smul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs with h
    · rw [h, smul_sub, mul_smul]; abel
    · rw [smul_sub, mul_smul, zero_smul]; abel
  have hmem : eval ζ (homogeneousComponent d P) • u ^ d ∈ T := by
    rw [hsplit, hPv, zero_sub]
    refine sub_mem (neg_mem (Submodule.sum_mem _ fun α hα => Submodule.smul_mem _ _ ?_))
      (Submodule.sum_mem _ fun α hα => ?_)
    · exact hXT (Rm_le h1 (by rw [← hs]; exact hdeg α hα) (hmono α).2)
    · split_ifs with h
      · exact zero_mem _
      · refine Submodule.smul_mem _ _ (hET (pow_mono_of_one_le h1 ?_ (pow_mem_pow Eb hu _)))
        have := hdeg α hα; omega
  have := Submodule.smul_mem T (eval ζ (homogeneousComponent d P))⁻¹ hmem
  rwa [← mul_smul, inv_mul_cancel₀ hlam, one_smul, hs] at this

end Good

section Shrink
open Module
variable {K L A Y : Type} [Field K] [Infinite K] [Field L] [Algebra K L] [CommRing A] [Nontrivial A] [Algebra L A]
  [Algebra K A] [IsScalarTower K L A] [AddCommGroup Y] [Module K Y]

/-- `1 + L·V`. -/
abbrev bar (L : Type) [Field L] [Algebra L A] [Algebra K A] (V : Submodule K A) : Submodule L A :=
  1 ⊔ Submodule.span L (V : Set A)

omit [Nontrivial A] [Algebra L A] [Algebra K A] [IsScalarTower K L A] in
/-- **A `K`-point where a nonzero polynomial over `L` does not vanish** (combinatorial Nullstellensatz). -/
theorem exists_point {ι : Type} [Fintype ι] (Q : MvPolynomial ι L) (hQ : Q ≠ 0) :
    ∃ k : ι → K, eval (fun i => algebraMap K L (k i)) Q ≠ 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  apply hQ
  choose S hS using fun i => Infinite.exists_subset_card_eq K (Q.degreeOf i + 1)
  refine eq_zero_of_eval_zero_at_prod_finset Q
    (fun i => (S i).map ⟨algebraMap K L, (algebraMap K L).injective⟩) (fun i => by simp [hS i]) ?_
  intro x hx
  choose k hk using fun i => Finset.mem_map.1 (hx i)
  have : x = fun i => algebraMap K L (k i) := funext fun i => (hk i).2.symm
  rw [this]; exact hcon k

omit [Infinite K] [Nontrivial A] in
theorem smul_algebraMap_inv (a b : K) (w : A) :
    algebraMap K L a • (algebraMap K L b)⁻¹ • w = (a * b⁻¹) • w := by
  rw [← map_inv₀, algebraMap_smul, algebraMap_smul, smul_smul]

/-- **Shrink by one dimension.** -/
theorem shrink (t : ℕ) (π : A →ₗ[K] Y) (hdep : Arithmetic.WittCoordinateVanishing.InrInlCarrier L A t)
    (V : Submodule K A) [FiniteDimensional K V] (hπ : finrank K (V.map π) ≤ t) (hV : t < finrank K V) :
    ∃ V' : Submodule K A, V' ≤ V ∧ finrank K V' < finrank K V ∧ V'.map π = V.map π ∧
      IsRed (bar L V') (bar L V) := by
  classical
  -- a nonzero `w ∈ V` with `π w = 0`
  set f := π.domRestrict V with hf
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  have hrange : LinearMap.range f = V.map π := LinearMap.range_domRestrict V π
  rw [hrange] at hrank
  obtain ⟨w0, hw0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := K) (M := LinearMap.ker f)).1 (by omega)
  set w1 : V := (w0 : V) with hw1
  have hw1ne : w1 ≠ 0 := fun h => hw0 (Subtype.ext h)
  have hπw : π (w1 : A) = 0 := by
    have := LinearMap.mem_ker.1 w0.2
    exact this
  set w : A := (w1 : A) with hw
  have hwV : w ∈ V := w1.2
  -- a complement `C'` of `K w` in `V`, with a basis `b`
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (K ∙ w1)
  have hdim := Submodule.finrank_add_eq_of_isCompl hC'
  rw [finrank_span_singleton hw1ne] at hdim
  set n' := finrank K C' with hn'
  have htn : t ≤ n' := by omega
  haveI : Module.Free K C' := Module.Free.of_divisionRing K C'
  haveI : FiniteDimensional K C' := inferInstance
  let b : Module.Basis (Fin n') K C' := Module.finBasis K C'
  set e : Fin n' → A := fun j => ((b j : V) : A) with he
  have heV : ∀ j, e j ∈ V := fun j => (b j : V).2
  -- the relation
  set v : Fin (t + 1) → A := fun i => if h : (i : ℕ) < t then e ⟨i, by omega⟩ else w with hv
  have hnot := hdep v
  rw [algebraicIndependent_iff] at hnot
  push_neg at hnot
  obtain ⟨P, hPv, hP⟩ := hnot
  -- the top homogeneous part is nonzero
  have hcomp : homogeneousComponent P.totalDegree P ≠ 0 := by
    obtain ⟨α, hα, hαd⟩ := Finset.exists_mem_eq_sup P.support
      (Finset.nonempty_iff_ne_empty.2 fun h => hP (support_eq_empty.1 h)) (fun s => s.sum fun _ e => e)
    intro h0
    have := congrArg (fun F : MvPolynomial (Fin (t + 1)) L => F.coeff α) h0
    rw [coeff_homogeneousComponent, if_pos (by rw [totalDegree, hαd]; rfl), MvPolynomial.coeff_zero] at this
    exact (mem_support_iff.1 hα) this
  obtain ⟨k, hk⟩ := exists_point (K := K) _ (mul_ne_zero hcomp (X_ne_zero (Fin.last t)))
  rw [eval_mul, eval_X] at hk
  have hlam := left_ne_zero_of_mul hk
  have hlast := right_ne_zero_of_mul hk
  have hklast : k (Fin.last t) ≠ 0 := fun h => hlast (by rw [h, map_zero])
  set ζ : Fin (t + 1) → L := fun i => algebraMap K L (k i) with hζ
  set u : A := (ζ (Fin.last t))⁻¹ • w with hu
  -- the smaller space
  set ξ : Fin n' → K := fun j => if h : (j : ℕ) < t then k ⟨j, by omega⟩ * (k (Fin.last t))⁻¹ else 0 with hξ
  set V' : Submodule K A := Submodule.span K (Set.range fun j => e j - ξ j • w) with hV'
  have hV'V : V' ≤ V := Submodule.span_le.2 (by
    rintro _ ⟨j, rfl⟩; exact sub_mem (heV j) (Submodule.smul_mem _ _ hwV))
  have hVsup : V ≤ V' ⊔ (K ∙ w) := by
    intro x hx
    have hx' : (⟨x, hx⟩ : V) ∈ (K ∙ w1) ⊔ C' := by rw [hC'.sup_eq_top]; trivial
    obtain ⟨z, hz, y, hy, hzy⟩ := Submodule.mem_sup.1 hx'
    have hxA : x = (z : A) + ((⟨y, hy⟩ : C') : V) := by rw [← Submodule.coe_add, hzy]
    rw [hxA]
    refine add_mem ?_ ?_
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨a, rfl⟩)
    · rw [← b.sum_repr ⟨y, hy⟩]
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      have : ((b j : V) : A) = (e j - ξ j • w) + ξ j • w := by rw [he]; abel
      rw [this]
      exact add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)))
  refine ⟨V', hV'V, ?_, ?_, ?_⟩
  · -- dimension
    have := finrank_range_le_card (R := K) (fun j => e j - ξ j • w)
    rw [Fintype.card_fin] at this
    exact lt_of_le_of_lt this (by omega)
  · -- projection
    refine le_antisymm (Submodule.map_mono hV'V) ?_
    refine (Submodule.map_mono hVsup).trans ?_
    rw [Submodule.map_sup, Submodule.map_span, Submodule.map_span, Set.image_singleton, hπw, Submodule.span_singleton_eq_bot.2 rfl,
      sup_bot_eq]
  · -- the reduction
    set Eb := bar L V with hEb
    set X' := Submodule.span L (V' : Set A) with hX'
    have h1 : 1 ≤ Eb := le_sup_left
    have hX : X' ≤ Eb := le_sup_of_le_right (Submodule.span_mono hV'V)
    have hVL : ∀ x ∈ V, x ∈ Eb := fun x hx => Submodule.mem_sup_right (Submodule.subset_span hx)
    have hζl : ζ (Fin.last t) ≠ 0 := hlast
    have hwu : w = ζ (Fin.last t) • u := by rw [hu, smul_smul, mul_inv_cancel₀ hζl, one_smul]
    have huE : u ∈ Eb := Submodule.smul_mem _ _ (hVL w hwV)
    have hvE : ∀ i, v i ∈ Eb := fun i => by
      rw [hv]; dsimp only; split_ifs
      · exact hVL _ (heV _)
      · exact hVL w hwV
    have hxX : ∀ i, v i - ζ i • u ∈ X' := by
      intro i
      rw [hv]; dsimp only
      split_ifs with h
      · have : ζ i • u = ξ ⟨i, by omega⟩ • w := by
          rw [hu, hζ, hξ]; dsimp only; rw [dif_pos h, smul_algebraMap_inv]
        rw [this]
        exact Submodule.subset_span (Submodule.subset_span ⟨⟨i, by omega⟩, rfl⟩)
      · have hi : i = Fin.last t := Fin.ext (by have := i.2; simp; omega)
        rw [hi, ← hwu, sub_self]; exact zero_mem _
    obtain ⟨s, hs⟩ := pow_mem_of_rel v ζ P hP hPv hlam h1 hX huE hvE hxX
    refine ⟨s, ?_⟩
    have hEle : Eb ≤ (1 ⊔ X') ⊔ Submodule.span L {u} := by
      refine sup_le (le_sup_of_le_left le_sup_left) (Submodule.span_le.2 fun x hx => ?_)
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hVsup hx)
      refine add_mem (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span hy)))
        (Submodule.mem_sup_right ?_)
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
      rw [hwu]
      exact Submodule.smul_of_tower_mem _ a (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))
    have hle : (1 ⊔ X') ⊔ Submodule.span L {u} ≤ Eb :=
      sup_le (sup_le h1 hX) (Submodule.span_le.2 (Set.singleton_subset_iff.2 huE))
    calc Eb ^ (s + 1) ≤ ((1 ⊔ X') ⊔ Submodule.span L {u}) ^ (s + 1) := pow_le_pow_left' hEle _
      _ ≤ (1 ⊔ X') * ((1 ⊔ X') ⊔ Submodule.span L {u}) ^ s ⊔ Submodule.span L {u} ^ (s + 1) := sup_pow_le _ _ _
      _ ≤ (1 ⊔ X') * Eb ^ s := by
        refine sup_le (mul_le_mul' le_rfl (pow_le_pow_left' hle _)) ?_
        rw [Submodule.span_pow, Set.singleton_pow, Submodule.span_le, Set.singleton_subset_iff]
        exact hs

end Shrink

section Main
open Module

theorem one_sup_pow_le {L A : Type*} [Field L] [CommRing A] [Algebra L A] (E : Submodule L A) (n : ℕ) :
    (1 ⊔ E) ^ n ≤ ⨆ j, ⨆ (_ : j ≤ n), E ^ j := by
  induction n with
  | zero => rw [pow_zero]; exact le_iSup₂_of_le 0 le_rfl (by rw [pow_zero])
  | succ n ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.iSup_mul]
    refine iSup_le fun j => ?_
    rw [Submodule.iSup_mul]
    refine iSup_le fun hj => ?_
    rw [Submodule.mul_sup, mul_one]
    refine sup_le (le_iSup₂_of_le j (by omega) le_rfl) (le_iSup₂_of_le (j + 1) (by omega) (by rw [pow_succ]))

/-- From `Ē^(s+1) ≤ (1 + E') Ē^s` back to the release's form. -/
theorem release_form {L A : Type*} [Field L] [CommRing A] [Algebra L A] {E E' : Submodule L A} (hE' : E' ≤ E)
    {s : ℕ} (h : (1 ⊔ E) ^ (s + 1) ≤ (1 ⊔ E') * (1 ⊔ E) ^ s) :
    E ^ (s + 1) ≤ E' * E ^ s ⊔ ⨆ j, ⨆ (_ : j ≤ s), E ^ j := by
  refine (pow_le_pow_left' le_sup_right _).trans (h.trans ?_)
  rw [Submodule.sup_mul, one_mul]
  refine sup_le (le_sup_of_le_right (one_sup_pow_le E s)) ?_
  refine (mul_le_mul' le_rfl (one_sup_pow_le E s)).trans ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun j => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun hj => ?_
  rcases Nat.lt_or_ge j s with hjs | hjs
  · refine le_sup_of_le_right (le_iSup₂_of_le (j + 1) (by omega) ?_)
    rw [pow_succ']; exact mul_le_mul' hE' le_rfl
  · rw [show j = s by omega]; exact le_sup_left

/-- **The generic-projection lemma** (`FamAlgebraicIndependentCondition`), ours. -/
theorem proj_own : Arithmetic.WittCoordinateVanishing.FamAlgebraicIndependentCondition := by
  intro K L A Y _ _ _ _ _ _ _ _ _ _ _ t V π hdep hfg hπ
  haveI : FiniteDimensional K V := Module.Finite.iff_fg.2 hfg
  suffices H : ∀ n (W : Submodule K A), finrank K W = n → W ≤ V → W.map π = V.map π →
      IsRed (bar L W) (bar L V) →
      ∃ (V' : Submodule K A) (s : ℕ), V' ≤ V ∧ finrank K V' ≤ t ∧ V'.map π = V.map π ∧
        Submodule.span L (V : Set A) ^ (s + 1) ≤
          Submodule.span L (V' : Set A) * Submodule.span L (V : Set A) ^ s ⊔
            ⨆ j ≤ s, Submodule.span L (V : Set A) ^ j by
    exact H _ V rfl le_rfl rfl ⟨0, by rw [zero_add, pow_one, pow_zero, mul_one]⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W hn hWV hWπ hred
    haveI : FiniteDimensional K W := Submodule.finiteDimensional_of_le hWV
    by_cases hW : finrank K W ≤ t
    · obtain ⟨s, hs⟩ := hred
      exact ⟨W, s, hWV, hW, hWπ, release_form (Submodule.span_mono hWV) hs⟩
    · obtain ⟨W', hW'W, hdim, hW'π, hred'⟩ := shrink t π hdep W (by rw [hWπ]; exact hπ) (by omega)
      have hle : bar L W' ≤ bar L W := sup_le_sup_left (Submodule.span_mono hW'W) _
      have hle' : bar L W ≤ bar L V := sup_le_sup_left (Submodule.span_mono hWV) _
      exact ih _ (by omega) W' rfl (hW'W.trans hWV) (hW'π.trans hWπ) (red_trans hle hle' hred hred')

end Main

end OwnAbc.Proj
