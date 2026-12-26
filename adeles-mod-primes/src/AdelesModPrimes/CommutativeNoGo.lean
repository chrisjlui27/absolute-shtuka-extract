import Mathlib

/-!
# Commutative no-go: the information layer is not a function on the quotient

Finite model of §5 of `adelic-continuum-memo.md`.

* `FinProb Ω` : a finite probability space (weights summing to 1).
* A *commutative layer* with constant `c`, valued in a real inner product space `V`
  (`V = ℝ` is the scalar case), assigns to each variable `X : Ω → α` a function
  `φ X : α → V`, giving `f_X = φ X ∘ X`, subject to
  - (H1) `indep_zero`  : independent `X, Y` have `E⟪f_X, f_Y⟫ = 0`;
  - (H2a) `relabel`    : `φ (σ ∘ X) ∘ σ = φ X` (renaming values changes nothing);
  - (H2b) `auto`       : `φ (X ∘ τ) = φ X` for measure-preserving `τ : Ω ≃ Ω`
                          (the layer sees only the measure algebra);
  - (H3) `norm_eq`     : `E‖f_X‖² = c · H(X)`.

Main results
* `no_go_copy` : if Ω carries a fair coin `X` whose swap is realised by a
  measure-preserving map and an independent copy `X ∘ τ₂`, then `c = 0`
  (any `V`, vector-valued included).
* `no_go_scalar_two` : scalar case, two independent symmetric variables suffice
  (no copy needed).
* `zmod4_no_go` : instance `Ω = ℤ/4` (finite level of `Ẑ ⊂ 𝔸/ℚ`, uniform),
  coin = last binary digit, swap = translation by 1, copy = digit swap.
* `zmod6_no_go` : instance `Ω = ℤ/6`, scalar, coin `n mod 2` and trit `n mod 3`
  (CRT), both symmetric under translation by 1.
* `zmod4_no_go_translation`, `zmod6_no_go_translation` : only invariance under
  translations by `ℤ/m ⊂ ℚ/ℤ ⊂ 𝔸/ℚ` is assumed (not all measure-preserving maps).
* `escape_twisted` : if relabelling acts by a sign (`φ (¬X) (¬a) = -φ X a`) instead of
  trivially, the centred indicator `λ(p)(1_X - p)` satisfies (H1), (H2b), (H3) for every
  `c ≥ 0`, scalar, on any finite Ω. (It violates the full `s ≤ c·I` on dependent pairs:
  checked numerically, `escape_check.py`.)
-/

open Finset

namespace AdelesModPrimes.CommutativeNoGo

/-- A finite probability space. -/
structure FinProb (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ w ω
  sum_one : ∑ ω, w ω = 1

variable {Ω : Type*} [Fintype Ω]

namespace FinProb

variable (P : FinProb Ω)

/-- `P(X = a)`. -/
noncomputable def law {α : Type*} [DecidableEq α] (X : Ω → α) (a : α) : ℝ :=
  ∑ ω, if X ω = a then P.w ω else 0

/-- Independence of two finite variables. -/
def Indep {α β : Type*} [DecidableEq α] [DecidableEq β] (X : Ω → α) (Y : Ω → β) : Prop :=
  ∀ a b, (∑ ω, if X ω = a ∧ Y ω = b then P.w ω else 0) = P.law X a * P.law Y b

/-- Shannon entropy (natural log). -/
noncomputable def entropy {α : Type*} [Fintype α] [DecidableEq α] (X : Ω → α) : ℝ :=
  ∑ a, Real.negMulLog (P.law X a)

/-- `τ` preserves the weights. -/
def Preserves (τ : Equiv.Perm Ω) : Prop := ∀ ω, P.w (τ ω) = P.w ω

/-- Uniform probability on a nonempty finite type. -/
noncomputable def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : FinProb Ω where
  w _ := 1 / (Fintype.card Ω : ℝ)
  nonneg _ := by positivity
  sum_one := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

lemma uniform_preserves [Nonempty Ω] (τ : Equiv.Perm Ω) : (uniform Ω).Preserves τ :=
  fun _ => rfl

end FinProb

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A functional layer without the measure-algebra invariance (H2b): (H1), (H2a), (H3). -/
structure BaseLayer (P : FinProb Ω) (α : Type*) [Fintype α] [DecidableEq α]
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (c : ℝ) where
  φ : (Ω → α) → α → V
  indep_zero : ∀ X Y : Ω → α, P.Indep X Y →
    ∑ ω, P.w ω * inner ℝ (φ X (X ω)) (φ Y (Y ω)) = 0
  relabel : ∀ (X : Ω → α) (σ : Equiv.Perm α) (a : α), φ (σ ∘ X) (σ a) = φ X a
  norm_eq : ∀ X : Ω → α, ∑ ω, P.w ω * ‖φ X (X ω)‖ ^ 2 = c * P.entropy X

/-- A commutative (functional) information layer with constant `c`, values in `V`:
(H1), (H2a), (H3) plus (H2b) invariance under all measure-preserving maps of Ω. -/
structure CommLayer (P : FinProb Ω) (α : Type*) [Fintype α] [DecidableEq α]
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (c : ℝ)
    extends BaseLayer P α V c where
  auto : ∀ (X : Ω → α) (τ : Equiv.Perm Ω), P.Preserves τ → φ (X ∘ τ) = φ X

section general

variable {P : FinProb Ω} {α : Type*} [Fintype α] [DecidableEq α] {c : ℝ}

/-- Symmetry: a value permutation realised by a map `τ` of Ω under which the layer is
invariant fixes `φ X`. -/
lemma BaseLayer.sym (L : BaseLayer P α V c) (X : Ω → α) (σ : Equiv.Perm α)
    (τ : Equiv.Perm Ω) (hτ : L.φ (X ∘ τ) = L.φ X) (h : σ ∘ X = X ∘ τ) (a : α) :
    L.φ X (σ a) = L.φ X a := by
  have := L.relabel X σ a
  rwa [h, hτ] at this

lemma CommLayer.sym (L : CommLayer P α V c) (X : Ω → α) (σ : Equiv.Perm α)
    (τ : Equiv.Perm Ω) (hτ : P.Preserves τ) (h : σ ∘ X = X ∘ τ) (a : α) :
    L.φ X (σ a) = L.φ X a :=
  L.toBaseLayer.sym X σ τ (L.auto X τ hτ) h a

/-- Pairing of two variables whose layer functions are constant. -/
lemma BaseLayer.inner_const (L : BaseLayer P α V c) (X Y : Ω → α) (v u : V)
    (hX : ∀ ω, L.φ X (X ω) = v) (hY : ∀ ω, L.φ Y (Y ω) = u) (hind : P.Indep X Y) :
    inner ℝ v u = 0 := by
  have h := L.indep_zero X Y hind
  simp only [hX, hY, ← Finset.sum_mul, P.sum_one, one_mul] at h
  exact h

/-- Norm of a constant layer function. -/
lemma BaseLayer.norm_const (L : BaseLayer P α V c) (X : Ω → α) (v : V)
    (hX : ∀ ω, L.φ X (X ω) = v) : ‖v‖ ^ 2 = c * P.entropy X := by
  have h := L.norm_eq X
  simp only [hX, ← Finset.sum_mul, P.sum_one, one_mul] at h
  exact h

/-- Reindexing a law by a measure-preserving map. -/
lemma law_comp {β : Type*} [DecidableEq β] (P : FinProb Ω) (Y : Ω → β) (τ : Equiv.Perm Ω)
    (hτ : P.Preserves τ) (b : β) : P.law (Y ∘ τ) b = P.law Y b := by
  unfold FinProb.law
  rw [← Equiv.sum_comp τ (fun ω => if Y ω = b then P.w ω else 0)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp [hτ ω]

/-- A fair coin has entropy `log 2`. -/
lemma entropy_bool_half (P : FinProb Ω) (X : Ω → Bool) (h1 : P.law X true = 1 / 2)
    (h0 : P.law X false = 1 / 2) : P.entropy X = Real.log 2 := by
  unfold FinProb.entropy
  rw [Fintype.sum_bool, h1, h0]
  unfold Real.negMulLog
  rw [one_div, Real.log_inv]
  ring

lemma law_true_add_false (P : FinProb Ω) (X : Ω → Bool) :
    P.law X true + P.law X false = 1 := by
  unfold FinProb.law
  rw [← Finset.sum_add_distrib, ← P.sum_one]
  refine Finset.sum_congr rfl fun ω _ => ?_
  cases X ω <;> simp

/-- **No-go (any `V`).** A fair coin `X` whose swap is realised by a measure-preserving
`τ₁`, together with an independent copy `X ∘ τ₂` (`τ₂` measure-preserving), forces `c = 0`. -/
theorem no_go_copy_base (L : BaseLayer P Bool V c) (X : Ω → Bool)
    (τ₁ : Equiv.Perm Ω) (h₁ : P.Preserves τ₁) (hswap : ∀ ω, X (τ₁ ω) = !X ω)
    (h₁' : L.φ (X ∘ τ₁) = L.φ X)
    (τ₂ : Equiv.Perm Ω) (h₂' : L.φ (X ∘ τ₂) = L.φ X) (hind : P.Indep X (X ∘ τ₂)) :
    c = 0 := by
  -- step 1: φ X is constant
  have hσ : (Equiv.swap false true) ∘ X = X ∘ τ₁ := by
    funext ω; cases h : X ω <;> simp [h, hswap ω]
  have hft : L.φ X true = L.φ X false := by
    have := L.sym X (Equiv.swap false true) τ₁ h₁' hσ false
    simpa using this
  set v := L.φ X true
  have hX : ∀ ω, L.φ X (X ω) = v := by
    intro ω; cases X ω
    · exact hft.symm
    · rfl
  have hY : ∀ ω, L.φ (X ∘ τ₂) ((X ∘ τ₂) ω) = v := by
    intro ω; rw [h₂']; exact hX _
  -- step 2: the independent copy kills v
  have hvv := L.inner_const X (X ∘ τ₂) v v hX hY hind
  have hv : v = 0 := by simpa using hvv
  -- step 3: norm
  have hn := L.norm_const X v hX
  rw [hv, norm_zero] at hn
  have hlaw : P.law X true = P.law X false := by
    have := law_comp P X τ₁ h₁ true
    rw [← this]; unfold FinProb.law
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp [hswap ω]
  have hsum := law_true_add_false P X
  have h1 : P.law X true = 1 / 2 := by linarith
  have h0 : P.law X false = 1 / 2 := by linarith
  rw [entropy_bool_half P X h1 h0] at hn
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith [hn, hlog]

/-- **No-go (any `V`)** for full commutative layers. -/
theorem no_go_copy (L : CommLayer P Bool V c) (X : Ω → Bool)
    (τ₁ : Equiv.Perm Ω) (h₁ : P.Preserves τ₁) (hswap : ∀ ω, X (τ₁ ω) = !X ω)
    (τ₂ : Equiv.Perm Ω) (h₂ : P.Preserves τ₂) (hind : P.Indep X (X ∘ τ₂)) : c = 0 :=
  no_go_copy_base L.toBaseLayer X τ₁ h₁ hswap (L.auto X τ₁ h₁) τ₂ (L.auto X τ₂ h₂) hind

/-- **No-go, scalar, two different symmetric variables.** If `f_X ≡ v` and `f_Y ≡ u`
(e.g. by `sym`), `X ⊥ Y` and both have positive entropy, then `c = 0`. -/
theorem no_go_scalar_two (L : BaseLayer P α ℝ c) (X Y : Ω → α) (v u : ℝ)
    (hX : ∀ ω, L.φ X (X ω) = v) (hY : ∀ ω, L.φ Y (Y ω) = u) (hind : P.Indep X Y)
    (hHX : 0 < P.entropy X) (hHY : 0 < P.entropy Y) : c = 0 := by
  have hvu := L.inner_const X Y v u hX hY hind
  have hnX := L.norm_const X v hX
  have hnY := L.norm_const Y u hY
  simp only [real_inner_eq_re_inner, RCLike.re_to_real, Real.norm_eq_abs, sq_abs] at hvu hnX hnY
  have : v * u = 0 := by simpa [mul_comm] using hvu
  rcases mul_eq_zero.mp this with h | h
  · rw [h] at hnX
    have : c * P.entropy X = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact h'
    · linarith
  · rw [h] at hnY
    have : c * P.entropy Y = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact h'
    · linarith

end general

/-! ## Instance: ℤ/4, the finite level of Ẑ, with binary digits. -/

section zmod4

lemma sum_zmod4 (f : ZMod 4 → ℝ) : ∑ ω, f ω = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f

/-- last binary digit of `n ∈ ℤ/4` -/
def digit0 (n : ZMod 4) : Bool := decide (n.val % 2 = 1)

/-- digit swap `1 ↔ 2` (measure-preserving, not a group map) -/
def digitSwap : Equiv.Perm (ZMod 4) := Equiv.swap 1 2

lemma digit0_add_one : ∀ n : ZMod 4, digit0 (Equiv.addRight (1 : ZMod 4) n) = !digit0 n := by
  decide

lemma digits_indep : (FinProb.uniform (ZMod 4)).Indep digit0 (digit0 ∘ digitSwap) := by
  intro a b
  have e0 : digit0 0 = false := by decide
  have e1 : digit0 1 = true := by decide
  have e2 : digit0 2 = false := by decide
  have e3 : digit0 3 = true := by decide
  have s0 : digitSwap 0 = 0 := by decide
  have s1 : digitSwap 1 = 2 := by decide
  have s2 : digitSwap 2 = 1 := by decide
  have s3 : digitSwap 3 = 3 := by decide
  simp only [FinProb.law, FinProb.uniform, ZMod.card, sum_zmod4, Function.comp,
    e0, e1, e2, e3, s0, s1, s2, s3]
  cases a <;> cases b <;> norm_num

/-- **ℤ/4 no-go**: no commutative layer (any `V`) with `c ≠ 0` on Bool variables of
uniform ℤ/4. Swap realised by translation by `1 ∈ ℚ/ℤ`, copy by the digit swap. -/
theorem zmod4_no_go {c : ℝ} (L : CommLayer (FinProb.uniform (ZMod 4)) Bool V c) : c = 0 :=
  no_go_copy L digit0 (Equiv.addRight 1) (FinProb.uniform_preserves _) digit0_add_one
    digitSwap (FinProb.uniform_preserves _) digits_indep

/-- second binary digit of `n ∈ ℤ/4` -/
def digit1 (n : ZMod 4) : Bool := decide (2 ≤ n.val)

lemma digit1_add_two : ∀ n : ZMod 4, digit1 (Equiv.addRight (2 : ZMod 4) n) = !digit1 n := by
  decide

lemma digit1_translate_indep :
    (FinProb.uniform (ZMod 4)).Indep digit1 (digit1 ∘ Equiv.addRight 1) := by
  intro a b
  have e0 : digit1 0 = false := by decide
  have e1 : digit1 1 = false := by decide
  have e2 : digit1 2 = true := by decide
  have e3 : digit1 3 = true := by decide
  have s0 : Equiv.addRight (1 : ZMod 4) 0 = 1 := by decide
  have s1 : Equiv.addRight (1 : ZMod 4) 1 = 2 := by decide
  have s2 : Equiv.addRight (1 : ZMod 4) 2 = 3 := by decide
  have s3 : Equiv.addRight (1 : ZMod 4) 3 = 0 := by decide
  simp only [FinProb.law, FinProb.uniform, ZMod.card, sum_zmod4, Function.comp,
    e0, e1, e2, e3, s0, s1, s2, s3]
  cases a <;> cases b <;> norm_num

/-- **ℤ/4 no-go, translations only, any `V`**: the second digit `X` is swapped by
translation by `2` and has an independent translate `X(· + 1)`. A layer (any inner product
space of values) invariant under translations by `ℤ/4 ⊂ ℚ/ℤ` alone has `c = 0`. -/
theorem zmod4_no_go_translation {c : ℝ} (L : BaseLayer (FinProb.uniform (ZMod 4)) Bool V c)
    (htr : ∀ (X : ZMod 4 → Bool) (k : ZMod 4), L.φ (X ∘ Equiv.addRight k) = L.φ X) :
    c = 0 :=
  no_go_copy_base L digit1 (Equiv.addRight 2) (FinProb.uniform_preserves _) digit1_add_two
    (htr _ _) (Equiv.addRight 1) (htr _ _) digit1_translate_indep

end zmod4

/-! ## Instance: ℤ/6 via CRT, scalar, coin and trit. -/

section zmod6

lemma sum_zmod6 (f : ZMod 6 → ℝ) : ∑ ω, f ω = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 :=
  Fin.sum_univ_six f

/-- `n mod 2` inside ℤ/6 -/
def mod2 (n : ZMod 6) : ZMod 6 := (n.val % 2 : ℕ)
/-- `n mod 3` inside ℤ/6 -/
def mod3 (n : ZMod 6) : ZMod 6 := (n.val % 3 : ℕ)

lemma mod2_vals : mod2 0 = 0 ∧ mod2 1 = 1 ∧ mod2 2 = 0 ∧ mod2 3 = 1 ∧ mod2 4 = 0 ∧
    mod2 5 = 1 := by decide
lemma mod3_vals : mod3 0 = 0 ∧ mod3 1 = 1 ∧ mod3 2 = 2 ∧ mod3 3 = 0 ∧ mod3 4 = 1 ∧
    mod3 5 = 2 := by decide
lemma zmod6_cases (a : ZMod 6) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by
  revert a; decide

/-- 3-cycle `0 → 1 → 2 → 0` on ℤ/6 -/
def cyc3 : Equiv.Perm (ZMod 6) := Equiv.swap 0 2 * Equiv.swap 0 1

lemma mod2_shift : (Equiv.swap (0 : ZMod 6) 1) ∘ mod2 = mod2 ∘ Equiv.addRight 1 := by
  funext n; revert n; decide

lemma mod3_shift : cyc3 ∘ mod3 = mod3 ∘ Equiv.addRight 1 := by
  funext n; revert n; decide

lemma mod23_indep : (FinProb.uniform (ZMod 6)).Indep mod2 mod3 := by
  intro a b
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := mod2_vals
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := mod3_vals
  simp only [FinProb.law, FinProb.uniform, ZMod.card, sum_zmod6,
    a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5]
  rcases zmod6_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases zmod6_cases b with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp (config := {decide := true}) <;> norm_num

lemma entropy_mod2 : (FinProb.uniform (ZMod 6)).entropy mod2 = Real.log 2 := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := mod2_vals
  simp only [FinProb.entropy, FinProb.law, FinProb.uniform, ZMod.card, sum_zmod6,
    a0, a1, a2, a3, a4, a5]
  simp (config := {decide := true})
  norm_num [Real.negMulLog, Real.log_inv]
  ring_nf
  simp [one_div, Real.log_inv]

lemma entropy_mod3 : (FinProb.uniform (ZMod 6)).entropy mod3 = Real.log 3 := by
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := mod3_vals
  simp only [FinProb.entropy, FinProb.law, FinProb.uniform, ZMod.card, sum_zmod6,
    b0, b1, b2, b3, b4, b5]
  simp (config := {decide := true})
  norm_num [Real.negMulLog, Real.log_inv]
  ring_nf
  simp [one_div, Real.log_inv]

/-- **ℤ/6 no-go (scalar), adelic symmetry only**: coin `n mod 2` and trit `n mod 3` are
independent (CRT) and each symmetric under translation by `1 ∈ ℚ/ℤ`; a scalar layer invariant
under that one translation (no other symmetry of Ω assumed) has `c = 0`. -/
theorem zmod6_no_go_translation {c : ℝ}
    (L : BaseLayer (FinProb.uniform (ZMod 6)) (ZMod 6) ℝ c)
    (htr : ∀ X : ZMod 6 → ZMod 6, L.φ (X ∘ Equiv.addRight 1) = L.φ X) : c = 0 := by
  have s2 := L.sym mod2 _ _ (htr _) mod2_shift
  have s3 := L.sym mod3 _ _ (htr _) mod3_shift
  have c0 : cyc3 0 = 1 := by decide
  have c1 : cyc3 1 = 2 := by decide
  have h01 : L.φ mod2 1 = L.φ mod2 0 := by simpa using s2 0
  have h3a : L.φ mod3 1 = L.φ mod3 0 := by simpa [c0] using s3 0
  have h3b : L.φ mod3 2 = L.φ mod3 1 := by simpa [c1] using s3 1
  have hX : ∀ n, L.φ mod2 (mod2 n) = L.φ mod2 0 := by
    intro n
    have : mod2 n = 0 ∨ mod2 n = 1 := by revert n; decide
    rcases this with h | h <;> rw [h]
    exact h01
  have hY : ∀ n, L.φ mod3 (mod3 n) = L.φ mod3 0 := by
    intro n
    have : mod3 n = 0 ∨ mod3 n = 1 ∨ mod3 n = 2 := by revert n; decide
    rcases this with h | h | h <;> rw [h]
    · exact h3a
    · rw [h3b, h3a]
  exact no_go_scalar_two L mod2 mod3 _ _ hX hY mod23_indep
    (by rw [entropy_mod2]; exact Real.log_pos (by norm_num))
    (by rw [entropy_mod3]; exact Real.log_pos (by norm_num))

/-- **ℤ/6 no-go (scalar)** for full commutative layers. -/
theorem zmod6_no_go {c : ℝ} (L : CommLayer (FinProb.uniform (ZMod 6)) (ZMod 6) ℝ c) :
    c = 0 :=
  zmod6_no_go_translation L.toBaseLayer fun X => L.auto X _ (FinProb.uniform_preserves _)

end zmod6

/-! ## The escape: orthogonal (sign) equivariance instead of invariance

Replace (H2a) `φ (σ ∘ X) ∘ σ = φ X` by the *twisted* rule `φ (¬X) (¬a) = - φ X a`
(the swap acts on the value space by the orthogonal map `-1`). Then the centred indicator
`f_X = λ(p)·(1_X - p)`, `p = P(X = true)`, satisfies (H1), (H2b), (H3) with any `c ≥ 0`,
on any finite probability space, scalar-valued. -/

section escape

variable (P : FinProb Ω)

/-- indicator of `true` -/
def ind (b : Bool) : ℝ := if b then 1 else 0

lemma law_false (X : Ω → Bool) : P.law X false = 1 - P.law X true := by
  have := law_true_add_false P X; linarith

lemma law_not_true (X : Ω → Bool) : P.law (fun ω => !X ω) true = P.law X false := by
  unfold FinProb.law
  refine Finset.sum_congr rfl fun ω _ => ?_
  cases h : X ω <;> simp [h]

lemma entropy_bool (X : Ω → Bool) :
    P.entropy X = Real.negMulLog (P.law X true) + Real.negMulLog (1 - P.law X true) := by
  unfold FinProb.entropy; rw [Fintype.sum_bool, law_false]

lemma entropy_not (X : Ω → Bool) : P.entropy (fun ω => !X ω) = P.entropy X := by
  rw [entropy_bool, entropy_bool, law_not_true, law_false]
  ring_nf

lemma law_nonneg (X : Ω → Bool) (b : Bool) : 0 ≤ P.law X b := by
  unfold FinProb.law
  exact Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [P.nonneg ω]

/-- the scale `λ(p) = √(c·H/(p(1-p)))` -/
noncomputable def scale (c : ℝ) (X : Ω → Bool) : ℝ :=
  Real.sqrt (c * P.entropy X / (P.law X true * (1 - P.law X true)))

/-- the centred-indicator layer -/
noncomputable def centred (c : ℝ) (X : Ω → Bool) (b : Bool) : ℝ :=
  scale P c X * (ind b - P.law X true)

lemma sum_w_ind (X : Ω → Bool) : ∑ ω, P.w ω * ind (X ω) = P.law X true := by
  unfold FinProb.law; refine Finset.sum_congr rfl fun ω _ => ?_
  cases X ω <;> simp [ind]

lemma sum_w_ind_ind (X Y : Ω → Bool) :
    ∑ ω, P.w ω * (ind (X ω) * ind (Y ω)) =
      ∑ ω, if X ω = true ∧ Y ω = true then P.w ω else 0 := by
  refine Finset.sum_congr rfl fun ω _ => ?_
  cases X ω <;> cases Y ω <;> simp [ind]

lemma centred_indep (c : ℝ) (X Y : Ω → Bool) (h : P.Indep X Y) :
    ∑ ω, P.w ω * (centred P c X (X ω) * centred P c Y (Y ω)) = 0 := by
  set p := P.law X true; set q := P.law Y true
  have e : ∀ ω, P.w ω * (centred P c X (X ω) * centred P c Y (Y ω)) =
      scale P c X * scale P c Y * (P.w ω * (ind (X ω) * ind (Y ω)) - q * (P.w ω * ind (X ω))
        - p * (P.w ω * ind (Y ω)) + p * q * P.w ω) := by
    intro ω; unfold centred; ring
  simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_w_ind_ind, sum_w_ind, P.sum_one, h true true]
  ring

lemma centred_norm (c : ℝ) (hc : 0 ≤ c) (X : Ω → Bool) :
    ∑ ω, P.w ω * ‖centred P c X (X ω)‖ ^ 2 = c * P.entropy X := by
  have e : ∀ ω, P.w ω * ‖centred P c X (X ω)‖ ^ 2 =
      scale P c X ^ 2 * (P.w ω * ind (X ω) * (1 - 2 * (P.law X true)) + (P.law X true) ^ 2 * P.w ω) := by
    intro ω; rw [Real.norm_eq_abs, sq_abs]; unfold centred
    cases X ω <;> simp [ind] <;> ring
  simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, sum_w_ind,
    P.sum_one]
  have hp0 : 0 ≤ (P.law X true) := law_nonneg P X true
  have hp1 : 0 ≤ 1 - (P.law X true) := by rw [← law_false]; exact law_nonneg P X false
  have hH : 0 ≤ P.entropy X := by
    rw [entropy_bool]
    have h1 : (P.law X true) ≤ 1 := by linarith
    exact add_nonneg (Real.negMulLog_nonneg hp0 h1)
      (Real.negMulLog_nonneg hp1 (by linarith))
  rcases eq_or_lt_of_le (mul_nonneg hp0 hp1) with hz | hpos
  · -- deterministic: (P.law X true) = 0 or (P.law X true) = 1, entropy 0
    have hH0 : P.entropy X = 0 := by
      rw [entropy_bool]
      rcases mul_eq_zero.mp hz.symm with h | h
      · have h' : P.law X true = 0 := h
        rw [h']; simp
      · have h' : P.law X true = 1 := by linarith
        rw [h']; simp
    rw [hH0]; unfold scale; rw [hH0]; simp
  · unfold scale
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg hc hH) hpos.le)]
    generalize P.law X true = q at hpos ⊢
    have hq : q * (1 - q) ≠ 0 := hpos.ne'
    rw [div_mul_eq_mul_div, div_eq_iff hq]
    ring

/-- **Escape (scalar, sign-twisted).** For every `c ≥ 0` the centred-indicator layer
satisfies (H1) independence ⇒ zero pairing, (H3) `E f² = c·H`, (H2b) invariance under
measure-preserving maps of Ω, and the *twisted* relabelling rule `φ (¬X) (¬a) = -φ X a`.
So the no-go needs untwisted relabelling invariance; non-scalar values are not the issue. -/
theorem escape_twisted (c : ℝ) (hc : 0 ≤ c) :
    (∀ X Y : Ω → Bool, P.Indep X Y →
        ∑ ω, P.w ω * (centred P c X (X ω) * centred P c Y (Y ω)) = 0) ∧
    (∀ X : Ω → Bool, ∑ ω, P.w ω * ‖centred P c X (X ω)‖ ^ 2 = c * P.entropy X) ∧
    (∀ (X : Ω → Bool) (τ : Equiv.Perm Ω), P.Preserves τ → centred P c (X ∘ τ) = centred P c X) ∧
    (∀ (X : Ω → Bool) (a : Bool), centred P c (fun ω => !X ω) (!a) = - centred P c X a) := by
  refine ⟨centred_indep P c, centred_norm P c hc, ?_, ?_⟩
  · intro X τ hτ
    have hl : P.law (X ∘ τ) true = P.law X true := law_comp P X τ hτ true
    have hH : P.entropy (X ∘ τ) = P.entropy X := by
      rw [entropy_bool, entropy_bool, hl]
    funext b; unfold centred scale; rw [hl, hH]
  · intro X a
    have hl : P.law (fun ω => !X ω) true = 1 - P.law X true := by
      rw [law_not_true, law_false]
    unfold centred scale
    rw [hl, entropy_not]
    have : (1 - P.law X true) * (1 - (1 - P.law X true)) =
        P.law X true * (1 - P.law X true) := by ring
    rw [this]
    cases a <;> simp [ind]; ring

end escape

#print axioms no_go_copy
#print axioms no_go_scalar_two
#print axioms zmod4_no_go
#print axioms zmod4_no_go_translation
#print axioms zmod6_no_go
#print axioms zmod6_no_go_translation
#print axioms escape_twisted

end AdelesModPrimes.CommutativeNoGo
