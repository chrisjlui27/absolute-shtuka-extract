import OwnAbc.S09Unpack
import OwnAbc.S09Cycle

/-!
# Step 9, part 4: square networks on `Fin (2^n)⁴` from one sign restriction of `sumT^{⊗l}`

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §3.

`n = L·l + r`. A leg `x ∈ Fin (2^n)` is a pair `(x', x'')` with `x' ∈ Q^l` (`Q = Fin L → Bool`) and
`x'' ∈ R = Fin (2^r)`. For a table family `A` and `(ω, u, w)` the square network `sq A ω u w` has sides
`a, b ∈ Fin (2^(L m)) ≅ Q^{ω}` and `c, d ∈ Fin (2^(n − L m)) ≅ Q^{¬ω} × R` (`m = #ω`); the `R`-part of `c` and `d`
is pinned to `0`, and the leftover legs `x''` are matched to `(u, w)` along the diagonals. Summed over
`(ω, u, w)` it gives `E''(x'') · (A-restriction of sumT^{⊗l})(x')`, with `E''` the crossing on `R⁴`.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9
open Finset ArithmeticProofFramework

variable {L l r : ℕ}

local notation "Qa" L => (Fin L → Bool)

/-- Indicator as a sign. -/
def ind (P : Prop) [Decidable P] : SignType := if P then 1 else 0

theorem coe_ind (P : Prop) [Decidable P] : ((ind P : SignType) : ℤ) = if P then 1 else 0 := by
  unfold ind; split_ifs <;> simp

/-- Legs. -/
def eX (L l r : ℕ) : Fin (2 ^ (L * l + r)) ≃ (Fin l → (Fin L → Bool)) × Fin (2 ^ r) :=
  Fintype.equivOfCardEq (by simp [pow_add, pow_mul])

/-- Merging the `ω`-coordinates and the others. -/
def merge (ω : Fin l → Bool) {α : Type} (a : {i // ω i = true} → α) (c : {i // ¬ ω i = true} → α) : Fin l → α :=
  (Equiv.piEquivPiSubtypeProd (fun i => ω i = true) fun _ => α).symm (a, c)

/-- Pairing the bits `ω` with letters. -/
def mk (ω : Fin l → Bool) {α : Type} (f : Fin l → α) : Fin l → Bool × α := fun i => (ω i, f i)

/-- `m = #ω`. -/
abbrev mω (ω : Fin l → Bool) : ℕ := Fintype.card {i // ω i = true}

theorem card_compl (ω : Fin l → Bool) : Fintype.card {i // ¬ ω i = true} = l - mω ω := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin]

theorem mω_le (ω : Fin l → Bool) : mω ω ≤ l := by
  simpa using Fintype.card_subtype_le (fun i => ω i = true)

/-- Side `a`, `b`. -/
def ea (L : ℕ) (ω : Fin l → Bool) : Fin (2 ^ (L * mω ω)) ≃ ({i // ω i = true} → (Fin L → Bool)) :=
  Fintype.equivOfCardEq (by simp [pow_mul])

/-- Side `c`, `d`. -/
def ec (L r : ℕ) (ω : Fin l → Bool) :
    Fin (2 ^ (L * l + r - L * mω ω)) ≃ ({i // ¬ ω i = true} → (Fin L → Bool)) × Fin (2 ^ r) :=
  Fintype.equivOfCardEq (by
    have h := mω_le ω
    rw [Fintype.card_prod, Fintype.card_fun, card_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_bool, ← pow_mul, ← pow_add]
    congr 1
    rw [Nat.mul_sub]
    have : L * mω ω ≤ L * l := Nat.mul_le_mul_left L h
    omega)

theorem zero_lt_two_pow (r : ℕ) : 0 < 2 ^ r := by positivity

/-- The square network of `(A, ω, u, w)`. -/
def sq (A : ∀ _v : Fin 4, (Fin l → (Fin L → Bool)) → (Fin l → Bool × (Fin L → Bool)) → SignType)
    (ω : Fin l → Bool) (u w : Fin (2 ^ r)) : Square (L * l + r) (L * mω ω) where
  G0 x a c := A 0 (eX L l r x).1 (mk ω (merge ω (ea L ω a) (ec L r ω c).1)) * ind ((eX L l r x).2 = u) *
    ind ((ec L r ω c).2 = ⟨0, zero_lt_two_pow r⟩)
  G1 x a d := A 1 (eX L l r x).1 (mk ω (merge ω (ea L ω a) (ec L r ω d).1)) * ind ((eX L l r x).2 = w) *
    ind ((ec L r ω d).2 = ⟨0, zero_lt_two_pow r⟩)
  G2 x b d := A 2 (eX L l r x).1 (mk ω (merge ω (ea L ω b) (ec L r ω d).1)) * ind ((eX L l r x).2 = u)
  G3 x b c := A 3 (eX L l r x).1 (mk ω (merge ω (ea L ω b) (ec L r ω c).1)) * ind ((eX L l r x).2 = w)

/-- The "if `ω` then `s` else `t`" merge of full words. -/
def sel (ω : Fin l → Bool) {α : Type} (s t : Fin l → α) : Fin l → α := fun i => if ω i then s i else t i

theorem merge_sel (ω : Fin l → Bool) {α : Type} (a b : {i // ω i = true} → α) (c d : {i // ¬ ω i = true} → α) :
    merge ω a d = sel ω (merge ω a c) (merge ω b d) := by
  funext i
  unfold sel merge
  by_cases h : ω i = true <;> simp [Equiv.piEquivPiSubtypeProd, h]

/-- Sum over the two halves of a word. -/
theorem sum_merge (ω : Fin l → Bool) {α : Type} [Fintype α] {M : Type} [AddCommMonoid M] (g : (Fin l → α) → M) :
    ∑ a : {i // ω i = true} → α, ∑ c : {i // ¬ ω i = true} → α, g (merge ω a c) = ∑ s, g s := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.piEquivPiSubtypeProd (fun i => ω i = true) fun _ => α).symm.sum_comp g

/-- **The value of one square network.** -/
theorem sq_value (A : ∀ _v : Fin 4, (Fin l → (Fin L → Bool)) → (Fin l → Bool × (Fin L → Bool)) → SignType)
    (ω : Fin l → Bool) (u w : Fin (2 ^ r)) (x : Fin 4 → Fin (2 ^ (L * l + r))) :
    (sq A ω u w).value x =
      (if (eX L l r (x 0)).2 = u ∧ (eX L l r (x 2)).2 = u ∧ (eX L l r (x 1)).2 = w ∧ (eX L l r (x 3)).2 = w
        then 1 else 0) *
      ∑ s : Fin l → (Fin L → Bool), ∑ t : Fin l → (Fin L → Bool),
        (A 0 (eX L l r (x 0)).1 (mk ω s) : ℤ) * (A 1 (eX L l r (x 1)).1 (mk ω (sel ω s t)) : ℤ) *
          (A 2 (eX L l r (x 2)).1 (mk ω t) : ℤ) * (A 3 (eX L l r (x 3)).1 (mk ω (sel ω t s)) : ℤ) := by
  set X := fun v => (eX L l r (x v)).1
  set Y := fun v => (eX L l r (x v)).2
  set z0 : Fin (2 ^ r) := ⟨0, zero_lt_two_pow r⟩
  -- the core: sum over the four sides
  have core : (sq A ω u w).value x = ∑ a : {i // ω i = true} → (Fin L → Bool), ∑ b : {i // ω i = true} → (Fin L → Bool),
      ∑ c : ({i // ¬ ω i = true} → (Fin L → Bool)) × Fin (2 ^ r),
      ∑ d : ({i // ¬ ω i = true} → (Fin L → Bool)) × Fin (2 ^ r),
        ((A 0 (X 0) (mk ω (merge ω a c.1)) : ℤ) * (if Y 0 = u then 1 else 0) * (if c.2 = z0 then 1 else 0)) *
        ((A 1 (X 1) (mk ω (merge ω a d.1)) : ℤ) * (if Y 1 = w then 1 else 0) * (if d.2 = z0 then 1 else 0)) *
        ((A 2 (X 2) (mk ω (merge ω b d.1)) : ℤ) * (if Y 2 = u then 1 else 0)) *
        ((A 3 (X 3) (mk ω (merge ω b c.1)) : ℤ) * (if Y 3 = w then 1 else 0)) := by
    unfold Square.value
    rw [← (ea L ω).symm.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← (ea L ω).symm.sum_comp]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← (ec L r ω).symm.sum_comp]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← (ec L r ω).symm.sum_comp]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [sq, SignType.coe_mul, coe_ind, Equiv.apply_symm_apply, X, Y, z0]
  rw [core]
  -- collapse the pinned `R`-parts of `c` and `d`
  have hc : ∀ (f : ({i // ¬ ω i = true} → (Fin L → Bool)) → ℤ),
      ∑ c : ({i // ¬ ω i = true} → (Fin L → Bool)) × Fin (2 ^ r), (if c.2 = z0 then (1 : ℤ) else 0) * f c.1 =
        ∑ c, f c := fun f => by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp
  have step1 : ∀ a b, (∑ c : ({i // ¬ ω i = true} → (Fin L → Bool)) × Fin (2 ^ r),
      ∑ d : ({i // ¬ ω i = true} → (Fin L → Bool)) × Fin (2 ^ r),
        ((A 0 (X 0) (mk ω (merge ω a c.1)) : ℤ) * (if Y 0 = u then 1 else 0) * (if c.2 = z0 then 1 else 0)) *
        ((A 1 (X 1) (mk ω (merge ω a d.1)) : ℤ) * (if Y 1 = w then 1 else 0) * (if d.2 = z0 then 1 else 0)) *
        ((A 2 (X 2) (mk ω (merge ω b d.1)) : ℤ) * (if Y 2 = u then 1 else 0)) *
        ((A 3 (X 3) (mk ω (merge ω b c.1)) : ℤ) * (if Y 3 = w then 1 else 0))) =
      (if Y 0 = u ∧ Y 2 = u ∧ Y 1 = w ∧ Y 3 = w then 1 else 0) *
        ∑ c, ∑ d, (A 0 (X 0) (mk ω (merge ω a c)) : ℤ) * (A 1 (X 1) (mk ω (merge ω a d)) : ℤ) *
          (A 2 (X 2) (mk ω (merge ω b d)) : ℤ) * (A 3 (X 3) (mk ω (merge ω b c)) : ℤ) := fun a b => by
    rw [Finset.mul_sum]
    rw [← hc fun c' => (if Y 0 = u ∧ Y 2 = u ∧ Y 1 = w ∧ Y 3 = w then 1 else 0) *
      ∑ d, (A 0 (X 0) (mk ω (merge ω a c')) : ℤ) * (A 1 (X 1) (mk ω (merge ω a d)) : ℤ) *
          (A 2 (X 2) (mk ω (merge ω b d)) : ℤ) * (A 3 (X 3) (mk ω (merge ω b c')) : ℤ)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [← hc fun d' => (if c.2 = z0 then (1 : ℤ) else 0) * ((if Y 0 = u ∧ Y 2 = u ∧ Y 1 = w ∧ Y 3 = w then 1 else 0) *
      ((A 0 (X 0) (mk ω (merge ω a c.1)) : ℤ) * (A 1 (X 1) (mk ω (merge ω a d')) : ℤ) *
          (A 2 (X 2) (mk ω (merge ω b d')) : ℤ) * (A 3 (X 3) (mk ω (merge ω b c.1)) : ℤ)))]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h0 : Y 0 = u <;> by_cases h1 : Y 1 = w <;> by_cases h2 : Y 2 = u <;> by_cases h3 : Y 3 = w <;>
      by_cases hc2 : c.2 = z0 <;> by_cases hd2 : d.2 = z0 <;> simp [h0, h1, h2, h3, hc2, hd2]
  simp_rw [step1, ← Finset.mul_sum]
  congr 1
  -- regroup `(a, c) ↦ s`, `(b, d) ↦ t`
  have hswap : ∀ a : {i // ω i = true} → (Fin L → Bool),
      ∑ b : {i // ω i = true} → (Fin L → Bool), ∑ c : {i // ¬ ω i = true} → (Fin L → Bool),
        ∑ d : {i // ¬ ω i = true} → (Fin L → Bool),
          (A 0 (X 0) (mk ω (merge ω a c)) : ℤ) * (A 1 (X 1) (mk ω (merge ω a d)) : ℤ) *
            (A 2 (X 2) (mk ω (merge ω b d)) : ℤ) * (A 3 (X 3) (mk ω (merge ω b c)) : ℤ) =
      ∑ c : {i // ¬ ω i = true} → (Fin L → Bool), ∑ b : {i // ω i = true} → (Fin L → Bool),
        ∑ d : {i // ¬ ω i = true} → (Fin L → Bool),
          (A 0 (X 0) (mk ω (merge ω a c)) : ℤ) * (A 1 (X 1) (mk ω (sel ω (merge ω a c) (merge ω b d))) : ℤ) *
            (A 2 (X 2) (mk ω (merge ω b d)) : ℤ) * (A 3 (X 3) (mk ω (sel ω (merge ω b d) (merge ω a c))) : ℤ) := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
    rw [← merge_sel ω a b c d, ← merge_sel ω b a d c]
  simp_rw [hswap]
  rw [sum_merge ω (fun s => ∑ b : {i // ω i = true} → (Fin L → Bool), ∑ d : {i // ¬ ω i = true} → (Fin L → Bool),
    (A 0 (X 0) (mk ω s) : ℤ) * (A 1 (X 1) (mk ω (sel ω s (merge ω b d))) : ℤ) *
      (A 2 (X 2) (mk ω (merge ω b d)) : ℤ) * (A 3 (X 3) (mk ω (sel ω (merge ω b d) s)) : ℤ))]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact sum_merge ω (fun t => (A 0 (X 0) (mk ω s) : ℤ) * (A 1 (X 1) (mk ω (sel ω s t)) : ℤ) *
      (A 2 (X 2) (mk ω t) : ℤ) * (A 3 (X 3) (mk ω (sel ω t s)) : ℤ))

/-- Splitting a word of triples. -/
def splitP (l : ℕ) (Q : Type) : (Fin l → Bool × Q × Q) ≃ (Fin l → Bool) × (Fin l → Q) × (Fin l → Q) where
  toFun p := (fun i => (p i).1, fun i => (p i).2.1, fun i => (p i).2.2)
  invFun q i := (q.1 i, q.2.1 i, q.2.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The sum over all square networks of one table family. -/
theorem sum_sq_value (A : ∀ _v : Fin 4, (Fin l → (Fin L → Bool)) → (Fin l → Bool × (Fin L → Bool)) → SignType)
    (x : Fin 4 → Fin (2 ^ (L * l + r))) :
    (∑ ω : Fin l → Bool, ∑ u : Fin (2 ^ r), ∑ w : Fin (2 ^ r), ((sq A ω u w).value x : ℚ)) =
      (if (eX L l r (x 0)).2 = (eX L l r (x 2)).2 ∧ (eX L l r (x 1)).2 = (eX L l r (x 3)).2 then 1 else 0) *
        cardInProof_7 A (tensorPower l (sumT (Fin L → Bool))) (fun v => (eX L l r (x v)).1) := by
  rw [cardInProof_sumT, ← (splitP l (Fin L → Bool)).symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp_rw [sq_value]
  push_cast
  have hR : ∀ (c : ℚ), (∑ u : Fin (2 ^ r), ∑ w : Fin (2 ^ r),
      (if (eX L l r (x 0)).2 = u ∧ (eX L l r (x 2)).2 = u ∧ (eX L l r (x 1)).2 = w ∧ (eX L l r (x 3)).2 = w
        then (1 : ℚ) else 0) * c) =
      (if (eX L l r (x 0)).2 = (eX L l r (x 2)).2 ∧ (eX L l r (x 1)).2 = (eX L l r (x 3)).2 then 1 else 0) * c := by
    intro c
    rw [Finset.sum_eq_single (eX L l r (x 0)).2]
    · rw [Finset.sum_eq_single (eX L l r (x 1)).2]
      · by_cases h1 : (eX L l r (x 0)).2 = (eX L l r (x 2)).2 <;>
          by_cases h2 : (eX L l r (x 1)).2 = (eX L l r (x 3)).2 <;> simp [h1, h2, eq_comm]
      · intro w _ hw; simp [Ne.symm hw]
      · intro h; exact absurd (mem_univ _) h
    · intro u _ hu
      refine Finset.sum_eq_zero fun w _ => ?_
      simp [Ne.symm hu]
    · intro h; exact absurd (mem_univ _) h
  rw [Fintype.sum_prod_type, ← hR]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  congr 1
  rw [Fin.prod_univ_four]
  rfl

/-- Our intermediate notion: `θ·E_n` is approximated mod `ℤ` by `K` square networks. -/
def CycleApprox (n : ℕ) (K : Type) [Fintype K] (θ acc : ℝ) : Prop :=
  ∃ (s : K → (Fin 4 → Fin (2 ^ n)) → ℤ) (h : K → ℕ) (Z : (Fin 4 → Fin (2 ^ n)) → ℤ),
    (∀ k, ∃ p ≤ n, DyadicCycleBound.SignTypeCondition (weierstrassCurveSubmodule := fun _ => Fin (2 ^ n))
      DyadicCycleBound.resultantIffRoots ![p, p, n - p, n - p] (s k)) ∧ (∀ k x, |s k x| ≤ 4 ^ n) ∧
    ∀ x, |θ * oppositePairIndicator n x - ∑ k, (s k x : ℝ) / 2 ^ (h k) - Z x| ≤ acc

theorem mω_le_mul (ω : Fin l → Bool) : L * mω ω ≤ L * l + r := (Nat.mul_le_mul_left L (mω_le ω)).trans (Nat.le_add_right _ _)

/-- **Unpacking at the level of `Fin (2^n)`.** -/
theorem cycleApprox_of {θ acc : ℝ} {J : ℕ}
    (hA : SignTypeCardCondition θ acc J (tensorPower l (crossT (Fin L → Bool))) (tensorPower l (sumT (Fin L → Bool)))) :
    CycleApprox (L * l + r) (Fin J × (Fin l → Bool) × Fin (2 ^ r) × Fin (2 ^ r)) θ acc := by
  obtain ⟨A, h, Z, hZ⟩ := hA
  set X := fun (x : Fin 4 → Fin (2 ^ (L * l + r))) v => (eX L l r (x v)).1
  set E'' : (Fin 4 → Fin (2 ^ (L * l + r))) → ℚ := fun x =>
    if (eX L l r (x 0)).2 = (eX L l r (x 2)).2 ∧ (eX L l r (x 1)).2 = (eX L l r (x 3)).2 then 1 else 0
  refine ⟨fun k => (sq (A k.1) k.2.1 k.2.2.1 k.2.2.2).value, fun k => h k.1,
    fun x => Z (X x) * (if (eX L l r (x 0)).2 = (eX L l r (x 2)).2 ∧ (eX L l r (x 1)).2 = (eX L l r (x 3)).2
      then 1 else 0), fun k => ⟨_, mω_le_mul k.2.1, Square.signType _⟩,
    fun k x => Square.abs_value_le _ (mω_le_mul k.2.1) x, fun x => ?_⟩
  have hsum : (∑ k : Fin J × (Fin l → Bool) × Fin (2 ^ r) × Fin (2 ^ r),
      (((sq (A k.1) k.2.1 k.2.2.1 k.2.2.2).value x : ℤ) : ℝ) / 2 ^ (h k.1)) =
      ((E'' x : ℚ) : ℝ) * ∑ j, ((cardInProof_7 (A j) (tensorPower l (sumT (Fin L → Bool))) (X x) : ℚ) : ℝ) / 2 ^ (h j) := by
    rw [Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg (fun q : ℚ => (q : ℝ)) (sum_sq_value (r := r) (A j) x)
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] at this
    rw [mul_div_assoc', ← this, Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_div]
  have hE : (oppositePairIndicator (L * l + r) x : ℝ) =
      ((tensorPower l (crossT (Fin L → Bool)) (X x) : ℚ) : ℝ) * ((E'' x : ℚ) : ℝ) := by
    rw [tensorPower_crossT]
    unfold oppositePairIndicator
    have e : ∀ a b : Fin (2 ^ (L * l + r)), a = b ↔ (eX L l r a).1 = (eX L l r b).1 ∧ (eX L l r a).2 = (eX L l r b).2 :=
      fun a b => by rw [← Prod.ext_iff, (eX L l r).apply_eq_iff_eq]
    simp only [E'', X, e]
    by_cases h1 : (eX L l r (x 0)).1 = (eX L l r (x 2)).1 <;> by_cases h2 : (eX L l r (x 1)).1 = (eX L l r (x 3)).1 <;>
      by_cases h3 : (eX L l r (x 0)).2 = (eX L l r (x 2)).2 <;> by_cases h4 : (eX L l r (x 1)).2 = (eX L l r (x 3)).2 <;>
      simp [h1, h2, h3, h4]
  have h0 := hZ (X x)
  have hacc : 0 ≤ acc := (abs_nonneg _).trans h0
  rw [hE, hsum]
  by_cases hc : (eX L l r (x 0)).2 = (eX L l r (x 2)).2 ∧ (eX L l r (x 1)).2 = (eX L l r (x 3)).2
  · have h1 : ((E'' x : ℚ) : ℝ) = 1 := by simp [E'', hc]
    rw [h1]
    simpa [hc] using h0
  · have h1 : ((E'' x : ℚ) : ℝ) = 0 := by simp [E'', hc]
    rw [h1]
    simp [hc, hacc]

end OwnAbc.Step9
