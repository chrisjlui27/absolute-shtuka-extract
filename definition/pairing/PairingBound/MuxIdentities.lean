import PairingBound.CarryTriangle
import PairingBound.MuxReduction
import PairingBound.Tensor

/-!
# The MUX squeeze without hypotheses

`MuxReduction` proves `2q ≤ s ≤ 2 log 2 - 2q` in any CAT(0) cone, taking the information-theoretic
identifications as hypotheses. This file proves those identifications in every entropy cone of
Sernau's refactor, for families on `ZMod 8` (`E` uniform mod `8`), so the squeeze becomes a theorem
about two numbers of the cone:

* `s = ⟪𝓘(Z), 𝓘(Z')⟫`, `Z`, `Z'` the top two binary digits of `E` and `E + 1` (the carry pair,
  `CarryTriangle.x`, `CarryTriangle.z`);
* `q = ⟪𝓘(m), 𝓘(c₀, c₁)⟫`, the *MUX pair*: `c₀ c₁ c₂` the binary digits of `E`, read as three fair
  bits, and `m = MUX(c₀; c₁, c₂)`, which is `c₁` if `c₀ = 0` and `c₂` otherwise (`mux`, `sel`);
* `t = ⟪𝓘(c₀, c₁), 𝓘(c₀, m)⟫`, the `{2,1,1}` pair (`tee`).

Ingredients, each a lemma below:

* `pairing_eq_of_perm`: a permutation of the outcomes that carries the fibres of one pair of maps to
  those of another does not change the pairing (`pairing_comp_balanced`, `infoComp_congr`).
* `infoComp_pair_of_balanced`: if `(u, v)` is balanced on the outcomes (the two maps are independent
  and uniform), then `𝓘(u, v) = 𝓘(u) ∔ 𝓘(v)` (`info_pair`).
* `pairing_of_factorsThrough`: if `κ'` is a function of `κ`, the pairing is `H(κ')`.
* the frame identity `frame_sum`: for three fair bits `f₀ f₁ f₂` that generate `E`, the three
  matchings add up to `2 𝓘(E)`. The sum `∔` is not associative; the regrouping uses that the three
  bit points are orthogonal, so that each pair splits the third (`coneAdd_smul_coneAdd_coneAdd_smul`).

The permutations were found by search (`research/mux-pairing/scripts/perms.py`); each identity is
checked by `decide` on the `64` pairs of outcomes.
-/

open Function Finset Real Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace MuxIdentities

open ModP CarryTriangle

variable {X : Type*} [CatZeroCone X] [EntropyCone X]

/-! ### General lemmas on families -/

section General

variable {Γ : Type} [Fintype Γ] [Nonempty Γ] {α β γ δ : Type}

/-- Two maps with the same fibres have the same information family. -/
theorem infoComp_congr {κ : Γ → α} {κ' : Γ → β} (h : ∀ a b, κ a = κ b ↔ κ' a = κ' b) :
    infoComp X κ = infoComp X κ' := by
  have hE := uniform_uniformVariable Γ
  refine CenteredFamily.eq_of_apply_eq (uniformVariable Γ) ?_
  rw [infoComp_apply _ hE, infoComp_apply _ hE]
  exact info_congr (Setoid.ext fun ω ω' => h _ _)

/-- **Isomorphic pairs have equal pairings.** If a bijection `σ` of the outcomes carries the fibres
of `κ`, `κ'` to those of `l`, `l'`, the pairings agree. -/
theorem pairing_eq_of_perm {κ : Γ → α} {κ' : Γ → β} {l : Γ → γ} {l' : Γ → δ} (σ : Γ → Γ)
    (hσ : Bijective σ) (h : ∀ a b, κ (σ a) = κ (σ b) ↔ l a = l b)
    (h' : ∀ a b, κ' (σ a) = κ' (σ b) ↔ l' a = l' b) :
    pairing X κ κ' = pairing X l l' := by
  rw [← pairing_comp_balanced (IsBalanced.of_bijective hσ)]
  unfold pairing
  rw [infoComp_congr (X := X) (κ := κ ∘ σ) h, infoComp_congr (X := X) (κ := κ' ∘ σ) h']

theorem pairing_comm (κ : Γ → α) (κ' : Γ → β) : pairing X κ κ' = pairing X κ' κ :=
  inner_comm _ _

/-- **Independent maps add.** If `d ↦ (u d, v d)` is balanced, `𝓘(u, v) = 𝓘(u) ∔ 𝓘(v)`. -/
theorem infoComp_pair_of_balanced (u : Γ → α) (v : Γ → β) (hb : IsBalanced fun d => (u d, v d)) :
    infoComp X (fun d => (u d, v d)) = infoComp X u ∔ infoComp X v := by
  have hE := uniform_uniformVariable Γ
  set E := uniformVariable Γ
  have joint : Uniform (pair (u ∘ E) (v ∘ E)) := hE.comp hb
  refine CenteredFamily.eq_of_apply_eq E ?_
  rw [CenteredFamily.add_apply, infoComp_apply _ hE, infoComp_apply _ hE, infoComp_apply _ hE]
  exact info_pair joint.independent

/-- **Nested pairs.** If `κ'` is a function of `κ`, then `⟪𝓘(κ), 𝓘(κ')⟫ = H(κ')`. -/
theorem pairing_of_factorsThrough {κ : Γ → α} {κ' : Γ → β} (h : ∀ a b, κ a = κ b → κ' a = κ' b) :
    pairing X κ κ' = univ.entropy κ' := by
  have hE := uniform_uniformVariable Γ
  set E := uniformVariable Γ
  refine le_antisymm ?_ ?_
  · have B := pairing_le_mutualInfo (X := X) codingLemma κ κ'
    have same : univ.entropy (fun d => (κ d, κ' d)) = univ.entropy κ := by
      refine le_antisymm ?_
        (Finset.entropy_le_of_factorsThrough fun a b hab => (Prod.ext_iff.1 hab).1)
      exact Finset.entropy_le_of_factorsThrough fun a b hab => Prod.ext hab (h a b hab)
    linarith
  · have low := norm_sq_le_inner_info (X := X) (hE.dependsOnFinite.comp κ)
      (Z := κ ∘ E) (Z' := κ' ∘ E) fun a b hab => h _ _ hab
    rw [← infoComp_apply _ hE, ← infoComp_apply _ hE, CenteredFamily.inner_apply,
      CenteredFamily.norm_apply, norm_infoComp_sq] at low
    exact low

/-- **Independent maps are orthogonal.** If `d ↦ (u d, v d)` is balanced, `⟪𝓘(u), 𝓘(v)⟫ = 0`. -/
theorem inner_eq_zero_of_balanced (u : Γ → α) (v : Γ → β) (hb : IsBalanced fun d => (u d, v d)) :
    ⟪infoComp X u, infoComp X v⟫ = 0 := by
  have hE := uniform_uniformVariable Γ
  set E := uniformVariable Γ
  have joint : Uniform (pair (u ∘ E) (v ∘ E)) := hE.comp hb
  rw [← CenteredFamily.inner_apply (E := E), infoComp_apply _ hE, infoComp_apply _ hE]
  exact joint.independent.inner_eq_zero dependsOnVar_info dependsOnVar_info

end General

/-! ### The variables on `ZMod 8` -/

/-- The binary digits `c₀ c₁ c₂` of a residue mod `8`, read as three fair bits. -/
def c0 (e : ZMod 8) : Bool := e.val % 2 == 1

def c1 (e : ZMod 8) : Bool := e.val / 2 % 2 == 1

def c2 (e : ZMod 8) : Bool := e.val / 4 == 1

/-- The multiplexed bit `m = MUX(c₀; c₁, c₂)`: `c₁` if `c₀ = 0`, else `c₂`. -/
def mux (e : ZMod 8) : Bool := if c0 e then c2 e else c1 e

/-- The other leg of the MUX pair: the selector and the first input, `(c₀, c₁)`. -/
def sel (e : ZMod 8) : Bool × Bool := (c0 e, c1 e)

/-- The leg `(c₀, m)` of the `{2,1,1}` pair. -/
def selMux (e : ZMod 8) : Bool × Bool := (c0 e, mux e)

/-- The top digit `e₂`. -/
def b2 (e : ZMod 8) : Bool := e.val / 4 == 1

/-- `e₁ ⊕ e₂`, the xor of the top two digits. -/
def xr (e : ZMod 8) : Bool := (e.val / 2 % 2 + e.val / 4) % 2 == 1

/-- A frame of three fair bits generating `E` (`f₀ = e₂`), whose matchings against `Z'` are one
carry pair and two `{2,1,1}` pairs. -/
def f0 (e : ZMod 8) : Bool := e.val / 4 == 1

def f1 (e : ZMod 8) : Bool := [false, false, true, true, true, false, true, false].getD e.val false

def f2 (e : ZMod 8) : Bool := [false, true, true, false, false, true, true, false].getD e.val false

/-- A permutation of `ZMod 8` given by its list of values. -/
def perm (l : List (ZMod 8)) (e : ZMod 8) : ZMod 8 := l.getD e.val 0

/-! ### The three numbers -/

variable (X) in
/-- `q`, the pairing of the MUX pair `(m, (c₀, c₁))`. -/
noncomputable def q : ℝ := pairing X mux sel

variable (X) in
/-- `t`, the pairing of the `{2,1,1}` pair `((c₀, c₁), (c₀, m))`. -/
noncomputable def tee : ℝ := pairing X sel selMux

variable (X) in
/-- `s`, the carry pairing `⟪𝓘(Z), 𝓘(Z')⟫`. -/
noncomputable def s : ℝ := ⟪x X, z X⟫

/-! ### Entropies -/

theorem entropy_bool {f : ZMod 8 → Bool}
    (h : ∀ ω : ZMod 8, #((univ : Finset (ZMod 8)).filter fun χ => f χ = f ω) = 4) :
    univ.entropy f = log 2 := by
  rw [entropy_eight_const f 4 h]; push_cast; rw [log_four]; ring

theorem entropy_c0 : univ.entropy c0 = log 2 := entropy_bool (by decide)

theorem entropy_b2 : univ.entropy b2 = log 2 := entropy_bool (by decide)

/-! ### The identifications -/

/-- `𝓘(Z) = 𝓘(e₂) ∔ 𝓘(e₁ ⊕ e₂)`: the top two digits are two independent fair bits. -/
theorem x_split : x X = infoComp X b2 ∔ infoComp X xr := by
  rw [← infoComp_pair_of_balanced b2 xr ⟨Bool, c0, by decide⟩]
  exact infoComp_congr (by decide)

/-- `e₂` and `e₁ ⊕ e₂` are orthogonal. -/
theorem inner_b2_xr : ⟪infoComp X b2, infoComp X xr⟫ = 0 :=
  inner_eq_zero_of_balanced b2 xr ⟨Bool, c0, by decide⟩

/-- `(Z', e₂)` is a MUX pair. -/
theorem pairing_z_b2 : ⟪z X, infoComp X b2⟫ = q X := by
  change pairing X top' b2 = _
  rw [pairing_eq_of_perm (perm [1, 0, 5, 3, 2, 7, 6, 4]) (by decide) (l := sel) (l' := mux)
    (by decide) (by decide), pairing_comm]
  rfl

/-- `(Z', e₁ ⊕ e₂)` is a MUX pair. -/
theorem pairing_z_xr : ⟪z X, infoComp X xr⟫ = q X := by
  change pairing X top' xr = _
  rw [pairing_eq_of_perm (perm [0, 1, 3, 6, 7, 2, 4, 5]) (by decide) (l := sel) (l' := mux)
    (by decide) (by decide), pairing_comm]
  rfl

/-- The matching `(f₀, f₁)` against `Z'` is a carry pair. -/
theorem pairing_z_m01 : ⟪z X, infoComp X fun e => (f0 e, f1 e)⟫ = s X := by
  change pairing X top' (fun e => (f0 e, f1 e)) = _
  rw [pairing_eq_of_perm (perm [0, 1, 2, 3, 4, 6, 5, 7]) (by decide) (l := top') (l' := top)
    (by decide) (by decide), pairing_comm]
  rfl

/-- The matching `(f₁, f₂)` against `Z'` is a `{2,1,1}` pair. -/
theorem pairing_z_m12 : ⟪z X, infoComp X fun e => (f1 e, f2 e)⟫ = tee X := by
  change pairing X top' (fun e => (f1 e, f2 e)) = _
  rw [pairing_eq_of_perm (perm [0, 1, 3, 5, 7, 2, 4, 6]) (by decide) (l := sel) (l' := selMux)
    (by decide) (by decide)]
  rfl

/-- The matching `(f₀, f₂)` against `Z'` is a `{2,1,1}` pair. -/
theorem pairing_z_m02 : ⟪z X, infoComp X fun e => (f0 e, f2 e)⟫ = tee X := by
  change pairing X top' (fun e => (f0 e, f2 e)) = _
  rw [pairing_eq_of_perm (perm [1, 0, 5, 3, 2, 7, 6, 4]) (by decide) (l := sel) (l' := selMux)
    (by decide) (by decide)]
  rfl

/-- **The frame identity.** The three matchings of the frame `f₀ f₁ f₂` add up to `2 𝓘(E)`. -/
theorem frame_sum : (infoComp X fun e => (f0 e, f1 e)) ∔ (infoComp X fun e => (f1 e, f2 e)) ∔
    (infoComp X fun e => (f0 e, f2 e)) = (2 : ℝ≥0) • (1 : CenteredFamily X (ZMod 8)) := by
  set A := infoComp X f0
  set B := infoComp X f1
  set C := infoComp X f2
  have h01 : (infoComp X fun e => (f0 e, f1 e)) = A ∔ B :=
    infoComp_pair_of_balanced f0 f1 ⟨Bool, f2, by decide⟩
  have h12 : (infoComp X fun e => (f1 e, f2 e)) = B ∔ C :=
    infoComp_pair_of_balanced f1 f2 ⟨Bool, f0, by decide⟩
  have h02 : (infoComp X fun e => (f0 e, f2 e)) = A ∔ C :=
    infoComp_pair_of_balanced f0 f2 ⟨Bool, f1, by decide⟩
  have whole : (1 : CenteredFamily X (ZMod 8)) = B ∔ (A ∔ C) := by
    rw [← h02, ← infoComp_pair_of_balanced f1 (fun e => (f0 e, f2 e)) ⟨Unit, fun _ => (), by decide⟩]
    exact infoComp_congr (by decide)
  have orth : ⟪B, A ∔ C⟫ = 0 := by
    rw [← h02]; exact inner_eq_zero_of_balanced f1 _ ⟨Unit, fun _ => (), by decide⟩
  have hBA : ⟪B, A⟫ = 0 := inner_eq_zero_of_balanced f1 f0 ⟨Bool, f2, by decide⟩
  have hBC : ⟪B, C⟫ = 0 := inner_eq_zero_of_balanced f1 f2 ⟨Bool, f0, by decide⟩
  have split : Splits A C B := by
    rw [Splits, orth, hBA, hBC]; ring
  have split' : Splits ((2 : ℝ≥0) • B) 0 (A ∔ C) := by
    simp [Splits]
  have two : (1 : ℝ≥0) + 1 = 2 := by norm_num
  calc (infoComp X fun e => (f0 e, f1 e)) ∔ (infoComp X fun e => (f1 e, f2 e)) ∔
        (infoComp X fun e => (f0 e, f2 e))
      = ((A ∔ (1 : ℝ≥0) • B) ∔ (C ∔ (1 : ℝ≥0) • B)) ∔ (A ∔ C) := by
        rw [h01, h12, h02, one_smul, coneAdd_comm B C]
    _ = (A ∔ C ∔ (2 : ℝ≥0) • B) ∔ (A ∔ C) := by
        rw [coneAdd_smul_coneAdd_coneAdd_smul split, two]
    _ = ((2 : ℝ≥0) • B ∔ (1 : ℝ≥0) • (A ∔ C)) ∔ (0 ∔ (1 : ℝ≥0) • (A ∔ C)) := by
        rw [one_smul, zero_coneAdd, coneAdd_comm (A ∔ C)]
    _ = ((2 : ℝ≥0) • B ∔ 0) ∔ ((1 : ℝ≥0) + 1) • (A ∔ C) :=
        coneAdd_smul_coneAdd_coneAdd_smul split' 1 1
    _ = (2 : ℝ≥0) • (1 : CenteredFamily X (ZMod 8)) := by
        rw [coneAdd_zero, two, ← smul_coneAdd, ← whole]

/-- The `{2,1,1}` leg splits: `𝓘(c₀, m) = 𝓘(c₀) ∔ 𝓘(m)`. -/
theorem selMux_split : infoComp X selMux = infoComp X c0 ∔ infoComp X mux :=
  infoComp_pair_of_balanced c0 mux ⟨Bool, fun e => if c0 e then c1 e else c2 e, by decide⟩

/-- The selector is a function of the other leg: `⟪𝓘(c₀, c₁), 𝓘(c₀)⟫ = log 2`. -/
theorem pairing_sel_c0 : pairing X sel c0 = log 2 := by
  rw [pairing_of_factorsThrough (κ' := c0) fun a b h => congrArg Prod.fst h, entropy_c0]

/-- `⟪𝓘(Z'), 𝓘(E)⟫ = H(Z') = 2 log 2`. -/
theorem inner_z_one : ⟪z X, (1 : CenteredFamily X (ZMod 8))⟫ = 2 * log 2 := by
  rw [inner_infoComp_one, norm_z_sq]

/-! ### The squeeze -/

/-- `2q ≤ s`. -/
theorem two_mul_q_le_s : 2 * q X ≤ s X := by
  have h := MuxReduction.two_mul_le_of_split (z' := z X) (x_split (X := X))
    (pairing_z_b2 (X := X)).ge (pairing_z_xr (X := X)).ge
  rwa [inner_comm] at h

/-- `t ≥ log 2 + q`: the `{2,1,1}` leg is `𝓘(c₀) ∔ 𝓘(m)`. -/
theorem log_two_add_q_le_tee : log 2 + q X ≤ tee X := by
  have h := MuxReduction.le_of_split_mux (z' := infoComp X sel) (selMux_split (X := X))
    (pairing_sel_c0 (X := X)) (show ⟪infoComp X sel, infoComp X mux⟫ = q X from inner_comm _ _)
  exact h

/-- `s + 2t ≤ 4 log 2`: the frame against `Z'`. -/
theorem s_add_two_mul_tee_le : s X + 2 * tee X ≤ 4 * log 2 := by
  have h := MuxReduction.add_two_mul_le_of_frame (z' := z X) (frame_sum (X := X))
    (pairing_z_m01 (X := X)) (pairing_z_m12 (X := X)) (pairing_z_m02 (X := X))
  rw [inner_z_one] at h
  linarith

/-- **The MUX squeeze, unconditionally.** In every entropy cone, `2q ≤ s ≤ 2 log 2 - 2q`. -/
theorem mux_squeeze : 2 * q X ≤ s X ∧ s X ≤ 2 * log 2 - 2 * q X := by
  have := log_two_add_q_le_tee (X := X)
  have := s_add_two_mul_tee_le (X := X)
  exact ⟨two_mul_q_le_s, by linarith⟩

/-- **Flat MUX pair ⇒ flat carry triangle.** -/
theorem carry_flat_of_mux_flat (hq : q X = log 2 / 2) : s X = log 2 := by
  obtain ⟨lo, hi⟩ := mux_squeeze (X := X)
  rw [hq] at lo hi
  linarith

/-- **Bottom ⇒ small MUX pairing.** If the carry pairing is at the bottom `(2/3) log 2`, then
`q ≤ (1/3) log 2`. -/
theorem q_le_of_bottom (hs : s X = 2 / 3 * log 2) : q X ≤ log 2 / 3 := by
  have hbot := (carry_bottom_iff (X := X)).1 hs
  refine MuxReduction.mux_le_of_bottom hbot (x_split (X := X)) inner_b2_xr ?_ ?_ ?_
  · rw [norm_infoComp_sq, entropy_b2]
  · rw [inner_infoComp_one, norm_infoComp_sq, entropy_b2]
  · rw [inner_comm, pairing_z_b2]

/-- The squeeze read as bounds on `q`: `q ≤ s / 2` and `q ≤ log 2 - s / 2`, so
`q ≤ min (s, 2 log 2 - s) / 2 ≤ (1/2) log 2`. -/
theorem q_le_min : q X ≤ s X / 2 ∧ q X ≤ log 2 - s X / 2 := by
  obtain ⟨lo, hi⟩ := mux_squeeze (X := X)
  constructor <;> linarith

/-! ### The known band of `q` from above -/

theorem entropy_mux : univ.entropy mux = log 2 := entropy_bool (by decide)

theorem entropy_sel : univ.entropy sel = 2 * log 2 := by
  rw [entropy_eight_const sel 2 (by decide)]; push_cast; ring

/-- `(m, c₀, c₁)` takes two values with probability `1/4` and four with probability `1/8`. -/
theorem entropy_mux_sel : univ.entropy (fun e => (mux e, sel e)) = 5 / 2 * log 2 := by
  rw [entropy_eight]
  have c : ∀ ω : ZMod 8, #((univ : Finset (ZMod 8)).filter
      fun χ => (mux χ, sel χ) = (mux ω, sel ω)) = if c0 ω then 1 else 2 := by
    decide
  have sum : (∑ ω : ZMod 8, log (#((univ : Finset (ZMod 8)).filter
      fun χ => (mux χ, sel χ) = (mux ω, sel ω)) : ℝ)) = 4 * log 2 := by
    simp only [c]
    rw [show (∑ ω : ZMod 8, log (((if c0 ω then 1 else 2 : ℕ)) : ℝ)) =
        ∑ ω : ZMod 8, (if c0 ω then 0 else log 2) from
      sum_congr rfl fun ω _ => by split_ifs <;> simp]
    rw [sum_ite, sum_const_zero, zero_add, sum_const]
    have four : #((univ : Finset (ZMod 8)).filter fun ω => ¬c0 ω = true) = 4 := by decide
    rw [four]; simp
  rw [sum]; ring

/-- **`q` is at most the mutual information `½ log 2`** (Theorem B). -/
theorem q_le_half : q X ≤ log 2 / 2 := by
  have B := pairing_le_mutualInfo (X := X) codingLemma mux sel
  rw [entropy_mux, entropy_sel, entropy_mux_sel] at B
  unfold q; linarith

end MuxIdentities
