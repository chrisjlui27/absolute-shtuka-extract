import PairingBound.InfoTheory.OneShot
import PairingBound.InfoTheory.Typical
import PairingBound.Coding

/-!
# The coding lemma

`codingLemma : ModP.CodingLemma`. For a balanced `κ : Γ → α`, any `κ' : Γ → β` and `ε > 0` there are
`n`, `M` and a map `ω : Γⁿ × Fin M → Fin M` such that `(κⁿ, ω)` is balanced (so `ω` is exactly
uniform and exactly independent of `κⁿ`), `log M ≥ n (H(κ' | κ) - ε)` and `H(ω | κ'ⁿ) ≤ n ε`.

Construction, for `H(κ' | κ) > ε` (otherwise `M = 1`): `M = ⌈exp (n (H(κ' | κ) - ε))⌉` and
`q = exp (-n (H(κ' | κ) - ε / 2))`. A colouring `w` of the values of `κ'ⁿ` is nearly uniform on
average over the fibres of `κⁿ` (`exists_colouring`, from the second-moment colouring lemma and
typicality, `prob_typical_le`). The exact coupling on each fibre (`exists_coupling`) turns `w(κ'ⁿ)`
into an exactly uniform `ω` that differs from it with small probability, and Fano's inequality
bounds `H(ω | κ'ⁿ)`. The error is `O(exp (-n ε / 4) + 1 / n)` per copy.

With `ModP.pairing_le_mutualInfo` this proves `⟪𝓘(Z), 𝓘(Z')⟫ ≤ I(Z; Z')` for all local variables
(`ModP.inner_info_le_mutualInfo'`).
-/

open Function Finset Real Discrete Filter Topology
open scoped BigOperators NNReal RealInnerProductSpace

namespace PairingBound

open ModP (powMap CodingAt CodingLemma)

/-! ### The conditional entropy depends only on the partitions -/

theorem condEntropy_congr {Ω α α' β β' : Type*} {s : Finset Ω} {X : Ω → α} {X' : Ω → α'}
    {Y : Ω → β} {Y' : Ω → β'} (hX : ∀ a b, X a = X b ↔ X' a = X' b)
    (hY : ∀ a b, Y a = Y b ↔ Y' a = Y' b) : s.condEntropy X Y = s.condEntropy X' Y' := by
  simp only [Finset.condEntropy, condSurprisal, surprisal]
  refine expect_congr rfl fun ω _ => ?_
  have hf : s.fibre Y ω = s.fibre Y' ω := by ext a; simp [mem_fibre, hY]
  rw [hf, prob_congr fun a _ => hX a ω]

/-! ### Balanced from fibre counts -/

theorem isBalanced_of_card {Ω C : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq C] {M : ℕ}
    {Z : Ω → C} (hZ : IsBalanced Z) (ω : Ω × Fin M → Fin M)
    (h : ∀ x m, #((univ : Finset (Ω × Fin M)).filter fun p => Z p.1 = Z x ∧ ω p = m) =
      #(univ.fibre Z x)) :
    IsBalanced fun p : Ω × Fin M => (Z p.1, ω p) := by
  classical
  -- All fibres of `Z` have the same size.
  have same : ∀ x x', #(univ.fibre Z x) = #(univ.fibre Z x') := by
    have card : ∀ x, #(univ.fibre Z x) = Nat.card Ω / Nat.card C := by
      intro x
      have := hZ.card_preimage (· = Z x)
      simp only [Nat.card_unique, one_mul] at this
      rw [← this, Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext a; simp [mem_fibre]
    intro x x'; rw [card, card]
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  refine IsBalanced.of_fibre_equiv (γ := Fin #(univ.fibre Z x₀)) fun b => ?_
  let x := Classical.choose (hZ.surjective b.1)
  have hx : Z x = b.1 := Classical.choose_spec (hZ.surjective b.1)
  refine Fintype.equivFinOfCardEq ?_
  rw [Fintype.card_subtype, ← same x, ← h x b.2]
  congr 1; ext p
  simp only [mem_filter, mem_univ, true_and, hx, Prod.ext_iff]

/-! ### The core construction -/

variable {Γ α β : Type} [Fintype Γ] [Nonempty Γ] [DecidableEq Γ] [DecidableEq α] [Fintype β]
  [DecidableEq β]

omit [Fintype Γ] [Nonempty Γ] [DecidableEq Γ] [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem isBalanced_powMap {κ : Γ → α} (hκ : IsBalanced κ) (n : ℕ) : IsBalanced (powMap κ n) :=
  IsBalanced.piMap (f := fun _ : Fin n => κ) fun _ => hκ

/-- The analytic part: the error per copy tends to `0`. -/
theorem tendsto_error (ε V H : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (√(2 * exp (-(n * (ε / 2)))) + 2 * (V / (n * (ε / 2) ^ 2))) *
      (log 2 + H) + log 2 * (1 / (n : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => exp (-(n * (ε / 2)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  have h2 : Tendsto (fun n : ℕ => √(2 * exp (-(n * (ε / 2))))) atTop (𝓝 0) := by
    have := (h1.const_mul 2).sqrt
    simpa using this
  have h3 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h4 : Tendsto (fun n : ℕ => V / (n * (ε / 2) ^ 2)) atTop (𝓝 0) := by
    have := h3.const_mul (V / (ε / 2) ^ 2)
    simp only [mul_zero] at this
    refine this.congr fun n => ?_
    field_simp
  have := ((h2.add (h4.const_mul 2)).mul_const (log 2 + H)).add (h3.const_mul (log 2))
  simpa using this

/-- **The coding lemma, for finitely many values.** -/
theorem codingAt_core {κ : Γ → α} (hκ : IsBalanced κ) (κ' : Γ → β) :
    CodingAt κ κ' ((univ : Finset Γ).condEntropy κ' κ) := by
  intro ε hε
  set Hc := (univ : Finset Γ).condEntropy κ' κ
  by_cases small : Hc ≤ ε
  · -- Nothing to extract: one value.
    refine ⟨1, one_pos, Unit, inferInstance, inferInstance, 1, inferInstance, fun _ => 0, ?_, ?_, ?_⟩
    · have hb : IsBalanced fun z : Fin 1 → α => (z, (0 : Fin 1)) :=
        .of_bijective ⟨fun a b h => (Prod.ext_iff.1 h).1,
          fun p => ⟨p.1, Prod.ext rfl (Subsingleton.elim _ _)⟩⟩
      exact hb.comp ((isBalanced_powMap hκ 1).comp isBalanced_fst)
    · simp only [Nat.cast_one, one_mul, log_one]; linarith
    · refine condEntropy_le_entropy.trans ?_
      refine (entropy_le_log_card univ_nonempty (t := univ) fun _ _ => mem_univ _).trans ?_
      simp only [card_univ, Fintype.card_fin, Nat.cast_one, log_one, one_mul]; exact hε.le
  push Not at small
  set V := 𝔼 γ, (condSurp κ κ' γ - Hc) ^ 2
  have Hc0 : 0 ≤ Hc := ModP.condEntropy_nonneg κ κ'
  -- Choose `n` with a small error.
  obtain ⟨n, hsmall, hn1⟩ := ((tendsto_error ε V Hc hε).eventually (gt_mem_nhds hε)).and
    (eventually_ge_atTop 1) |>.exists
  have hn : 0 < n := hn1
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set a := (n : ℝ) * (Hc - ε)
  have ha : 0 < a := mul_pos hn' (by linarith)
  set M := ⌈exp a⌉₊
  have hMe : exp a ≤ M := Nat.le_ceil _
  have hMe' : (M : ℝ) < exp a + 1 := Nat.ceil_lt_add_one (exp_pos a).le
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) < M := lt_of_lt_of_le (one_lt_exp_iff.2 ha) hMe
    exact_mod_cast this.le
  have : NeZero M := ⟨by omega⟩
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  set q := exp (-(n * (Hc - ε / 2)))
  have hq : 0 ≤ q := (exp_pos _).le
  -- Steps 2 and 3 on `Γⁿ`.
  obtain ⟨w, hw⟩ := exists_colouring (M := M) (powMap κ n) (powMap κ' n) hq
  obtain ⟨ω, hfib, hmis⟩ := exists_coupling (powMap κ n) (powMap κ' n) w
  have typ := prob_typical_le κ κ' hn (δ := ε / 2) (by positivity)
  refine ⟨n, hn, Fin M, inferInstance, inferInstance, M, inferInstance, ω,
    isBalanced_of_card (isBalanced_powMap hκ n) ω hfib, ?_, ?_⟩
  · calc (n : ℝ) * (Hc - ε) = log (exp a) := (log_exp a).symm
      _ ≤ log M := log_le_log (exp_pos a) hMe
  · -- Fano, then the numbers.
    have fano := condEntropy_le_prob_ne_mul_log_add ω (fun x => powMap κ' n x.1) w
    set P := (univ : Finset ((Fin n → Γ) × Fin M)).prob fun x => ω x ≠ w (powMap κ' n x.1)
    have hbad : (univ : Finset (Fin n → Γ)).prob (fun x =>
        q < lawOn (powMap κ' n) (univ.fibre (powMap κ n) x) (powMap κ' n x)) ≤
          V / (n * (ε / 2) ^ 2) := by
      exact (prob_mono fun x _ hx => hx).trans typ
    have hMq : M * q ≤ 2 * exp (-(n * (ε / 2))) := by
      have : (M : ℝ) * q ≤ (2 * exp a) * q := by
        refine mul_le_mul_of_nonneg_right ?_ hq
        have : 1 ≤ exp a := one_le_exp ha.le
        linarith
      refine this.trans (le_of_eq ?_)
      rw [mul_assoc, ← exp_add]
      congr 2; ring
    have hP : P ≤ √(2 * exp (-(n * (ε / 2)))) + 2 * (V / (n * (ε / 2) ^ 2)) := by
      refine hmis.trans (hw.trans ?_)
      gcongr
    have hlogM : log M ≤ log 2 + n * Hc := by
      have : (M : ℝ) ≤ 2 * exp a := by
        have : 1 ≤ exp a := one_le_exp ha.le
        linarith
      calc log M ≤ log (2 * exp a) := log_le_log hMpos this
        _ = log 2 + a := by rw [log_mul (by norm_num) (exp_pos a).ne', log_exp]
        _ ≤ log 2 + n * Hc := by
            have : a ≤ n * Hc := by simp only [a]; nlinarith
            linarith
    have hlogM0 : 0 ≤ log (M : ℝ) := log_nonneg (by exact_mod_cast hM1)
    have hP0 : 0 ≤ P := prob_nonneg
    have hlog2 : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
    set τ := √(2 * exp (-(n * (ε / 2)))) + 2 * (V / (n * (ε / 2) ^ 2))
    have hτ0 : 0 ≤ τ := hP0.trans hP
    -- `P log M + log 2 ≤ τ (log 2 + n Hc) + log 2 ≤ n ε`.
    have step : P * log M + log 2 ≤ τ * (log 2 + n * Hc) + log 2 := by
      have := mul_le_mul hP hlogM hlogM0 hτ0
      linarith
    refine fano.trans (step.trans ?_)
    have hs : τ * (log 2 + Hc) + log 2 * (1 / (n : ℝ)) < ε := hsmall
    have e1 : τ * (log 2 + n * Hc) ≤ n * (τ * (log 2 + Hc)) := by
      have : log 2 ≤ n * log 2 := by nlinarith
      nlinarith
    have e2 : log (2 : ℝ) = n * (log 2 * (1 / n)) := by field_simp
    have : n * (τ * (log 2 + Hc) + log 2 * (1 / (n : ℝ))) ≤ n * ε :=
      mul_le_mul_of_nonneg_left hs.le hn'.le
    linarith

end PairingBound

namespace ModP

open PairingBound

/-- **The coding lemma.** -/
theorem codingLemma : CodingLemma := by
  intro Δ α β _ _ κ κ' hκ
  classical
  -- Replace `κ'` by a map with the same fibres and values in `Δ`.
  let r : Δ → Δ := fun γ => Classical.choose (⟨γ, rfl⟩ : ∃ γ', κ' γ' = κ' γ)
  have hr : ∀ a, κ' (r a) = κ' a := fun a => Classical.choose_spec (⟨a, rfl⟩ : ∃ γ', κ' γ' = κ' a)
  have hker : ∀ a b, r a = r b ↔ κ' a = κ' b := by
    intro a b
    constructor
    · intro h; rw [← hr a, ← hr b, h]
    · intro h
      simp only [r]
      congr 2
      ext γ'; rw [h]
  have core := codingAt_core hκ r
  rw [condEntropy_congr (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)] at core
  have hR : (univ : Finset Δ).condEntropy r κ = (univ : Finset Δ).condEntropy κ' κ :=
    condEntropy_congr hker fun _ _ => Iff.rfl
  rw [hR] at core
  intro ε hε
  obtain ⟨n, hn, Λ, i1, i2, M, i3, ω, hbal, hrate, hcond⟩ := core ε hε
  refine ⟨n, hn, Λ, i1, i2, M, i3, ω, hbal, hrate, le_of_eq_of_le ?_ hcond⟩
  refine condEntropy_congr (fun _ _ => Iff.rfl) fun x y => ?_
  simp only [powMap, funext_iff, hker]

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {α β : Type}

/-- **Theorem B.** `⟪𝓘(Z), 𝓘(Z')⟫ ≤ I(Z; Z') = H(Z) + H(Z') - H(Z, Z')` for all local variables. -/
theorem inner_info_le_mutualInfo' {Z : SampleSpace → α} {Z' : SampleSpace → β}
    (hZ : DependsOnFinite Z) (hZ' : DependsOnFinite Z') :
    ⟪info X Z, info X Z'⟫ ≤ entropy Z + entropy Z' - entropy (pair Z Z') :=
  inner_info_le_mutualInfo codingLemma hZ hZ'

end ModP
