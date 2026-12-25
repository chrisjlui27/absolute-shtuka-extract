import PairingBound.Tensor

/-!
# The pairing is at most the mutual information, given a coding lemma

This file proves the cone part of Theorem B of the memo `pairing-mi-clause`: steps 3 and 4, the
passage to many independent copies, the reduction of a non-uniform `Z` to a uniform one, and the
limits. The information theory that these steps call on is isolated in one statement,
`CodingLemma`, about maps on finite sets with the uniform law and nothing else; it does not mention
the cone. `PairingBound.InfoTheory` proves parts of it.

For maps `κ : Γ → α`, `κ' : Γ → β` on a finite set write `H(κ) = univ.entropy κ` and
`H(κ' | κ) = univ.condEntropy κ' κ` (Sernau's `Finset.entropy`, uniform law on `Γ`).

**The coding statement** `CodingAt κ κ' R`: for every `ε > 0` there are `n ≥ 1`, a finite set `Λ`
of fresh randomness, `M ≥ 1` and a map `ω : Γⁿ × Λ → Fin M` such that

* `(κⁿ, ω)` is balanced: `ω` is uniform on `M` values and independent of `κⁿ`;
* `log M ≥ n (R - ε)`;
* `H(ω | κ'ⁿ) ≤ n ε`.

`CodingLemma` says that `CodingAt κ κ' H(κ' | κ)` holds whenever `κ` is balanced. In words: from
`n` copies of `Z'` one can extract, up to `o(n)` bits, `n H(Z' | Z)` uniform bits that are exactly
independent of `n` copies of `Z`. This is the leftover hash lemma for independent copies with an
exact coupling, steps 2 and 3 of the memo.

* `pairing_le_of_codingAt` (step 3): if `κ` is balanced and `CodingAt κ κ' R`, then
  `s(κ, κ') ≤ H(κ') - R`.
* `pairing_le_mutualInfo` (Theorem B): under `CodingLemma`, `s(κ, κ') ≤ I(κ; κ')` for all maps on
  all finite sets, that is `⟪𝓘(Z), 𝓘(Z')⟫ ≤ I(Z; Z')` for all local `Z`, `Z'`
  (`inner_info_le_mutualInfo`).

Step 4 here does not use type classes, unlike the memo: the uniform proxy `U` for `Zⁿ` is itself
given by the coding lemma, applied with nothing to be independent of (`κ` constant). So one
information-theoretic statement serves both steps.
-/

open Function Finset Real Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace BigOperators

namespace ModP

variable {X : Type*} [CatZeroCone X] [EntropyCone X]
variable {Γ : Type} [Fintype Γ] [Nonempty Γ] {α β : Type}

/-! ### Entropy bookkeeping on a finite set -/

section Bookkeeping

variable {Ω : Type} [Fintype Ω] {α' β' : Type}

/-- `H(Y | X) = H(X, Y) - H(X)`. -/
theorem condEntropy_eq_sub (f : Ω → α') (g : Ω → β') :
    univ.condEntropy g f = univ.entropy (fun x => (f x, g x)) - univ.entropy f := by
  rw [entropy_prod_eq]; ring

theorem entropy_pair_comm (f : Ω → α') (g : Ω → β') :
    univ.entropy (fun x => (f x, g x)) = univ.entropy (fun x => (g x, f x)) :=
  le_antisymm
    (entropy_le_of_factorsThrough fun a b h => by
      simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)
    (entropy_le_of_factorsThrough fun a b h => by
      simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)

theorem condEntropy_nonneg (f : Ω → α') (g : Ω → β') : 0 ≤ univ.condEntropy g f :=
  expect_nonneg fun _ _ => surprisal_nonneg _

theorem entropy_nonneg' (f : Ω → α') : 0 ≤ univ.entropy f :=
  expect_nonneg fun _ _ => surprisal_nonneg _

/-- **Conditioning on more reduces entropy**: `H(Y | U, Z) ≤ H(Y | U)`. -/
theorem condEntropy_pair_le (Y : Ω → α') (U : Ω → β') {γ' : Type} (Z : Ω → γ') :
    univ.condEntropy Y (fun x => (U x, Z x)) ≤ univ.condEntropy Y U := by
  -- On each fibre of `U`, conditioning on `Z` reduces the entropy.
  have lhs : univ.condEntropy Y (fun x => (U x, Z x)) =
      𝔼 x ∈ univ, (univ.fibre U x).condEntropy Y Z :=
    calc univ.condEntropy Y (fun x => (U x, Z x))
      _ = 𝔼 x ∈ univ, ((univ.fibre U x).fibre Z x).surprisal Y (Y x) := by
          unfold Finset.condEntropy
          refine expect_congr rfl fun x _ => ?_
          simp only [condSurprisal]
          rw [fibre_prod]
      _ = 𝔼 x ∈ univ, 𝔼 y ∈ univ.fibre U x, ((univ.fibre U x).fibre Z y).surprisal Y (Y y) :=
          (expect_expect_fibre_self (s := univ) U
            fun (t : Finset Ω) x => (t.fibre Z x).surprisal Y (Y x)).symm
      _ = _ := rfl
  have rhs : univ.condEntropy Y U = 𝔼 x ∈ univ, (univ.fibre U x).entropy Y :=
    (expect_expect_fibre_self U fun t x => t.surprisal Y (Y x)).symm
  rw [lhs, rhs]
  exact expect_le_expect fun _ _ => condEntropy_le_entropy

/-- Given a constant, the conditional entropy is the entropy. -/
theorem condEntropy_const (Y : Ω → α') :
    univ.condEntropy Y (fun _ => ()) = univ.entropy Y := by
  have inj := entropy_comp_injective (Γ := Ω) (κ := Y) (g := fun y => ((), y))
    fun _ _ h => (Prod.ext_iff.1 h).2
  rw [condEntropy_eq_sub, show (fun x => ((), Y x)) = (fun y => ((), y)) ∘ Y from rfl, inj]
  have : univ.entropy (fun _ : Ω => ()) = 0 := by
    refine le_antisymm ?_ (entropy_nonneg' _)
    simp [Finset.entropy, surprisal, prob]
  rw [this, sub_zero]

end Bookkeeping

/-! ### Information families: distance and Lipschitz bounds -/

/-- `d(𝓘_κ, 𝓘_κ') ≤ √H(κ' | κ) + √H(κ | κ')`. -/
theorem dist_infoComp_le (κ : Γ → α) (κ' : Γ → β) :
    dist (infoComp X κ) (infoComp X κ') ≤
      √(univ.condEntropy κ' κ) + √(univ.condEntropy κ κ') := by
  have hE := uniform_uniformVariable Γ
  have := dist_info_le_sqrt_add_sqrt (X := X) (hE.dependsOnFinite.comp κ)
    (hE.dependsOnFinite.comp κ')
  rw [← infoComp_apply κ hE, ← infoComp_apply κ' hE, CenteredFamily.dist_apply] at this
  have e1 : entropy (pair (κ ∘ uniformVariable Γ) (κ' ∘ uniformVariable Γ)) =
      univ.entropy fun x => (κ x, κ' x) := hE.entropy_comp (fun x => (κ x, κ' x))
  rw [e1, hE.entropy_comp, hE.entropy_comp] at this
  rw [condEntropy_eq_sub, condEntropy_eq_sub κ' κ, entropy_pair_comm κ' κ]
  exact this

/-- The pairing is Lipschitz in each argument, with constant `√H` of the other. -/
theorem pairing_sub_pairing_le {γ : Type} (κ : Γ → α) (κ'' : Γ → γ) (κ' : Γ → β) :
    pairing X κ κ' - pairing X κ'' κ' ≤
      √(univ.entropy κ') * dist (infoComp X κ) (infoComp X κ'') := by
  have := inner_sub_inner_le (infoComp X κ') (infoComp X κ) (infoComp X κ'')
  rw [inner_comm (infoComp X κ'), inner_comm (infoComp X κ')] at this
  have hn : ‖infoComp X κ'‖ = √(univ.entropy κ') := by
    rw [← norm_infoComp_sq (X := X), Real.sqrt_sq (CatZeroCone.norm_nonneg _)]
  rw [← hn]
  exact this

/-! ### The coding statement -/

/-- The coding statement at rate `R`, see the module docstring. -/
def CodingAt (κ : Γ → α) (κ' : Γ → β) (R : ℝ) : Prop :=
  ∀ ε > 0, ∃ n : ℕ, 0 < n ∧ ∃ (Λ : Type) (_ : Fintype Λ) (_ : Nonempty Λ) (M : ℕ) (_ : NeZero M)
    (ω : (Fin n → Γ) × Λ → Fin M),
    IsBalanced (fun x => (powMap κ n x.1, ω x)) ∧ n * (R - ε) ≤ log M ∧
      univ.condEntropy ω (fun x => powMap κ' n x.1) ≤ n * ε

/-- **The coding lemma**: `CodingAt κ κ' H(κ' | κ)` for every balanced `κ`. -/
def CodingLemma : Prop :=
  ∀ {Δ α β : Type} [Fintype Δ] [Nonempty Δ] (κ : Δ → α) (κ' : Δ → β),
    IsBalanced κ → CodingAt κ κ' (univ.condEntropy κ' κ)

/-! ### Step 3: uniform `Z` -/

/-- The real-variable part of step 3: from `n s + L ≤ n H + √(L c)` with `L ≥ n (R - ε)` and
`c ≤ n ε`, `s ≤ H - R + (|R| + 2) √ε`. -/
theorem le_of_slack {s H R L c n ε : ℝ} (hn : 0 < n) (hε : 0 < ε) (hε1 : ε ≤ 1) (hL0 : 0 ≤ L)
    (hL : n * (R - ε) ≤ L) (hc : c ≤ n * ε) (h : n * s + L ≤ n * H + √(L * c)) :
    s ≤ H - R + (|R| + 2) * √ε := by
  set t := √ε with ht
  have t0 : 0 ≤ t := Real.sqrt_nonneg _
  have tt : t * t = ε := Real.mul_self_sqrt hε.le
  have t1 : t ≤ 1 := by rw [ht]; exact Real.sqrt_le_one.mpr hε1 |>.trans (le_of_eq rfl)
  set x := L / n with hx
  have hLx : L = n * x := by rw [hx]; field_simp
  have x0 : 0 ≤ x := div_nonneg hL0 hn.le
  -- `√(L c) ≤ n t √x ≤ n t (x + 1) / 2`.
  have sx : √x ≤ (x + 1) / 2 := by
    nlinarith [Real.sq_sqrt x0, Real.sqrt_nonneg x, sq_nonneg (√x - 1)]
  have root : √(L * c) ≤ n * t * ((x + 1) / 2) := by
    have c0 : L * c ≤ L * (n * ε) := mul_le_mul_of_nonneg_left hc hL0
    calc √(L * c) ≤ √(L * (n * ε)) := Real.sqrt_le_sqrt c0
      _ = n * (t * √x) := by
          rw [hLx, show n * x * (n * ε) = n ^ 2 * (ε * x) by ring, Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq hn.le, Real.sqrt_mul hε.le]
      _ ≤ n * t * ((x + 1) / 2) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sx t0) hn.le
  have main : s + x ≤ H + t * ((x + 1) / 2) := by
    have h' : n * s + L ≤ n * H + n * t * ((x + 1) / 2) := le_trans h (by linarith [root])
    rw [hLx] at h'
    have : n * (s + x) ≤ n * (H + t * ((x + 1) / 2)) := by nlinarith
    exact le_of_mul_le_mul_left this hn
  have xR : R - ε ≤ x := by
    rw [hx, le_div_iff₀ hn]; linarith
  have absR : -|R| ≤ R := neg_abs_le R
  have et : ε ≤ t := by nlinarith
  have h1 : R * t ≤ |R| * t := mul_le_mul_of_nonneg_right (le_abs_self R) t0
  have h2 : 0 ≤ ε * t := mul_nonneg hε.le t0
  have h3 := mul_le_mul_of_nonneg_left xR (by linarith : (0 : ℝ) ≤ 1 - t / 2)
  nlinarith

/-- `a ≤ b + C t` for all `t ∈ (0, 1]` gives `a ≤ b`. -/
theorem le_of_forall_sqrt {a b C : ℝ} (hC : 0 ≤ C) (h : ∀ ε > 0, ε ≤ 1 → a ≤ b + C * √ε) :
    a ≤ b := by
  by_contra hab
  push Not at hab
  set d := a - b with hd
  have d0 : 0 < d := by linarith
  set t := min 1 (d / (2 * (C + 1))) with htdef
  have t0 : 0 < t := lt_min one_pos (by positivity)
  have t1 : t ≤ 1 := min_le_left _ _
  have hCt : C * t < d := by
    have : t ≤ d / (2 * (C + 1)) := min_le_right _ _
    have : C * t ≤ C * (d / (2 * (C + 1))) := mul_le_mul_of_nonneg_left this hC
    have : C * (d / (2 * (C + 1))) < d := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have := h (t * t) (mul_pos t0 t0) (by nlinarith)
  rw [Real.sqrt_mul_self t0.le] at this
  linarith

/-- **Step 3.** If `κ` is balanced (`Z` uniform) and `CodingAt κ κ' R`, then `s(κ, κ') ≤ H(κ') - R`.
-/
theorem pairing_le_of_codingAt {κ : Γ → α} {κ' : Γ → β} {R : ℝ} (h : CodingAt κ κ' R) :
    pairing X κ κ' ≤ univ.entropy κ' - R := by
  refine le_of_forall_sqrt (C := |R| + 2) (by positivity) fun ε hε hε1 => ?_
  obtain ⟨n, hn, Λ, _, _, M, _, ω, hbal, hrate, hcond⟩ := h ε hε
  let Δ := (Fin n → Γ) × Λ
  let E := uniformVariable Δ
  have hE : Uniform E := uniform_uniformVariable Δ
  let κn : Δ → Fin n → α := fun x => powMap κ n x.1
  let κn' : Δ → Fin n → β := fun x => powMap κ' n x.1
  have hZW : Uniform (pair (κn ∘ E) (ω ∘ E)) := hE.comp hbal
  have slack := inner_info_add_entropy_le_add_sqrt (X := X) hZW.fst hZW.snd hZW.independent
    (hE.dependsOnFinite.comp κn')
  -- Read each term on `Δ`.
  have hs : ⟪info X (κn ∘ E), info X (κn' ∘ E)⟫ = n * pairing X κ κ' := by
    rw [inner_info_comp hE, show κn = powMap κ n ∘ Prod.fst from rfl,
      show κn' = powMap κ' n ∘ Prod.fst from rfl, pairing_comp_balanced isBalanced_fst,
      pairing_powMap]
  have hω : IsBalanced ω := isBalanced_snd.comp hbal
  have hW : entropy (ω ∘ E) = log M := by
    rw [hE.entropy_comp, hω.entropy_eq, Fintype.card_fin]
  have hZ' : entropy (κn' ∘ E) = n * univ.entropy κ' := by
    rw [hE.entropy_comp, show κn' = powMap κ' n ∘ Prod.fst from rfl,
      isBalanced_fst.entropy_comp, entropy_powMap]
  have hJ : entropy (pair (ω ∘ E) (κn' ∘ E)) - entropy (κn' ∘ E) = univ.condEntropy ω κn' := by
    rw [show pair (ω ∘ E) (κn' ∘ E) = (fun x => (ω x, κn' x)) ∘ E from rfl, hE.entropy_comp,
      hE.entropy_comp, entropy_pair_comm, condEntropy_eq_sub]
  rw [hs, hJ, hW, hZ'] at slack
  exact le_of_slack (Nat.cast_pos.2 hn) hε hε1 (Real.log_natCast_nonneg M) hrate hcond slack

/-- Theorem B for uniform `Z`: if `κ` is balanced, `s(κ, κ') ≤ I(κ; κ')`. -/
theorem pairing_le_mutualInfo_of_balanced (coding : CodingLemma) {κ : Γ → α} (hκ : IsBalanced κ)
    (κ' : Γ → β) :
    pairing X κ κ' ≤ univ.entropy κ + univ.entropy κ' - univ.entropy (fun x => (κ x, κ' x)) := by
  have := pairing_le_of_codingAt (X := X) (coding κ κ' hκ)
  rw [condEntropy_eq_sub] at this
  linarith

/-! ### Step 4: any `Z` -/

/-- **Theorem B.** Under the coding lemma, `s(κ, κ') ≤ I(κ; κ') = H(κ) + H(κ') - H(κ, κ')` for all
maps on a finite set. -/
theorem pairing_le_mutualInfo (coding : CodingLemma) (κ : Γ → α) (κ' : Γ → β) :
    pairing X κ κ' ≤ univ.entropy κ + univ.entropy κ' - univ.entropy (fun x => (κ x, κ' x)) := by
  set H := univ.entropy κ
  set H' := univ.entropy κ'
  set I := H + H' - univ.entropy (fun x => (κ x, κ' x))
  have H'0 : 0 ≤ H' := entropy_nonneg' _
  refine le_of_forall_sqrt (C := 1 + √H' * (1 + √2)) (by positivity) fun ε hε hε1 => ?_
  -- A uniform proxy `U = ω` for `n` copies of `Z`.
  have hconst : IsBalanced (fun _ : Γ => ()) :=
    ⟨Γ, id, ⟨fun _ _ h => (Prod.ext_iff.1 h).2, fun p => ⟨p.2, rfl⟩⟩⟩
  obtain ⟨n, hn, Λ, _, _, M, _, ω, hbal, hrate, hcond⟩ := coding (fun _ : Γ => ()) κ hconst ε hε
  rw [condEntropy_const] at hrate
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let Δ := (Fin n → Γ) × Λ
  let Zn : Δ → Fin n → α := fun x => powMap κ n x.1
  let Yn : Δ → Fin n → β := fun x => powMap κ' n x.1
  have hω : IsBalanced ω := isBalanced_snd.comp hbal
  have HU : univ.entropy ω = log M := by rw [hω.entropy_eq, Fintype.card_fin]
  have HZn : univ.entropy Zn = n * H := by
    rw [show Zn = powMap κ n ∘ Prod.fst from rfl, isBalanced_fst.entropy_comp, entropy_powMap]
  have HYn : univ.entropy Yn = n * H' := by
    rw [show Yn = powMap κ' n ∘ Prod.fst from rfl, isBalanced_fst.entropy_comp, entropy_powMap]
  have HZY : univ.entropy (fun x => (Zn x, Yn x)) = n * univ.entropy (fun x => (κ x, κ' x)) := by
    have : (fun x : Δ => (Zn x, Yn x)) =
        (fun v : Fin n → α × β => ((fun i => (v i).1), fun i => (v i).2)) ∘
          powMap (fun x => (κ x, κ' x)) n ∘ Prod.fst := rfl
    rw [this, entropy_comp_injective, isBalanced_fst.entropy_comp, entropy_powMap]
    intro v w h
    funext i
    exact Prod.ext (congrFun (Prod.ext_iff.1 h).1 i) (congrFun (Prod.ext_iff.1 h).2 i)
  -- `H(Zⁿ | U) ≤ 2 n ε` and `H(U | Zⁿ) ≤ n ε`.
  have hUZ : univ.condEntropy ω Zn ≤ n * ε := hcond
  have hZU : univ.condEntropy Zn ω ≤ 2 * (n * ε) := by
    have e1 := condEntropy_eq_sub ω Zn
    have e2 := condEntropy_eq_sub Zn ω
    rw [entropy_pair_comm] at e1
    rw [HU] at e1
    rw [e2, HZn] at hUZ
    linarith
  -- The distance from `𝓘(Zⁿ)` to `𝓘(U)`.
  have hdist : dist (infoComp X Zn) (infoComp X ω) ≤ √(n * ε) + √(2 * (n * ε)) := by
    refine (dist_infoComp_le Zn ω).trans (add_le_add ?_ ?_) <;> exact Real.sqrt_le_sqrt ‹_›
  -- Step 3 for the pair `(U, Yⁿ)`.
  have step3 := pairing_le_mutualInfo_of_balanced (X := X) coding hω Yn
  -- `H(Yⁿ | U) ≥ H(Yⁿ | Zⁿ) - H(U | Zⁿ)`.
  have hYU : univ.condEntropy Yn Zn - univ.condEntropy ω Zn ≤ univ.condEntropy Yn ω := by
    have mono := condEntropy_pair_le Yn ω Zn
    have a := condEntropy_eq_sub (fun x => (ω x, Zn x)) Yn
    have b : univ.entropy (fun x => (Zn x, Yn x)) ≤
        univ.entropy (fun x => ((ω x, Zn x), Yn x)) :=
      entropy_le_of_factorsThrough fun x y h => by
        simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1.2, h.2⟩
    have c := condEntropy_eq_sub Zn ω
    have d := condEntropy_eq_sub Zn Yn
    rw [entropy_pair_comm (fun x => ω x) Zn] at a
    linarith
  have hYZ : univ.condEntropy Yn Zn = n * (univ.entropy (fun x => (κ x, κ' x)) - H) := by
    rw [condEntropy_eq_sub, HZY, HZn]; ring
  -- Assemble.
  have lip := pairing_sub_pairing_le (X := X) Zn ω Yn
  have hs : pairing X Zn Yn = n * pairing X κ κ' := by
    rw [show Zn = powMap κ n ∘ Prod.fst from rfl, show Yn = powMap κ' n ∘ Prod.fst from rfl,
      pairing_comp_balanced isBalanced_fst, pairing_powMap]
  rw [hs, HYn] at lip
  have step3' : pairing X ω Yn ≤ n * I + n * ε := by
    have e := condEntropy_eq_sub ω Yn
    rw [HYn, HU] at step3
    have : pairing X ω Yn ≤ n * H' - univ.condEntropy Yn ω := by
      rw [condEntropy_eq_sub]; linarith
    rw [hYZ] at hYU
    simp only [I]
    nlinarith
  have sq : √(n * H') * (√(n * ε) + √(2 * (n * ε))) = n * (√H' * (1 + √2) * √ε) := by
    rw [Real.sqrt_mul hn'.le, Real.sqrt_mul hn'.le, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
      Real.sqrt_mul hn'.le]
    have : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
    linear_combination (√H' * (√ε + √2 * √ε)) * this
  have total : n * pairing X κ κ' ≤ n * I + n * ε + n * (√H' * (1 + √2) * √ε) := by
    have := mul_le_mul_of_nonneg_left hdist (Real.sqrt_nonneg (n * H'))
    linarith
  have : pairing X κ κ' ≤ I + ε + √H' * (1 + √2) * √ε := by
    have : n * pairing X κ κ' ≤ n * (I + ε + √H' * (1 + √2) * √ε) := by linarith
    exact le_of_mul_le_mul_left this hn'
  have : ε ≤ √ε := by
    have := Real.sqrt_le_sqrt hε1
    rw [Real.sqrt_one] at this
    nlinarith [Real.mul_self_sqrt hε.le, Real.sqrt_nonneg ε]
  nlinarith [Real.sqrt_nonneg H', Real.sqrt_nonneg ε]

/-- **Theorem B for variables.** Under the coding lemma, `⟪𝓘(Z), 𝓘(Z')⟫ ≤ I(Z; Z')` for all local
`Z`, `Z'`. -/
theorem inner_info_le_mutualInfo (coding : CodingLemma) {Z : SampleSpace → α}
    {Z' : SampleSpace → β} (hZ : DependsOnFinite Z) (hZ' : DependsOnFinite Z') :
    ⟪info X Z, info X Z'⟫ ≤ entropy Z + entropy Z' - entropy (pair Z Z') := by
  obtain ⟨I, κ, κ', rfl, rfl⟩ := hZ.exists_eq_comp_pattern_and hZ'
  have hT := uniform_pattern I
  rw [inner_info_comp hT, hT.entropy_comp, hT.entropy_comp,
    show pair (κ ∘ pattern I) (κ' ∘ pattern I) = (fun x => (κ x, κ' x)) ∘ pattern I from rfl,
    hT.entropy_comp]
  exact pairing_le_mutualInfo coding κ κ'

end ModP
