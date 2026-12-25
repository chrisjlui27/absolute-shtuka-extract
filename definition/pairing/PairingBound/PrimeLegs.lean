import PairingBound
import PairingBound.InfoTheory.CodingLemma

/-!
# Prime legs are orthogonal in the information layer

Two local variables with zero mutual information have orthogonal information points:
`⟪𝓘(Z), 𝓘(Z')⟫ = 0`. The upper bound is Theorem B (`inner_info_le_mutualInfo'`); the lower bound
is the Cauchy–Schwarz bound `entropy_mul_sub_sqrt_le`, whose left side vanishes at independence.

Instance (Chinese remainder theorem): for `U` uniform on `ZMod (m * n)` with `m`, `n` coprime, the
legs `U mod m` and `U mod n` have zero mutual information, so their information points are
orthogonal and `‖𝓘(U)‖² = ‖𝓘(U mod m)‖² + ‖𝓘(U mod n)‖²`. Iterating over the prime-power factors of
`N`, the information point of a uniform residue mod `N` splits into mutually orthogonal prime legs
whose squared norms are `v_p(N) · log p`; the squared norms add up to `log N`. In words: the layer
is flat across primes, and the product formula `log N = Σ v_p(N) log p` is Pythagoras.
-/

open Function Finset Real Discrete CatZeroCone
open Fintype (card)
open scoped RealInnerProductSpace

namespace ModP

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {α β : Type}

/-- **Zero mutual information ⇒ orthogonal information points.** -/
theorem inner_info_eq_zero_of_mutualInfo_eq_zero {Z : SampleSpace → α} {Z' : SampleSpace → β}
    (hZ : DependsOnFinite Z) (hZ' : DependsOnFinite Z')
    (h : entropy (pair Z Z') = entropy Z + entropy Z') :
    ⟪info X Z, info X Z'⟫ = 0 := by
  have up := inner_info_le_mutualInfo' (X := X) hZ hZ'
  have low := entropy_mul_sub_sqrt_le (X := X) hZ hZ'
  have h0 : 0 ≤ entropy Z := by rw [← norm_info_sq (X := X) hZ]; positivity
  have h0' : 0 ≤ entropy Z' := by rw [← norm_info_sq (X := X) hZ']; positivity
  rw [h] at low up
  have hsq : entropy Z * (entropy Z + entropy Z' - entropy Z) *
      (entropy Z' * (entropy Z + entropy Z' - entropy Z')) = (entropy Z * entropy Z') ^ 2 := by
    ring
  rw [hsq, Real.sqrt_sq (mul_nonneg h0 h0'), sub_self] at low
  rcases (add_nonneg h0 h0').lt_or_eq with hJ | hJ
  · have : 0 ≤ ⟪info X Z, info X Z'⟫ := nonneg_of_mul_nonneg_right (by linarith) hJ
    linarith
  · have hz : entropy Z = 0 := by linarith
    have hn : ‖info X Z‖ = 0 := by
      have := norm_info_sq (X := X) hZ
      rw [hz] at this
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    rw [CatZeroCone.norm_eq_zero.1 hn, CatZeroCone.inner_zero_left]

/-- Pythagoras for independent legs: `‖𝓘(Z, Z')‖² = ‖𝓘(Z)‖² + ‖𝓘(Z')‖²`. -/
theorem norm_info_pair_sq_of_mutualInfo_eq_zero {Z : SampleSpace → α} {Z' : SampleSpace → β}
    (hZ : DependsOnFinite Z) (hZ' : DependsOnFinite Z')
    (h : entropy (pair Z Z') = entropy Z + entropy Z') :
    ‖info X (pair Z Z')‖ ^ 2 = ‖info X Z‖ ^ 2 + ‖info X Z'‖ ^ 2 := by
  rw [norm_info_sq hZ, norm_info_sq hZ', norm_info_sq (hZ.prodMk hZ'), h]

section CRT

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- The entropy of a uniform variable on a finite type is `log` of its size. -/
theorem entropy_uniform_eq {Γ : Type} [Fintype Γ] [Nonempty Γ] {U : SampleSpace → Γ}
    (hU : Uniform U) : entropy U = log (card Γ) := by
  have := hU.entropy_comp id
  rw [show (id ∘ U) = U from rfl] at this
  rw [this]
  unfold Finset.entropy
  have : ∀ ω ∈ (univ : Finset Γ), (univ : Finset Γ).surprisal id (id ω) = log #(univ : Finset Γ) :=
    fun ω hω => surprisal_id hω
  rw [Finset.expect_congr rfl this, Finset.expect_const univ_nonempty, card_univ]

/-- **CRT legs have zero mutual information.** For `U` uniform on `ZMod (m * n)` with `m`, `n`
coprime, `H(U mod m, U mod n) = H(U mod m) + H(U mod n)`. -/
theorem entropy_crt_legs (hmn : m.Coprime n) {U : SampleSpace → ZMod (m * n)} (hU : Uniform U)
    (hloc : DependsOnFinite U) :
    entropy (pair (ZMod.castHom (dvd_mul_right m n) (ZMod m) ∘ U)
        (ZMod.castHom (dvd_mul_left n m) (ZMod n) ∘ U)) =
      entropy (ZMod.castHom (dvd_mul_right m n) (ZMod m) ∘ U) +
        entropy (ZMod.castHom (dvd_mul_left n m) (ZMod n) ∘ U) := by
  set f := ZMod.castHom (dvd_mul_right m n) (ZMod m)
  set g := ZMod.castHom (dvd_mul_left n m) (ZMod n)
  have hpair : pair (f ∘ U) (g ∘ U) = (ZMod.chineseRemainder hmn) ∘ U := by
    funext ω
    simp only [pair, comp_apply, f, g]
    ext <;> simp [ZMod.chineseRemainder]
  have hU1 : entropy U ≤ entropy (pair (f ∘ U) (g ∘ U)) := by
    rw [hpair]
    refine entropy_le_of_factorsThrough (hloc.comp _) fun a b hab => ?_
    exact (ZMod.chineseRemainder hmn).injective hab
  have hsub := entropy_pair_le (hloc.comp f) (hloc.comp g)
  have hf : entropy (f ∘ U) ≤ log m := by
    rw [hU.entropy_comp]
    calc _ ≤ log #(univ : Finset (ZMod m)) :=
          entropy_le_log_card univ_nonempty (t := univ) fun _ _ => mem_univ _
      _ = log m := by rw [card_univ, ZMod.card]
  have hg : entropy (g ∘ U) ≤ log n := by
    rw [hU.entropy_comp]
    calc _ ≤ log #(univ : Finset (ZMod n)) :=
          entropy_le_log_card univ_nonempty (t := univ) fun _ _ => mem_univ _
      _ = log n := by rw [card_univ, ZMod.card]
  have hEU : entropy U = log m + log n := by
    rw [entropy_uniform_eq hU, ZMod.card, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast NeZero.ne m) (by exact_mod_cast NeZero.ne n)]
  linarith

/-- **Primes are orthogonal in the information layer.** For `U` uniform on `ZMod (m * n)` with
`m`, `n` coprime, `⟪𝓘(U mod m), 𝓘(U mod n)⟫ = 0`. -/
theorem inner_info_crt_legs (hmn : m.Coprime n) {U : SampleSpace → ZMod (m * n)}
    (hU : Uniform U) (hloc : DependsOnFinite U) :
    ⟪info X (ZMod.castHom (dvd_mul_right m n) (ZMod m) ∘ U),
      info X (ZMod.castHom (dvd_mul_left n m) (ZMod n) ∘ U)⟫ = 0 :=
  inner_info_eq_zero_of_mutualInfo_eq_zero (hloc.comp _) (hloc.comp _)
    (entropy_crt_legs hmn hU hloc)

end CRT

section Synergy

/-- Two functions of a uniform variable that jointly determine it, on a set whose size is the
product of the sizes of their codomains, have zero mutual information. -/
theorem entropy_pair_eq_of_injective {Γ α β : Type} [Fintype Γ] [Nonempty Γ] [Fintype α]
    [Nonempty α] [Fintype β] [Nonempty β] {U : SampleSpace → Γ} (hU : Uniform U)
    (hloc : DependsOnFinite U) (f : Γ → α) (g : Γ → β)
    (hinj : Injective fun x => (f x, g x)) (hcard : card Γ = card α * card β) :
    entropy (pair (f ∘ U) (g ∘ U)) = entropy (f ∘ U) + entropy (g ∘ U) := by
  have hU1 : entropy U ≤ entropy (pair (f ∘ U) (g ∘ U)) :=
    entropy_le_of_factorsThrough ((hloc.comp f).prodMk (hloc.comp g)) fun a b hab =>
      hinj (by simpa [pair] using hab)
  have hsub := entropy_pair_le (hloc.comp f) (hloc.comp g)
  have hf : entropy (f ∘ U) ≤ log (card α) := by
    rw [hU.entropy_comp]
    calc _ ≤ log #(univ : Finset α) :=
          entropy_le_log_card univ_nonempty (t := univ) fun _ _ => mem_univ _
      _ = _ := by rw [card_univ]
  have hg : entropy (g ∘ U) ≤ log (card β) := by
    rw [hU.entropy_comp]
    calc _ ≤ log #(univ : Finset β) :=
          entropy_le_log_card univ_nonempty (t := univ) fun _ _ => mem_univ _
      _ = _ := by rw [card_univ]
  have hEU : entropy U = log (card α) + log (card β) := by
    rw [entropy_uniform_eq hU, hcard, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast Fintype.card_ne_zero) (by exact_mod_cast Fintype.card_ne_zero)]
  linarith

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- **The addition triple is pure synergy.** For `(A, B)` uniform on `G × G` and `C = A + B`:
the three legs are pairwise orthogonal in the information layer, yet any two of them have the
same information point. (So the layer's sum `∔` cannot cancel: `𝓘(A) ∔ 𝓘(B) = 𝓘(A) ∔ 𝓘(C)` with
`𝓘(B) ≠ 𝓘(C)` when `G` is nontrivial.) At `G = ZMod p` this is `a + b = c` at one prime. -/
theorem addition_triple_synergy {U : SampleSpace → G × G} (hU : Uniform U)
    (hloc : DependsOnFinite U) :
    ⟪info X (Prod.fst ∘ U), info X (Prod.snd ∘ U)⟫ = 0 ∧
    ⟪info X (Prod.fst ∘ U), info X ((fun x : G × G => x.1 + x.2) ∘ U)⟫ = 0 ∧
    ⟪info X (Prod.snd ∘ U), info X ((fun x : G × G => x.1 + x.2) ∘ U)⟫ = 0 ∧
    info X (pair (Prod.fst ∘ U) (Prod.snd ∘ U)) =
      info X (pair (Prod.fst ∘ U) ((fun x : G × G => x.1 + x.2) ∘ U)) ∧
    info X (pair (Prod.snd ∘ U) ((fun x : G × G => x.1 + x.2) ∘ U)) =
      info X (pair (Prod.fst ∘ U) ((fun x : G × G => x.1 + x.2) ∘ U)) := by
  have hc : card (G × G) = card G * card G := Fintype.card_prod G G
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine inner_info_eq_zero_of_mutualInfo_eq_zero (hloc.comp _) (hloc.comp _) ?_
    exact entropy_pair_eq_of_injective hU hloc Prod.fst Prod.snd
      (fun x y h => by simpa using h) hc
  · refine inner_info_eq_zero_of_mutualInfo_eq_zero (hloc.comp _) (hloc.comp _) ?_
    refine entropy_pair_eq_of_injective hU hloc Prod.fst (fun x : G × G => x.1 + x.2)
      (fun x y h => ?_) hc
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by simpa [h.1] using h.2)
  · refine inner_info_eq_zero_of_mutualInfo_eq_zero (hloc.comp _) (hloc.comp _) ?_
    refine entropy_pair_eq_of_injective hU hloc Prod.snd (fun x : G × G => x.1 + x.2)
      (fun x y h => ?_) hc
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by simpa [h.1] using h.2) h.1
  · refine info_congr (Setoid.ext fun ω ω' => ?_)
    simp only [Setoid.ker_def, pair, comp_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1, h2]⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1] at h2; exact add_left_cancel h2⟩
  · refine info_congr (Setoid.ext fun ω ω' => ?_)
    simp only [Setoid.ker_def, pair, comp_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨?_, h2⟩; rw [h1] at h2; exact add_right_cancel h2
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h1] at h2; exact add_left_cancel h2, h2⟩

end Synergy

end ModP
