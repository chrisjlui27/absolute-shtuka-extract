import PairingBound.Slack

/-!
# The pairing of information families tensorises

For maps `κ : Γ → α` and `κ' : Γ → β` on a finite set `Γ` write `s(κ, κ') = ⟪𝓘_κ, 𝓘_κ'⟫` for the
inner product of the information families `E ↦ 𝓘(κ E)` and `E ↦ 𝓘(κ' E)` (`infoComp`). This is
`⟪𝓘(Z), 𝓘(Z')⟫` for `Z = κ E`, `Z' = κ' E` and any uniform `E` (`inner_info_comp`), so it depends only
on the joint law of `(Z, Z')`.

* `infoComp_prodMap`: on `Γ × Δ`, the family of `κ × λ` is the independent sum of the families.
* `inner_infoComp_pow`: for `n` independent copies, `s(κⁿ, κ'ⁿ) = n s(κ, κ')`.
* `entropy_pow`: `H(κⁿ) = n H(κ)`, read off from the cone (`‖𝓘_κ‖² = H(κ)`).
* `inner_infoComp_comp_balanced`: pulling back along a balanced map does not change `s`.
-/

open Function Finset Real Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace ModP

variable {X : Type*} [CatZeroCone X] [EntropyCone X]
variable {Γ Δ : Type} [Fintype Γ] [Nonempty Γ] [Fintype Δ] [Nonempty Δ] {α β : Type}

/-- The `n`-fold power of a map: apply it at every coordinate. -/
def powMap (κ : Γ → α) (n : ℕ) : (Fin n → Γ) → Fin n → α := fun x i => κ (x i)

/-- The pairing of the information families of two maps on `Γ`. -/
noncomputable def pairing (X : Type*) [CatZeroCone X] [EntropyCone X] (κ : Γ → α) (κ' : Γ → β) :
    ℝ :=
  ⟪infoComp X κ, infoComp X κ'⟫

theorem inner_info_comp {E : SampleSpace → Γ} (hE : Uniform E) (κ : Γ → α) (κ' : Γ → β) :
    ⟪info X (κ ∘ E), info X (κ' ∘ E)⟫ = pairing X κ κ' := by
  rw [← infoComp_apply κ hE, ← infoComp_apply κ' hE, CenteredFamily.inner_apply]
  rfl

theorem pairing_self (κ : Γ → α) : pairing X κ κ = univ.entropy κ := by
  rw [pairing, inner_self, norm_infoComp_sq]

/-- The family of a product map is the independent sum of the families. -/
theorem infoComp_prodMap (κ : Γ → α) (l : Δ → β) :
    infoComp X (Prod.map κ l) = (infoComp X κ).prod (infoComp X l) := by
  obtain ⟨E, D, h⟩ := exists_uniform_pair Γ Δ
  refine CenteredFamily.eq_of_apply_eq (pair E D) ?_
  rw [CenteredFamily.prod_pair h, infoComp_apply _ h, infoComp_apply _ h.fst,
    infoComp_apply _ h.snd]
  exact info_pair (h.independent.comp κ l)

/-- Pulling back along a balanced map does not change the pairing. -/
theorem pairing_comp_balanced {f : Δ → Γ} (hf : IsBalanced f) (κ : Γ → α) (κ' : Γ → β) :
    pairing X (κ ∘ f) (κ' ∘ f) = pairing X κ κ' := by
  rw [pairing, pairing, ← infoComp_comap hf, ← infoComp_comap hf]
  exact (CenteredFamily.isConeEmbedding_comap f hf).map_inner _ _

/-- An injective relabelling of the values does not change the pairing. -/
theorem pairing_comp_injective {α' β' : Type} {κ : Γ → α} {κ' : Γ → β} {g : α → α'}
    {g' : β → β'} (hg : Injective g) (hg' : Injective g') :
    pairing X (g ∘ κ) (g' ∘ κ') = pairing X κ κ' := by
  rw [pairing, pairing, infoComp_comp_of_injective hg, infoComp_comp_of_injective hg']

/-- The pairing adds over independent factors. -/
theorem pairing_prodMap {α' β' : Type} (κ : Γ → α) (κ' : Γ → β) (l : Δ → α') (l' : Δ → β') :
    pairing X (Prod.map κ l) (Prod.map κ' l') = pairing X κ κ' + pairing X l l' := by
  rw [pairing, infoComp_prodMap, infoComp_prodMap, CenteredFamily.inner_prod]
  rfl

theorem pairing_of_subsingleton [Subsingleton α] (κ : Γ → α) (κ' : Γ → β) :
    pairing X κ κ' = 0 := by
  have : infoComp X κ = 0 := by
    obtain ⟨E, D, h⟩ := exists_uniform_pair Γ Γ
    refine CenteredFamily.eq_of_apply_eq E ?_
    rw [infoComp_apply _ h.fst, info_const fun _ _ => Subsingleton.elim _ _]
    exact (CenteredFamily.zero_apply E).symm
  rw [pairing, this, CatZeroCone.inner_zero_left]

/-- **Tensorisation.** `n` independent copies pair to `n` times the pairing. -/
theorem pairing_powMap (κ : Γ → α) (κ' : Γ → β) (n : ℕ) :
    pairing X (powMap κ n) (powMap κ' n) = n * pairing X κ κ' := by
  induction n with
  | zero => simp [pairing_of_subsingleton]
  | succ n ih =>
    let e : (Fin (n + 1) → Γ) ≃ Γ × (Fin n → Γ) := (Fin.consEquiv fun _ => Γ).symm
    have hκ : powMap κ (n + 1) = Fin.consEquiv (fun _ => α) ∘ Prod.map κ (powMap κ n) ∘ e := by
      funext x i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [powMap, e, Fin.consEquiv, Fin.tail]
    have hκ' : powMap κ' (n + 1) = Fin.consEquiv (fun _ => β) ∘ Prod.map κ' (powMap κ' n) ∘ e := by
      funext x i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [powMap, e, Fin.consEquiv, Fin.tail]
    rw [hκ, hκ', ← comp_assoc, ← comp_assoc,
      pairing_comp_balanced (.of_bijective e.bijective),
      pairing_comp_injective (Equiv.injective _) (Equiv.injective _), pairing_prodMap, ih]
    push_cast
    ring

omit [Nonempty Γ] in
/-- An injective relabelling of the values does not change the entropy. -/
theorem entropy_comp_injective {α' : Type} {κ : Γ → α} {g : α → α'} (hg : Injective g) :
    univ.entropy (g ∘ κ) = univ.entropy κ :=
  le_antisymm (entropy_le_of_factorsThrough fun _ _ h => congrArg g h)
    (entropy_le_of_factorsThrough fun _ _ h => hg h)

/-- The entropy of `n` independent copies. -/
theorem entropy_powMap (κ : Γ → α) (n : ℕ) :
    univ.entropy (powMap κ n) = n * univ.entropy κ := by
  induction n with
  | zero =>
    have : univ.entropy (powMap κ 0) = 0 := by
      have := entropy_le_of_factorsThrough (s := (univ : Finset (Fin 0 → Γ)))
        (X := fun _ => ()) (Y := powMap κ 0) fun _ _ _ => Subsingleton.elim _ _
      refine le_antisymm (this.trans ?_) ?_
      · simp [Finset.entropy, surprisal, prob]
      · exact expect_nonneg fun _ _ => surprisal_nonneg _
    rw [this, Nat.cast_zero, zero_mul]
  | succ n ih =>
    let e : (Fin (n + 1) → Γ) ≃ Γ × (Fin n → Γ) := (Fin.consEquiv fun _ => Γ).symm
    have hκ : powMap κ (n + 1) = Fin.consEquiv (fun _ => α) ∘ Prod.map κ (powMap κ n) ∘ e := by
      funext x i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [powMap, e, Fin.consEquiv, Fin.tail]
    rw [hκ, entropy_comp_injective (Equiv.injective _),
      (IsBalanced.of_bijective e.bijective).entropy_comp, entropy_prodMap,
      show (fun p : Γ × (Fin n → Γ) => κ p.1) = κ ∘ Prod.fst from rfl,
      show (fun p : Γ × (Fin n → Γ) => powMap κ n p.2) = powMap κ n ∘ Prod.snd from rfl,
      isBalanced_fst.entropy_comp, isBalanced_snd.entropy_comp, ih]
    push_cast
    ring

end ModP
