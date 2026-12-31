import Mathlib

/-!
# Lemma 6.4.1: a maximal monoid gives an additive function (ours, Mathlib only)

Let `V` be an abelian group and `P ⊆ V × ℝ` an additive submonoid with
* (no free gain) `(0, t) ∈ P → t ≤ 0`,
* (every class is reached) `∀ v, ∃ t, (v, t) ∈ P`.
Then some additive `f : V → ℝ` has `t ≤ f v` for every `(v, t) ∈ P`.

Proof (human-proof-6-11 §6.4, Lemma 6.4.1): Zorn gives a maximal `M ⊇ P` without free gain; maximality makes
`x ∈ M ∨ −x ∈ M` for every `x`; `f v = sup {t | (v, t) ∈ M}` is then additive.
-/

namespace Step6Map.Own

variable {V : Type*} [AddCommGroup V]

/-- Submonoids with no free gain. -/
def NoFreeGain (M : AddSubmonoid (V × ℝ)) : Prop := ∀ t : ℝ, ((0 : V), t) ∈ M → t ≤ 0

theorem exists_maximal_noFreeGain (P : AddSubmonoid (V × ℝ)) (hP : NoFreeGain P) :
    ∃ M, P ≤ M ∧ NoFreeGain M ∧ ∀ M', M ≤ M' → NoFreeGain M' → M' ≤ M := by
  obtain ⟨M, hPM, hmax⟩ := zorn_le_nonempty₀ {M : AddSubmonoid (V × ℝ) | NoFreeGain M} (fun C hC hch N hN => by
    refine ⟨sSup C, fun t ht => ?_, fun _ hz => le_sSup hz⟩
    obtain ⟨M, hM, htM⟩ := (AddSubmonoid.mem_sSup_of_directedOn ⟨N, hN⟩ hch.directedOn).1 ht
    exact hC hM t htM) P hP
  exact ⟨M, hPM, hmax.1, fun M' hle h' => hmax.2 h' hle⟩

/-- In a maximal monoid without free gain, `x` or `−x` belongs. -/
theorem mem_or_neg_mem {M : AddSubmonoid (V × ℝ)} (hM : NoFreeGain M)
    (hmax : ∀ M', M ≤ M' → NoFreeGain M' → M' ≤ M) (x : V × ℝ) : x ∈ M ∨ -x ∈ M := by
  -- if `y ∉ M`, then some `s ∈ M`, `k ≥ 1`, `ε > 0` have `s + k • y = (0, ε)`
  have gain : ∀ y, y ∉ M → ∃ s ∈ M, ∃ k : ℕ, 0 < k ∧ ∃ ε : ℝ, 0 < ε ∧ s + k • y = ((0 : V), ε) := by
    intro y hy
    by_contra hno
    push Not at hno
    have hfree : NoFreeGain (M ⊔ AddSubmonoid.closure {y}) := by
      intro t ht
      obtain ⟨s, hs, z, hz, e⟩ := AddSubmonoid.mem_sup.1 ht
      obtain ⟨k, rfl⟩ := AddSubmonoid.mem_closure_singleton.1 hz
      by_contra htpos
      push Not at htpos
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [zero_smul, add_zero] at e
        exact absurd (hM t (e ▸ hs)) (not_le.2 htpos)
      · exact hno s hs k hk t htpos e
    exact hy (hmax _ le_sup_left hfree (le_sup_right (a := M) (AddSubmonoid.subset_closure (Set.mem_singleton y))))
  by_contra h
  push Not at h
  obtain ⟨s, hs, k, hk, ε, hε, e⟩ := gain x h.1
  obtain ⟨s', hs', k', hk', ε', hε', e'⟩ := gain (-x) h.2
  have hmem : k' • s + k • s' ∈ M := add_mem (AddSubmonoid.nsmul_mem _ hs _) (AddSubmonoid.nsmul_mem _ hs' _)
  have hval : k' • s + k • s' = ((0 : V), (k' : ℝ) * ε + k * ε') := by
    have e₁ : s = ((0 : V), ε) - k • x := eq_sub_of_add_eq e
    have e₂ : s' = ((0 : V), ε') - k' • (-x) := eq_sub_of_add_eq e'
    rw [e₁, e₂]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_sub, smul_neg, smul_zero, Prod.fst_neg, zero_sub]
      rw [smul_smul, smul_smul, mul_comm]; abel
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_sub, smul_neg, nsmul_eq_mul, Prod.snd_neg]
      ring
  have := hM _ (hval ▸ hmem)
  have : (0 : ℝ) < (k' : ℝ) * ε + k * ε' := by positivity
  linarith

/-- **Lemma 6.4.1.** -/
theorem exists_addMonoidHom_of_noFreeGain (P : AddSubmonoid (V × ℝ)) (hP : NoFreeGain P)
    (hreach : ∀ v, ∃ t, (v, t) ∈ P) : ∃ f : V →+ ℝ, ∀ p ∈ P, p.2 ≤ f p.1 := by
  obtain ⟨M, hPM, hM, hmax⟩ := exists_maximal_noFreeGain P hP
  let T : V → Set ℝ := fun v => {t | (v, t) ∈ M}
  have memT : ∀ v t, t ∈ T v ↔ (v, t) ∈ M := fun _ _ => Iff.rfl
  have hne : ∀ v, (T v).Nonempty := fun v => (hreach v).imp fun t ht => hPM ht
  -- `t + t' ≤ 0` whenever `(v, t)` and `(−v, t')` lie in `M`
  have hpair : ∀ v t t', t ∈ T v → t' ∈ T (-v) → t + t' ≤ 0 := fun v t t' ht ht' =>
    hM _ (by simpa using add_mem ((memT _ _).1 ht) ((memT _ _).1 ht'))
  have hbdd : ∀ v, BddAbove (T v) := fun v => by
    obtain ⟨t', ht'⟩ := hne (-v)
    exact ⟨-t', fun t ht => by linarith [hpair v t t' ht ht']⟩
  let top : V → ℝ := fun v => sSup (T v)
  have le_top : ∀ v t, t ∈ T v → t ≤ top v := fun v t ht => le_csSup (hbdd v) ht
  have superadd : ∀ v w, top v + top w ≤ top (v + w) := by
    intro v w
    have : ∀ u ∈ T w, top v ≤ top (v + w) - u := fun u hu =>
      csSup_le (hne v) fun t ht => by
        have := le_top (v + w) (t + u) ((memT _ _).2 (by simpa using add_mem ((memT _ _).1 ht) ((memT _ _).1 hu)))
        linarith
    have : top w ≤ top (v + w) - top v := csSup_le (hne w) fun u hu => by linarith [this u hu]
    linarith
  have neg_le : ∀ v, top v + top (-v) ≤ 0 := by
    intro v
    have : ∀ t' ∈ T (-v), top v ≤ -t' := fun t' ht' =>
      csSup_le (hne v) fun t ht => by linarith [hpair v t t' ht ht']
    have : top (-v) ≤ -top v := csSup_le (hne (-v)) fun t' ht' => by linarith [this t' ht']
    linarith
  have neg_ge : ∀ v, -top v ≤ top (-v) := by
    intro v
    have key : ∀ t, top v < t → -t ≤ top (-v) := fun t ht => by
      rcases mem_or_neg_mem hM hmax (v, t) with h | h
      · exact absurd (le_top v t ((memT _ _).2 h)) (not_le.2 ht)
      · exact le_top (-v) (-t) ((memT _ _).2 (by simpa using h))
    have : -top (-v) ≤ top v := le_of_forall_gt_imp_ge_of_dense fun t ht => by linarith [key t ht]
    linarith
  have hneg : ∀ v, top (-v) = -top v := fun v => le_antisymm (by linarith [neg_le v]) (neg_ge v)
  have hadd : ∀ v w, top (v + w) = top v + top w := fun v w => by
    have := superadd (-v) (-w)
    rw [← neg_add, hneg, hneg, hneg] at this
    linarith [superadd v w]
  refine ⟨AddMonoidHom.mk' top hadd, fun p hp => ?_⟩
  exact le_top p.1 p.2 ((memT _ _).2 (hPM hp))

end Step6Map.Own
