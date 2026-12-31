import OwnAbc.S09DualAmp

/-!
# Step 9, duality part 16: the separating spectral point

Status: **ours** (Mathlib + release *definitions*). Memo `research/own-existence/step9-math.md` §10.

If `S ≴ T` (`T` integral, nonzero), there is a multiplicative, normalised, restriction-monotone, subadditive
functional `φ` on tensors with one alphabet, monotone along `≲` between integral tensors, with `φ T < φ S`.
Amplification gives `η > 0` with `S^m ≴ GHZ_J ⊗ T^m` for `J ≤ e^{ηm}`; the rank functions
`p_m(W) = e^{-ηm} ν_{T^m}(S^m W)` average to `f` with `e^η f(TW) ≤ f(SW)`, and a multiplicative point of the
cone cut out by these relations separates.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace OwnAbc.Step9.Dual
open Finset ArithmeticProofFramework

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `≲` between integral objects, as cone relations. -/
def relSet (V : Type) [Fintype V] [DecidableEq V] : Set (ℝ × Ob V × ℝ × Ob V) :=
  {r | ∃ S T : Ob V, Integral (X := fun _ => T.X) T.f ∧
    MemExpCondition memC (X := fun _ => S.X) (Y := fun _ => T.X) S.f T.f ∧ r = (1, S, 1, T)}

theorem one_rs [Nonempty V] {T : Ob V} (h0 : T.f ≠ 0) : (1 : Ob V).Rs T := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨t, ht⟩ := Function.ne_iff.1 h0
  exact rs_unit (Y := fun _ => T.X) v₀ ht

/-- **The separating spectral point.** -/
theorem spectral [Nonempty V] (S T : Ob V) (hT : Integral (X := fun _ => T.X) T.f) (h0 : T.f ≠ 0)
    (h : ¬MemExpCondition memC (X := fun _ => S.X) (Y := fun _ => T.X) S.f T.f) :
    ∃ φ : Ob V → ℝ, Pt φ ∧ φ 1 = 1 ∧ (∀ A B, φ (A * B) = φ A * φ B) ∧ φ T < φ S ∧
      ∀ S' T' : Ob V, Integral (X := fun _ => T'.X) T'.f →
        MemExpCondition memC (X := fun _ => S'.X) (Y := fun _ => T'.X) S'.f T'.f → φ S' ≤ φ T' := by
  obtain ⟨η, hη, hfar⟩ : ∃ η : ℝ, 0 < η ∧ ∀ m J : ℕ, 0 < m → (J : ℝ) ≤ Real.exp (η * m) →
      ¬MemExpCondition memC (tensorPower (X := fun _ => S.X) m S.f)
        (tensorKroneckerProduct (ghz V J) (tensorPower (X := fun _ => T.X) m T.f)) := by
    by_contra hc
    push Not at hc
    exact h (amp hT h0 hc)
  have hFC := (fcone_pt (V := V)).restrict (relSet V)
  have hnu : ∀ m, (fun W => nu (tensorPower (X := fun _ => T.X) m T.f) W) ∈
      {f ∈ {ψ : Ob V → ℝ | Pt ψ} | ∀ r ∈ relSet V, ∀ U, r.1 * f (r.2.1 * U) ≤ r.2.2.1 * f (r.2.2.2 * U)} :=
    fun m => by
      obtain ⟨y, hy⟩ := tensorPower_ne_zero (Y := fun _ => T.X) h0 m
      refine ⟨pt_nu (integral_pow hT m) hy, ?_⟩
      rintro _ ⟨S', T', hT', hST, rfl⟩ U
      simp only [one_mul]
      exact nu_rel (integral_pow hT m) hy hT' hST U
  set p : ℕ → Ob V → ℝ := fun m =>
    (Real.exp η ^ m)⁻¹ • fun W => nu (tensorPower (X := fun _ => T.X) m T.f) (obPow m S * W) with hp_def
  have hp : ∀ m, p m ∈ _ := fun m => hFC.smul _ (hFC.tr _ (hnu m) _) _ (by positivity)
  have h1 : ∀ m, 1 ≤ p (m + 1) 1 := fun m => by
    obtain ⟨y, hy⟩ := tensorPower_ne_zero (Y := fun _ => T.X) h0 (m + 1)
    obtain ⟨J, e, hJ⟩ := nu_spec (integral_pow hT (m + 1)) hy (obPow (m + 1) S * 1)
    simp only [hp_def, Pi.smul_apply, smul_eq_mul]
    rw [e, le_inv_mul_iff₀ (by positivity), mul_one, ← Real.exp_nat_mul]
    by_contra hc
    push Not at hc
    refine hfar (m + 1) J m.succ_pos (by rw [mul_comm]; exact_mod_cast hc.le) ?_
    have r : (obPow (m + 1) S).Rs (obPow (m + 1) S * 1) :=
      Ob.rs_reindex (fun a => (a, ())) fun x => by
        show _ = _ * 1
        rw [mul_one]
        rfl
    exact mem_of_rs_mem (integral_kron (integral_ghz J) (integral_pow hT (m + 1))) r hJ
  have step : ∀ m W, Real.exp η * p (m + 1) (T * W) ≤ p m (S * W) := fun m W => by
    simp only [hp_def, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, show Real.exp η * (Real.exp η ^ (m + 1))⁻¹ = (Real.exp η ^ m)⁻¹ by
      rw [pow_succ]; field_simp]
    exact mul_le_mul_of_nonneg_left (nu_step hT h0 m W) (by positivity)
  obtain ⟨f, hf, f1, hR⟩ := hFC.average S T (Real.exp_pos η).le p hp h1 step
  have hFC2 := hFC.restrict {(Real.exp η, T, 1, S)}
  have hf2 : f ∈ {g ∈ {f ∈ {ψ : Ob V → ℝ | Pt ψ} | ∀ r ∈ relSet V, ∀ U, r.1 * f (r.2.1 * U) ≤
      r.2.2.1 * f (r.2.2.2 * U)} | ∀ r ∈ ({(Real.exp η, T, 1, S)} : Set (ℝ × Ob V × ℝ × Ob V)), ∀ U,
        r.1 * g (r.2.1 * U) ≤ r.2.2.1 * g (r.2.2.2 * U)} := by
    refine ⟨hf, fun r hr U => ?_⟩
    rw [Set.mem_singleton_iff] at hr
    subst hr
    simpa using hR U
  obtain ⟨g, hg, g1, gmul⟩ := hFC2.mult hf2 f1
  have hPt : Pt g := hg.1.1
  have gone : ∀ A, g (A * 1) = g A := fun A => hFC2.one g hg A
  refine ⟨g, hPt, g1, gmul, ?_, fun S' T' hT' hST => ?_⟩
  · have hT1 : 1 ≤ g T := by
      rw [← g1]
      exact hPt.mono _ _ (one_rs h0)
    have := hg.2 _ rfl 1
    simp only [gone, one_mul] at this
    have he : 1 < Real.exp η := Real.one_lt_exp_iff.2 hη
    nlinarith
  · have := hg.1.2 _ ⟨S', T', hT', hST, rfl⟩ 1
    simpa [gone] using this

end OwnAbc.Step9.Dual
