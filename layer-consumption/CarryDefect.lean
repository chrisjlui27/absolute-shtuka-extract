import New.ModP.SpectralMeasure.Orbit.Scalars

/-!
# The additivity defect of the layer's torus is the image of a Witt carry

`ModP.SpectralMeasure.exists_isTeichmullerAction` extracts from the digit filtrations of a Gaussian
model modulo `p` a multiplicative map `f : Kˣ → End 𝒳`, proves `(f s + f t - 1) ^ n = 0` whenever
`s + t = 1` (`pow_eq_zero_of_add_eq_one`), and extends `[t] ↦ f t` to a ring map `θ` on `W(K)`
(`WittVector.exists_ringHom_teichmuller`). The lemmas below record what that says about the failure
of `f` to be additive: it is `θ` of the Witt vector `[s] + [t] - [s + t]`, whose coordinate `0`
vanishes, i.e. of a carry.
-/

open WittVector

variable {p : ℕ} [Fact p.Prime] {K E : Type*} [Field K] [Ring E]

/-- The Witt vector `[s] + [t] - [s + t]` has coordinate `0` equal to zero: it is a pure carry. -/
theorem WittVector.coeff_zero_teichmuller_add_sub (s t : K) :
    (teichmuller p s + teichmuller p t - teichmuller p (s + t)).coeff 0 = 0 := by
  show WittVector.constantCoeff
    (teichmuller p s + teichmuller p t - teichmuller p (s + t)) = 0
  rw [RingHom.map_sub, RingHom.map_add]
  simp [WittVector.constantCoeff_apply, teichmuller_coeff_zero]

/-- If a ring map `θ` on `W(K)` has the Teichmüller values `f`, the additivity defect of `f` is the
image of the carry. -/
theorem defect_eq_map_carry (θ : WittVector p K →+* E) (f : Kˣ →* E)
    (value : ∀ t : Kˣ, θ (teichmuller p (t : K)) = f t) (s t u : Kˣ) (sum : (s + t : K) = u) :
    f s + f t - f u =
      θ (teichmuller p (s : K) + teichmuller p (t : K) - teichmuller p ((s : K) + t)) := by
  simp [map_add, map_sub, value, sum]

#print axioms WittVector.coeff_zero_teichmuller_add_sub
#print axioms defect_eq_map_carry
