import Mathlib

/-!
# Over a ring of characteristic `p` the layer's Witt action collapses to depth one

`ModP.SpectralMeasure.exists_isTeichmullerAction` (Sernau's tree) turns the layer's torus into a
ring map `θ : W(K) → End 𝒳`, where `𝒳` is a module over `ℤ / p ^ n` (the characters of residues
of integers). Over `F_q(t)` the residues live in `F_q[t] / P ^ n`, a ring of characteristic `p`.
The two lemmas below say what any such `θ` must then do:

* `map_eq_of_p_dvd`: `θ x` depends only on `x mod p`, so the slope lines `v = χ u` of the
  `DistributionModel` see only the first Witt coordinate (`periodic` holds with depth `1`);
* `map_teichmuller_add`: `θ [s] + θ [t] = θ [s + t]`, the carry defect of `CarryDefect.lean` is `0`.

So the depth `d ≥ 2` that the Witt vanishing theorem needs cannot come from the layer's Witt
action over `F_q(t)`; it has to come from the `F_q[t]`-module structure of the residues, i.e. from
the jet direction `π = t - α`.
-/

open WittVector

variable {p : ℕ} [hp : Fact p.Prime] {K R : Type*} [CommRing K] [CommRing R]

/-- A ring map from `W(K)` to a ring in which `p = 0` only sees its argument modulo `p`. -/
theorem map_eq_of_p_dvd (θ : WittVector p K →+* R) (hR : (p : R) = 0) {x y : WittVector p K}
    (h : (p : WittVector p K) ∣ x - y) : θ x = θ y := by
  obtain ⟨c, hc⟩ := h
  have : θ (x - y) = 0 := by rw [hc, map_mul, map_natCast, hR, zero_mul]
  rwa [map_sub, sub_eq_zero] at this

/-- Over a perfect field, a Witt vector whose coordinate `0` vanishes is divisible by `p`. -/
theorem p_dvd_of_coeff_zero [CharP K p] [PerfectRing K p] {x : WittVector p K}
    (hx : x.coeff 0 = 0) : (p : WittVector p K) ∣ x := by
  -- `x = V y` with `y` the shifted coordinates, and `V y = p * F⁻¹ y`.
  set y : WittVector p K := WittVector.mk p fun n => x.coeff (n + 1)
  have hV : verschiebung y = x := by
    ext n
    cases n with
    | zero => simp [hx]
    | succ n => simp [y, verschiebung_coeff_succ]
  obtain ⟨z, hz⟩ : ∃ z, frobenius z = y := (frobenius_bijective p K).2 y
  refine ⟨z, ?_⟩
  rw [← hV, ← hz, verschiebung_frobenius, mul_comm]

/-- In characteristic `p` the carry defect of the layer's torus vanishes: `θ` is additive on
Teichmüller lifts. -/
theorem map_teichmuller_add [CharP K p] [PerfectRing K p] (θ : WittVector p K →+* R)
    (hR : (p : R) = 0) (s t : K) :
    θ (teichmuller p s) + θ (teichmuller p t) = θ (teichmuller p (s + t)) := by
  have h0 : (teichmuller p s + teichmuller p t - teichmuller p (s + t)).coeff 0 = 0 := by
    show WittVector.constantCoeff
      (teichmuller p s + teichmuller p t - teichmuller p (s + t)) = 0
    rw [RingHom.map_sub, RingHom.map_add]
    simp [WittVector.constantCoeff_apply, teichmuller_coeff_zero]
  have := map_eq_of_p_dvd θ hR (x := teichmuller p s + teichmuller p t)
    (y := teichmuller p (s + t)) (p_dvd_of_coeff_zero h0)
  rwa [map_add] at this

#print axioms map_eq_of_p_dvd
#print axioms map_teichmuller_add
