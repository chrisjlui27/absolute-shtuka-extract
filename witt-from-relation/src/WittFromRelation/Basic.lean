import WittFromRelation.UniversalProperty

/-!
# The relation `s + t = 1` generates the Witt action (clauses 5 and 7)

Abstract form of Sernau's `ModP.SpectralMeasure.exists_isTeichmullerAction`
(`lsernau/abc-lean` @ 6b1a33c, `src/New/ModP/SpectralMeasure/Orbit/Scalars.lean`).

Setting. `R = ℤ / p ^ n`, `M` an `R`-module (Sernau: the characters `𝒳` of uniform residues mod
`p ^ n`), `π = p ^ (n - 1)`, and `f : Kˣ →* End_R M` a multiplicative family of endomorphisms
indexed by the units of an infinite perfect field `K` of characteristic `p` (Sernau: the graphs of
the Harder–Narasimhan fibres of the three lines at `0, 1, ∞`, which compose like `Kˣ` because the
torus fixes `0` and `∞`; this is the toric part).

* `SwapOnTop f`: for `s + t = 1`, `f s + f t = 1` on the top layer `π M`. Sernau obtains it from the
  reflection that swaps the legs at `0` and `1` (`reflection_mem_hom`, `Orbit/Lines.lean`); it is the
  only place where the third leg, the relation, enters.
* `TopIsPTorsion`: what `p` kills is `π M` (true for free `R`-modules, Sernau's "by freeness").

Results.
* `pow_eq_zero_of_swapOnTop`: the swap relation makes `f s + f t - 1` nilpotent of index `n`
  (Sernau's `pow_eq_zero_of_add_eq_one`, here without the spectral-measure context).
* `exists_ringHom_of_swapOnTop`: hence a ring map `θ : W(K) → End_R M` with `θ [t] = f t`.
* `swapOnTop_of_ringHom`: conversely any ring map with `θ [t] = f t` gives the swap relation,
  as `[s] + [t] - 1 ∈ p W(K)`.
* `swapOnTop_iff`: so, given the toric family and the layer condition, the relation on the top
  layer is *equivalent* to the existence of the Witt action extending the torus.
* `teichmuller_add_sub_one_mem`: `[s] + [t] - 1 ∈ p W(K)` whenever `s + t = 1`: the carry of the
  relation.
-/

namespace WittFromRelation

open WittVector

variable {p n : ℕ} [Fact p.Prime]
variable {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
variable {M : Type*} [AddCommGroup M] [Module (ZMod (p ^ n)) M]

/-- The elements killed by `p` are the multiples of `p ^ (n - 1)` (the top layer). -/
def TopIsPTorsion (p n : ℕ) (M : Type*) [AddCommGroup M] [Module (ZMod (p ^ n)) M] : Prop :=
  ∀ a : M, (p : ZMod (p ^ n)) • a = 0 → ∃ b : M, a = ((p : ZMod (p ^ n)) ^ (n - 1)) • b

/-- The relation `s + t = 1` on the top layer: `f s + f t = 1` on multiples of `p ^ (n - 1)`. -/
def SwapOnTop (f : Kˣ →* Module.End (ZMod (p ^ n)) M) : Prop :=
  ∀ s t : Kˣ, (s + t : K) = 1 → ∀ a : M,
    f s (((p : ZMod (p ^ n)) ^ (n - 1)) • a) + f t (((p : ZMod (p ^ n)) ^ (n - 1)) • a) =
      ((p : ZMod (p ^ n)) ^ (n - 1)) • a

omit [Fact p.Prime] in
theorem natCast_pow_eq_zero : ((p : ZMod (p ^ n)) ^ n) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

omit [Fact p.Prime] [CharP K p] [PerfectRing K p] in
/-- **Relation ⇒ nilpotent defect.** If `n ≥ 1`, the top layer is the `p`-torsion and the swap
relation holds, then `(f s + f t - 1) ^ n = 0` whenever `s + t = 1`. -/
theorem pow_eq_zero_of_swapOnTop [NeZero n] (top : TopIsPTorsion p n M)
    {f : Kˣ →* Module.End (ZMod (p ^ n)) M} (swap : SwapOnTop f)
    (s t : Kˣ) (sum : (s + t : K) = 1) : (f s + f t - 1) ^ n = 0 := by
  set g := f s + f t - 1
  set π : ZMod (p ^ n) := (p : ZMod (p ^ n)) ^ (n - 1)
  have killed (b : M) : g (π • b) = 0 := by
    have h := swap s t sum b
    simp only [g, LinearMap.sub_apply, LinearMap.add_apply, one_apply_eq_self]
    rw [h, sub_self]
  -- `g ^ k` kills what `p ^ k` kills.
  have power (k : ℕ) (a : M) (zero : ((p : ZMod (p ^ n)) ^ k) • a = 0) : (g ^ k) a = 0 := by
    induction k generalizing a with
    | zero => simpa using zero
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp]
      apply ih
      obtain ⟨b, hb⟩ := top (((p : ZMod (p ^ n)) ^ k) • a) (by
        rw [smul_smul, ← pow_succ']; exact zero)
      rw [← map_smul, hb, killed]
  ext a
  simp [power n a (by rw [natCast_pow_eq_zero, zero_smul])]

/-- **Relation ⇒ Witt action** (Sernau's `exists_isTeichmullerAction`, abstract form). -/
theorem exists_ringHom_of_swapOnTop [Infinite K] [NeZero n] (top : TopIsPTorsion p n M)
    {f : Kˣ →* Module.End (ZMod (p ^ n)) M} (swap : SwapOnTop f) :
    ∃ θ : WittVector p K →+* Module.End (ZMod (p ^ n)) M,
      ∀ t : Kˣ, θ (teichmuller p (t : K)) = f t := by
  have torsion : ((p : Module.End (ZMod (p ^ n)) M)) ^ n = 0 := by
    have h := congrArg (algebraMap (ZMod (p ^ n)) (Module.End (ZMod (p ^ n)) M))
      (natCast_pow_eq_zero (p := p) (n := n))
    simpa using h
  exact WittVector.exists_ringHom_teichmuller torsion f (pow_eq_zero_of_swapOnTop top swap)

omit [Fact p.Prime] [CharP K p] [PerfectRing K p] in
/-- A Witt vector over a perfect field with zeroth coefficient `0` is a multiple of `p`. -/
theorem exists_eq_p_mul_of_coeff_zero [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (x : WittVector p K) (h : x.coeff 0 = 0) : ∃ y, x = (p : WittVector p K) * y := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx
  cases m with
  | zero => simp at h; exact absurd h hb
  | succ m => exact ⟨(p : WittVector p K) ^ m * b, by ring⟩

/-- **The carry of the relation.** If `s + t = 1` then `[s] + [t] - 1 ∈ p W(K)`. -/
theorem teichmuller_add_sub_one_mem (s t : K) (sum : s + t = 1) :
    ∃ y, teichmuller p s + teichmuller p t - 1 = (p : WittVector p K) * y := by
  apply exists_eq_p_mul_of_coeff_zero
  have c : WittVector.constantCoeff (teichmuller p s + teichmuller p t - 1) = 0 := by
    simp [map_add, map_sub, sum]
  simpa using c

/-- **Witt action ⇒ relation.** Any ring map `θ : W(K) → End_R M` with `θ [t] = f t` gives the swap
relation on the top layer (no layer condition is needed). -/
theorem swapOnTop_of_ringHom {f : Kˣ →* Module.End (ZMod (p ^ n)) M}
    (θ : WittVector p K →+* Module.End (ZMod (p ^ n)) M)
    (value : ∀ t : Kˣ, θ (teichmuller p (t : K)) = f t) (hn : 1 ≤ n) : SwapOnTop f := by
  intro s t sum a
  obtain ⟨y, hy⟩ := teichmuller_add_sub_one_mem (p := p) (s : K) t sum
  have img : f s + f t - 1 = (p : Module.End (ZMod (p ^ n)) M) * θ y := by
    rw [← value, ← value, ← map_add, ← map_one θ, ← map_sub, hy, map_mul, map_natCast]
  have zero : (f s + f t - 1) (((p : ZMod (p ^ n)) ^ (n - 1)) • a) = 0 := by
    rw [img, mul_apply_eq_comp, map_smul]
    rw [show ((p : Module.End (ZMod (p ^ n)) M)) = algebraMap (ZMod (p ^ n)) _ (p : ZMod (p ^ n))
      by simp, Module.algebraMap_end_apply, smul_smul, ← pow_succ', Nat.sub_add_cancel hn,
      natCast_pow_eq_zero, zero_smul]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, one_apply_eq_self] at zero
  exact sub_eq_zero.1 zero

/-- **One clause.** Given the toric family `f` and the layer condition, the relation `s + t = 1` on
the top layer holds if and only if `f` extends to a ring map on `W(K)` along the Teichmüller lift. -/
theorem swapOnTop_iff [Infinite K] [NeZero n] (top : TopIsPTorsion p n M)
    (f : Kˣ →* Module.End (ZMod (p ^ n)) M) :
    SwapOnTop f ↔ ∃ θ : WittVector p K →+* Module.End (ZMod (p ^ n)) M,
      ∀ t : Kˣ, θ (teichmuller p (t : K)) = f t :=
  ⟨exists_ringHom_of_swapOnTop top, fun ⟨θ, value⟩ =>
    swapOnTop_of_ringHom θ value (Nat.one_le_iff_ne_zero.2 (NeZero.ne n))⟩

end WittFromRelation
