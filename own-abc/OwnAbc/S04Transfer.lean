import OwnAbc.S05Encoding
import OwnAbc.S04Witt
import OwnAbc.S04Homog

/-!
# Step 4: the evaluation transfer at `p`

Status: **ours** (Mathlib + release *definitions*). This is §4.2 of `step4-math.md`.

`Φ` substitutes `x_l ↦ x̃_l · t^(−d_l)`, where `t = 1 + tail` uses only the digits `≥ 1` of the `q`-adic variable and
`t^(−d)` is the finite inverse `invPow`. If the re-homogenization `H_N(Φ P)` vanishes at a Witt point `y` whose
`t`-coordinate has a unit first digit `c`, then rescaling by Teichmüller `[c⁻¹]` moves `t` to `1 + V(…)`, where
`H_N(Φ P)` is `c^N · Φ P`, and `Φ P` there is `P` at `y_l · y_t^(−d_l)`. So `P` vanishes at any `z` with
`y_l ≡ z_l · y_t^(d_l)` in the first `n` digits.
-/

noncomputable section

namespace OwnAbc.Step4
open MvPolynomial OwnAbc.WittTaylor OwnAbc.Encoding
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {p : ℕ} [hp : Fact p.Prime] (K : Type) [Field K] [CharP K p]
variable {ι ι' : Type} (n : ℕ) (emb : ι → ι') (tv : ι') (d : ι → ℕ)

/-- The tail of the `q`-adic variable: its digits from `1` to `n − 1`. -/
def tail : WittVector p (idealMvPowerSeries K (fun _ : ι' => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X (⟨(tv, j), h.2⟩ : elimInr (fun _ : ι' => n)) else 0

/-- Our substitution `x_l ↦ x̃_l · t^(−d_l)`. -/
def Φ : idealMvPowerSeries K (fun _ : ι => n) →ₐ[K] idealMvPowerSeries K (fun _ : ι' => n) :=
  ev K (fun _ : ι => n) (fun l => aevalIdentity p (fun _ : ι' => n) K (emb l) *
    invPow (tail (p := p) K n tv) n (d l))

/-- The digit weight `w(l) · p^j` of the variable `x_{l,j}`. -/
def dw (w : ι' → ℕ) (v : elimInr (fun _ : ι' => n)) : ℕ := w v.1.1 * p ^ v.1.2

/-- Evaluation at a Witt point, as a ring map. -/
def evR (y : ι' → WittVector p K) : idealMvPowerSeries K (fun _ : ι' => n) →+* K :=
  ↑(ev K (fun _ : ι' => n) y)

theorem ev_eq_eval (y : ι' → WittVector p K) (F : idealMvPowerSeries K (fun _ : ι' => n)) :
    ev K _ y F = eval (fun v => (y v.1.1).coeff v.1.2) F := by
  rfl

/-- `1 + tail` agrees with a Witt vector of first digit `1` once evaluated at it. -/
theorem truncate_one_add_tail (y : ι' → WittVector p K) (hy : (y tv).coeff 0 = 1) :
    WittVector.truncate n (1 + WittVector.map (evR (p := p) K n y) (tail (p := p) K n tv)) =
      WittVector.truncate n (y tv) := by
  refine truncate_eq p n fun j hj => ?_
  rw [WittVector.coeff_add_of_disjoint]
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [tail, WittVector.map_coeff, hy]
    · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0, zero_add, WittVector.map_coeff, tail,
        WittVector.coeff_mk, dite_cond_eq_true (eq_true ⟨hj0, hj⟩)]
      exact aeval_X (R := K) _ _
  · intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · right; simp [tail, WittVector.map_coeff]
    · left; exact WittVector.one_coeff_eq_of_pos _ _ _ hj0

theorem truncate_map_aevalIdentity (y : ι' → WittVector p K) (l : ι') :
    WittVector.truncate n (WittVector.map (evR (p := p) K n y) (aevalIdentity p (fun _ : ι' => n) K l)) =
      WittVector.truncate n (y l) := by
  refine truncate_eq p n fun j hj => ?_
  rw [WittVector.map_coeff, aevalIdentity_coeff, dite_cond_eq_true (eq_true hj)]
  exact aeval_X (R := K) _ _

theorem map_invPow {S S' : Type} [CommRing S] [CommRing S'] [CharP S p] [CharP S' p] (f : S →+* S')
    (T : WittVector p S) (m e : ℕ) :
    WittVector.map f (invPow T m e) = invPow (WittVector.map f T) m e := by
  rw [invPow, invPow]
  exact (Polynomial.aeval_algHom_apply (WittVector.map f).toIntAlgHom T (invPoly m e)).symm

/-- **The evaluation transfer** (§4.2). -/
theorem transfer (w : ι' → ℕ) (hwe : ∀ l, w (emb l) = d l) (hwt : w tv = 1) (hn : 0 < n)
    (P : idealMvPowerSeries K (fun _ : ι => n)) (N : ℕ)
    (hN : ∀ a ∈ (Φ (p := p) K n emb tv d P).support, Finsupp.weight (dw (p := p) n w) a ≤ N)
    (y : ι' → WittVector p K) (hc : (y tv).coeff 0 ≠ 0) (z : ι → WittVector p K)
    (hz : ∀ l, WittVector.truncate n (y (emb l)) = WittVector.truncate n (z l * y tv ^ d l))
    (h0 : ev K _ y (H (dw (p := p) n w) (⟨(tv, 0), hn⟩ : elimInr (fun _ : ι' => n)) N
      (Φ (p := p) K n emb tv d P)) = 0) :
    ev K _ z P = 0 := by
  set c := (y tv).coeff 0 with hcdef
  set y'' : ι' → WittVector p K := fun v => WittVector.teichmuller p (c⁻¹ ^ w v) * y v with hy''
  have h1 := eval_rescale_eq_zero (dw (p := p) n w) (⟨(tv, 0), hn⟩ : elimInr (fun _ : ι' => n)) N _ hN
    (fun v => (y v.1.1).coeff v.1.2) hc rfl (by rw [← ev_eq_eval]; exact h0)
  have h2 : ev K _ y'' (Φ (p := p) K n emb tv d P) = 0 := by
    rw [ev_eq_eval]
    convert h1 using 3 with v
    simp only [y'', coeff_teichmuller_mul, dw, ← pow_mul]
  set f := evR (p := p) K n y'' with hf
  have h3 : ev K _ (Pt.map f (fun l => aevalIdentity p (fun _ : ι' => n) K (emb l) *
      invPow (tail (p := p) K n tv) n (d l))) P = 0 := by
    rw [hf, evR, ev_map]; exact h2
  rw [← h3]
  apply ev_congr
  intro l
  have hy1 : (y'' tv).coeff 0 = 1 := by
    simp only [y'', hwt, pow_one, coeff_teichmuller_mul, pow_zero]
    exact inv_mul_cancel₀ hc
  have hT0 : (WittVector.map f (tail (p := p) K n tv)).coeff 0 = 0 := by
    simp [tail, WittVector.map_coeff]
  simp only [Pt.map, map_mul, map_invPow]
  rw [truncate_map_aevalIdentity]
  set T'' := WittVector.map f (tail (p := p) K n tv)
  have key : WittVector.truncate n (y'' (emb l)) =
      WittVector.truncate n (z l) * WittVector.truncate n ((1 + T'') ^ d l) := by
    rw [map_pow, truncate_one_add_tail K n tv y'' hy1, ← map_pow, ← map_mul]
    simp only [y'', hwe]
    rw [map_mul, hz, ← map_mul]
    congr 1
    rw [hwt, pow_one, mul_pow, ← map_pow (WittVector.teichmuller p)]
    ring
  rw [key, mul_assoc, ← map_mul, truncate_invPow hT0, mul_one]

end OwnAbc.Step4
