import OwnAbc.S05AWitt

/-!
# Step 5a: 1-units and Teichmüller digits in characteristic `p`

Status: **ours** (Mathlib + `S05AWitt`). `step5a-math.md`, §3.

* `[c]·w` has digits `c^(p^n) w_n` (`teich_mul_coeff`).
* **1-units.** If `w_0 = 1` then `w^(p^n)` agrees with `1` up to digit `n` (`unit_pow`): writing `w^(p^k) = 1 + x`
  with `x ∈ V^(k+1) W`, the middle binomial terms are multiples of `p = V 1`, and `x^p ∈ V^(2k+2) W`.
* "Agree up to digit `n`" (`Agree n`) is a congruence: it is equality of truncations.
-/

noncomputable section

namespace OwnAbc.Step5A
open MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime] {B : Type*} [CommRing B]

/-- `x` and `y` agree on the digits `< n`. -/
def Agree (n : ℕ) (x y : WittVector p B) : Prop := ∀ i < n, x.coeff i = y.coeff i

theorem agree_iff (n : ℕ) (x y : WittVector p B) :
    Agree n x y ↔ WittVector.truncate n x = WittVector.truncate n y :=
  ⟨fun h => OwnAbc.WittTaylor.truncate_eq p n h, fun h _ hi => OwnAbc.WittTaylor.coeff_eq_of_truncate p h hi⟩

theorem Agree.mul {n : ℕ} {x x' y y' : WittVector p B} (hx : Agree n x x') (hy : Agree n y y') :
    Agree n (x * y) (x' * y') := by
  rw [agree_iff] at *; rw [map_mul, map_mul, hx, hy]

theorem Agree.pow {n : ℕ} {x x' : WittVector p B} (hx : Agree n x x') (e : ℕ) : Agree n (x ^ e) (x' ^ e) := by
  rw [agree_iff] at *; rw [map_pow, map_pow, hx]

theorem Agree.trans {n : ℕ} {x y z : WittVector p B} (h1 : Agree n x y) (h2 : Agree n y z) : Agree n x z :=
  fun i hi => (h1 i hi).trans (h2 i hi)

theorem Agree.symm {n : ℕ} {x y : WittVector p B} (h : Agree n x y) : Agree n y x := fun i hi => (h i hi).symm

theorem Agree.refl (n : ℕ) (x : WittVector p B) : Agree n x x := fun _ _ => rfl

/-! ## Teichmüller times a Witt vector -/

theorem sum_vt_coeff (n : ℕ) (d : ℕ → B) :
    (∑ j ∈ Finset.range (n + 1), WittVector.verschiebung^[j] (WittVector.teichmuller p (d j))).coeff n = d n := by
  have := trunc_eq_sum (p := p) (n + 1) (WittVector.mk p d)
  simp only [WittVector.coeff_mk] at this
  rw [← this]
  simp [OwnAbc.WittTaylor.trunc]

theorem teich_mul_coeff [CharP B p] (c : B) (w : WittVector p B) (n : ℕ) :
    (WittVector.teichmuller p c * w).coeff n = c ^ p ^ n * w.coeff n := by
  have ht : WittVector.truncate (n + 1) (WittVector.teichmuller p c * w) =
      WittVector.truncate (n + 1) (WittVector.teichmuller p c * OwnAbc.WittTaylor.trunc p (n + 1) w) := by
    rw [map_mul, map_mul, OwnAbc.WittTaylor.truncate_trunc p]
  rw [OwnAbc.WittTaylor.coeff_eq_of_truncate p ht (Nat.lt_succ_self n), trunc_eq_sum, Finset.mul_sum]
  have : ∀ j ∈ Finset.range (n + 1), WittVector.teichmuller p c *
      WittVector.verschiebung^[j] (WittVector.teichmuller p (w.coeff j)) =
      WittVector.verschiebung^[j] (WittVector.teichmuller p (c ^ p ^ j * w.coeff j)) := fun j _ => by
    have := vt_mul_vt (p := p) 0 j c (w.coeff j)
    simpa using this
  rw [Finset.sum_congr rfl this, sum_vt_coeff]

/-! ## Verschiebung ideals -/

/-- `x ∈ V^k W`: the digits below `k` vanish. -/
def VIn (k : ℕ) (x : WittVector p B) : Prop := ∀ i < k, x.coeff i = 0

theorem vIn_iff (k : ℕ) (x : WittVector p B) : VIn k x ↔ ∃ y, x = WittVector.verschiebung^[k] y :=
  ⟨fun h => ⟨_, WittVector.eq_iterate_verschiebung h⟩,
    fun ⟨y, hy⟩ i hi => by rw [hy]; exact WittVector.iterate_verschiebung_coeff_eq_zero _ hi⟩

theorem iter_v_add (j : ℕ) (x y : WittVector p B) :
    WittVector.verschiebung^[j] (x + y) = WittVector.verschiebung^[j] x + WittVector.verschiebung^[j] y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

theorem VIn.add {k : ℕ} {x y : WittVector p B} (hx : VIn k x) (hy : VIn k y) : VIn k (x + y) := by
  obtain ⟨x', rfl⟩ := (vIn_iff k x).1 hx
  obtain ⟨y', rfl⟩ := (vIn_iff k y).1 hy
  exact (vIn_iff k _).2 ⟨x' + y', (iter_v_add k x' y').symm⟩

theorem VIn.mul_right {k : ℕ} {x : WittVector p B} (hx : VIn k x) (y : WittVector p B) : VIn k (x * y) := by
  obtain ⟨x', rfl⟩ := (vIn_iff k x).1 hx
  exact (vIn_iff k _).2 ⟨_, WittVector.iterate_verschiebung_mul_left x' y k⟩

theorem VIn.mono {k k' : ℕ} (h : k' ≤ k) {x : WittVector p B} (hx : VIn k x) : VIn k' x :=
  fun i hi => hx i (lt_of_lt_of_le hi h)

theorem vIn_zero (k : ℕ) : VIn k (0 : WittVector p B) := fun i _ => WittVector.zero_coeff _ _ _

theorem VIn.sum {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → WittVector p B) (h : ∀ i ∈ s, VIn k (f i)) :
    VIn k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact vIn_zero k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

section CharP
variable [CharP B p]

theorem VIn.mul {k l : ℕ} {x y : WittVector p B} (hx : VIn k x) (hy : VIn l y) : VIn (k + l) (x * y) := by
  obtain ⟨x', rfl⟩ := (vIn_iff k x).1 hx
  obtain ⟨y', rfl⟩ := (vIn_iff l y).1 hy
  exact (vIn_iff _ _).2 ⟨_, WittVector.iterate_verschiebung_mul x' y' k l⟩

theorem p_eq_v_one : (p : WittVector p B) = WittVector.verschiebung 1 := by
  have := WittVector.verschiebung_frobenius (p := p) (R := B) 1
  rw [map_one, one_mul] at this
  exact this.symm

theorem VIn.p_mul {k : ℕ} {x : WittVector p B} (hx : VIn k x) : VIn (k + 1) ((p : WittVector p B) * x) := by
  have h1 : VIn 1 (p : WittVector p B) := (vIn_iff 1 _).2 ⟨1, by rw [p_eq_v_one]; rfl⟩
  have := h1.mul hx
  rwa [add_comm] at this

/-- One step: if `x ∈ V^k`, `k ≥ 1`, then `(1 + x)^p − 1 ∈ V^(k+1)`. -/
theorem one_add_pow {k : ℕ} (hk : 1 ≤ k) {x : WittVector p B} (hx : VIn k x) :
    VIn (k + 1) ((1 + x) ^ p - 1) := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  have e : (1 + x) ^ p - 1 =
      (∑ j ∈ Finset.range (q + 1), x ^ (j + 1) * ((p.choose (j + 1) : ℕ) : WittVector p B)) + x ^ p := by
    have key : ∀ n : ℕ, n = q + 2 → (x + 1) ^ n - 1 =
        (∑ j ∈ Finset.range (q + 1), x ^ (j + 1) * ((n.choose (j + 1) : ℕ) : WittVector p B)) + x ^ n := by
      intro n h; subst h
      rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [one_pow, mul_one, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, pow_zero]
      ring
    rw [add_comm]; exact key p hq
  rw [e]
  refine (VIn.sum _ _ fun j hj => ?_).add ?_
  · have hj' := Finset.mem_range.1 hj
    obtain ⟨c, hc⟩ := hp.out.dvd_choose_self (Nat.succ_ne_zero j) (by omega)
    rw [hc, Nat.cast_mul]
    have h1 : VIn k (x ^ (j + 1) * (c : WittVector p B)) := by
      rw [pow_succ, mul_comm (x ^ j) x, mul_assoc]; exact hx.mul_right _
    have h2 := h1.p_mul
    have e2 : x ^ (j + 1) * ((p : WittVector p B) * (c : WittVector p B)) =
        (p : WittVector p B) * (x ^ (j + 1) * (c : WittVector p B)) := by ring
    rw [e2]; exact h2
  · rw [show x ^ p = x * x * x ^ q from (congrArg (fun n => x ^ n) hq).trans (by ring)]
    have := ((hx.mul hx).mul_right (x ^ q))
    exact VIn.mono (k := k + k) (by omega) this

/-- **1-units.** `w_0 = 1` ⇒ `w^(p^n)` agrees with `1` on the digits `≤ n`. -/
theorem unit_pow {w : WittVector p B} (hw : w.coeff 0 = 1) (n : ℕ) : VIn (n + 1) (w ^ p ^ n - 1) := by
  induction n with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    show WittVector.constantCoeff (w ^ p ^ 0 - 1) = 0
    rw [map_sub, map_pow, map_one, pow_zero, pow_one]
    exact sub_eq_zero.2 hw
  | succ n ih =>
    have := one_add_pow (by omega) ih
    rwa [add_sub_cancel, ← pow_mul, ← pow_succ] at this

theorem agree_one_of_vIn {n : ℕ} {x : WittVector p B} (hx : VIn n (x - 1)) : Agree n x 1 := by
  intro i hi
  have := hx i hi
  have h2 : x = (x - 1) + 1 := by ring
  rw [h2, WittVector.coeff_add_of_disjoint (n := i) _ _ (fun j => ?_)]
  · rw [this, zero_add]
  · by_cases hj : j < n
    · left; exact hx j hj
    · right
      rw [WittVector.one_coeff_eq_of_pos _ _ _ (by omega)]

/-- `w^(e f) ≡ w` on the digits `≤ m` if `e f ≡ 1 (mod p^m)` and `w_0 = 1`. -/
theorem unit_root {w : WittVector p B} (hw : w.coeff 0 = 1) (m e f k : ℕ) (hef : e * f = 1 + k * p ^ m) :
    Agree (m + 1) ((w ^ f) ^ e) w := by
  rw [← pow_mul, mul_comm, hef, pow_add, pow_one, mul_comm k, pow_mul]
  have h1 : Agree (m + 1) (w ^ p ^ m) 1 := agree_one_of_vIn (unit_pow hw m)
  have := (Agree.refl (m + 1) w).mul (h1.pow k)
  rwa [one_pow, mul_one] at this

end CharP

end OwnAbc.Step5A
