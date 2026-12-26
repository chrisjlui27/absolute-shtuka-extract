import Mathlib
import AdelesModPrimes.MasonTemplate
import AdelesModPrimes.DeltaWronskian

/-!
# EpsTemplate (round 4, slug `eps-template`)

Isolating the archimedean field as the ONLY failing field of the second-main-theorem
template over `ℤ`.

## Part 1: ε-relaxed template
* `count_step`: the derivation-free counting step (any `W ≠ 0` divisible by the three cofactors).
* `RelaxedSMTData`: the template with `size W ≤ size a + size b + ε·h + C`;
  `RelaxedSMTData.second_main_ε`: `size c ≤ N⁽¹⁾ + ε·h + C`; `ofSMT` embeds the κ-template.
* Over `ℤ` with a derivation: `relaxed_int_W_eq_zero` (W ≡ 0 for every ε, C).
* `legInvariant_one_eq_zero`: ANY function `W : ℤ → ℤ → ℤ` obeying the three-leg identity
  `W x (x+y) = W x y` and truncation `y / rad y ∣ W x y` has `W 1 y = 0` for all `y`
  (no Leibniz rule, no size bound used): the carry is forced.
* `IntNondegε ε C` (per-triple witnesses): `intNondegε_iff` ⇔ `AbcHolds (ε/(1-ε)) (C/(1-ε))`
  for ε < 1; `not_intNondegε_zero`; `intNondegε_of_one_le` (trivial for ε ≥ 1).

## Part 2: per-prime δ_p template
* `PerPrimeSMTData`: a family δ_p obeying Buium's two axioms + the drop field.
* `PerPrimeSMTData.δ_eq_delta`: the axioms force δ_p = Buium's (x − x^p)/p (uniqueness).
* `buium`: the instance (every local field proved, from `DeltaWronskian`).
* `ArchField S ε K`: the single archimedean field (glued W, |W|_∞ ≤ K·ab·c^ε).
* `archField_iff_abcMul`, `abcMul_iff_abcHolds`, `abc_of_archField`, `not_archField_zero`,
  `archField_iff_glued` (ε = 0, K ∈ ℕ, via `glued_wronskian_iff`), `abc_conjecture_iff_archField`.

## Part 3: function field
* `PlaceData`: per-place local Wronskians with the drop field; `GluedArch` the archimedean field.
* `ffPlaceData k`: on `k[X]` every local Wronskian is the ONE global `wronskian a b`;
  `ff_drop` proves the drop at every prime `P`, and `ff_gluedArch` shows the same global
  object satisfies the archimedean (place ∞) field: all fields at once.
* `intPlaceData S`: the ℤ instance from a `PerPrimeSMTData`; `int_gluedArch_iff`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace AdelesModPrimes.EpsTemplate

open Polynomial UniqueFactorizationMonoid
open AdelesModPrimes.MasonTemplate

/-! ## Part 1: the ε-relaxed template -/

section Part1

/-- **Counting step, derivation-free.** Any `W ≠ 0` divisible by the three cofactors of a
coprime triple gives `size(abc) ≤ N⁽¹⁾ + size W`. -/
lemma count_step {R : Type*} [CommRing R] [IsDomain R] (size : R → ℝ) (rad drad : R → R)
    (size_mul : ∀ x y, x ≠ 0 → y ≠ 0 → size (x * y) = size x + size y)
    (size_le_of_dvd : ∀ x y, x ∣ y → y ≠ 0 → size x ≤ size y)
    (rad_mul_drad : ∀ x, rad x * drad x = x)
    {a b c W : R} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : IsCoprime a b) (hs : a + b = c)
    (hW : W ≠ 0) (hda : drad a ∣ W) (hdb : drad b ∣ W) (hdc : drad c ∣ W) :
    size a + size b + size c ≤ size (rad a) + size (rad b) + size (rad c) + size W := by
  have dd : ∀ x, drad x ∣ x := fun x => ⟨rad x, by rw [mul_comm, rad_mul_drad]⟩
  have rn : ∀ x, x ≠ 0 → rad x ≠ 0 := fun x hx h => hx (by rw [← rad_mul_drad x, h, zero_mul])
  have dn : ∀ x, x ≠ 0 → drad x ≠ 0 := fun x hx h => hx (by rw [← rad_mul_drad x, h, mul_zero])
  have split : ∀ x, x ≠ 0 → size x = size (rad x) + size (drad x) := fun x hx => by
    conv_lhs => rw [← rad_mul_drad x]
    exact size_mul _ _ (rn x hx) (dn x hx)
  subst hs
  have hac : IsCoprime a (a + b) := by
    have := hab.add_mul_left_right 1; rwa [mul_one, add_comm] at this
  have hbc : IsCoprime b (a + b) := by
    have := hab.symm.add_mul_left_right 1; rwa [mul_one] at this
  have dab : IsCoprime (drad a) (drad b) :=
    (hab.of_isCoprime_of_dvd_left (dd a)).of_isCoprime_of_dvd_right (dd b)
  have dac : IsCoprime (drad a) (drad (a + b)) :=
    (hac.of_isCoprime_of_dvd_left (dd a)).of_isCoprime_of_dvd_right (dd _)
  have dbc : IsCoprime (drad b) (drad (a + b)) :=
    (hbc.of_isCoprime_of_dvd_left (dd b)).of_isCoprime_of_dvd_right (dd _)
  have dvdW : drad a * drad b * drad (a + b) ∣ W :=
    (dac.mul_left dbc).mul_dvd (dab.mul_dvd hda hdb) hdc
  have h1 := size_le_of_dvd _ _ dvdW hW
  rw [size_mul _ _ (mul_ne_zero (dn a ha) (dn b hb)) (dn _ hc), size_mul _ _ (dn a ha) (dn b hb)]
    at h1
  rw [split a ha, split b hb, split _ hc]
  linarith

/-- The ε-relaxed second-main-theorem datum: the Wronskian bound is
`size W ≤ size a + size b + ε·h + C` with `h = max(size a, size b, size (a+b))`. -/
structure RelaxedSMTData (A R : Type*) [CommRing A] [CommRing R] [Algebra A R] where
  D : Derivation A R R
  size : R → ℝ
  rad : R → R
  drad : R → R
  ε : ℝ
  C : ℝ
  size_mul : ∀ x y, x ≠ 0 → y ≠ 0 → size (x * y) = size x + size y
  size_le_of_dvd : ∀ x y, x ∣ y → y ≠ 0 → size x ≤ size y
  rad_mul_drad : ∀ x, rad x * drad x = x
  drad_dvd_D : ∀ x, drad x ∣ D x
  wronskian_bound : ∀ a b, a * D b - D a * b ≠ 0 →
    size (a * D b - D a * b) ≤ size a + size b + ε * max (max (size a) (size b)) (size (a + b)) + C

namespace RelaxedSMTData

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] [IsDomain R]
  (S : RelaxedSMTData A R)

/-- The Wronskian. -/
def W (a b : R) : R := a * S.D b - S.D a * b

/-- The truncated count `N⁽¹⁾`. -/
noncomputable def trunc (a b c : R) : ℝ := S.size (S.rad a) + S.size (S.rad b) + S.size (S.rad c)

/-- The height `h = max(size a, size b, size c)`. -/
noncomputable def ht (a b c : R) : ℝ := max (max (S.size a) (S.size b)) (S.size c)

/-- **ε-relaxed abstract second main theorem**: for nonzero coprime `a + b = c` with `W a b ≠ 0`,
`size c ≤ N⁽¹⁾ + ε·h + C`. -/
theorem second_main_ε {a b c : R} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : IsCoprime a b)
    (hs : a + b = c) (hW : S.W a b ≠ 0) :
    S.size c ≤ S.trunc a b c + S.ε * S.ht a b c + S.C := by
  have dd : ∀ x, S.drad x ∣ x := fun x => ⟨S.rad x, by rw [mul_comm, S.rad_mul_drad]⟩
  have hda : S.drad a ∣ S.W a b :=
    dvd_sub (dvd_mul_of_dvd_left (dd a) _) (dvd_mul_of_dvd_left (S.drad_dvd_D a) _)
  have hdb : S.drad b ∣ S.W a b :=
    dvd_sub (dvd_mul_of_dvd_right (S.drad_dvd_D b) _) (dvd_mul_of_dvd_right (dd b) _)
  have hdc : S.drad c ∣ S.W a b := by
    have e : S.W a b = a * S.D c - S.D a * c := by
      unfold W; rw [← hs, S.D.map_add]; ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right (S.drad_dvd_D c) _) (dvd_mul_of_dvd_right (dd c) _)
  have hcnt := count_step S.size S.rad S.drad S.size_mul S.size_le_of_dvd S.rad_mul_drad
    ha hb hc hab hs hW hda hdb hdc
  have hbd := S.wronskian_bound a b hW
  rw [hs] at hbd
  unfold trunc ht
  change S.size (S.W a b) ≤ _ at hbd
  linarith

end RelaxedSMTData

/-- The κ-template is the ε = 0, C = −κ case. -/
def RelaxedSMTData.ofSMT {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (S : SecondMainTheoremData A R) : RelaxedSMTData A R where
  D := S.D
  size := S.size
  rad := S.rad
  drad := S.drad
  ε := 0
  C := -S.κ
  size_mul := S.size_mul
  size_le_of_dvd := S.size_le_of_dvd
  rad_mul_drad := S.rad_mul_drad
  drad_dvd_D := S.drad_dvd_D
  wronskian_bound a b h := by
    have := S.wronskian_bound a b h
    simp only [zero_mul, add_zero]; linarith

/-- **Zero derivation, every ε.** Over `ℤ` every relaxed datum has `W ≡ 0`: relaxing the bound
does not touch the failure caused by `Der ℤ = 0`. -/
theorem relaxed_int_W_eq_zero (S : RelaxedSMTData ℤ ℤ) (a b : ℤ) : S.W a b = 0 := by
  unfold RelaxedSMTData.W
  rw [derivation_int_eq_zero S.D]; simp

/-- Nondegeneracy for a relaxed datum on `ℤ`: never satisfied (every ε, C). -/
theorem not_relaxed_nondeg (S : RelaxedSMTData ℤ ℤ) :
    ¬ ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → S.W (a : ℤ) (b : ℤ) ≠ 0 :=
  fun h => h 1 1 one_pos one_pos (Nat.coprime_one_left 1) (relaxed_int_W_eq_zero S 1 1)

lemma radZ_two_pow {j : ℕ} (hj : j ≠ 0) : radZ ((2 : ℤ) ^ j) = 2 := by
  unfold radZ
  have : ((2 : ℤ) ^ j).natAbs = 2 ^ j := by simp
  rw [this, Nat.primeFactors_prime_pow hj Nat.prime_two]
  simp

/-- **Leg invariance + truncation kills W, with no Leibniz rule and no size bound.**
Let `W : ℤ → ℤ → ℤ` be ANY function with the three-leg identity `W x (x + y) = W x y`
(what additivity of a derivation gives: `W(a,c) = W(a,b)`) and the truncation
`y / rad y ∣ W x y`. Then `W 1 y = 0` for every `y`. Over `k[t]`, `y ↦ y + 1` stays in one
degree; over `ℤ` translation reaches `2^j`, whose cofactor `2^{j-1}` is unbounded. So any
nonzero per-prime Wronskian must break leg invariance: the carry `C_p` is forced. -/
theorem legInvariant_one_eq_zero (W : ℤ → ℤ → ℤ) (hleg : ∀ x y, W x (x + y) = W x y)
    (hdvd : ∀ x y, y / radZ y ∣ W x y) (y : ℤ) : W 1 y = 0 := by
  have shift : ∀ k : ℕ, W 1 (y + k) = W 1 y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have : y + ((k + 1 : ℕ) : ℤ) = 1 + (y + k) := by push_cast; ring
      rw [this, hleg, ih]
  by_contra hne
  set M := (W 1 y).natAbs with hM
  have hMpos : 0 < M := Int.natAbs_pos.mpr hne
  set j := M + y.natAbs + 1 with hj
  have hj0 : j ≠ 0 := by omega
  have hjlt : j < 2 ^ j := Nat.lt_two_pow_self
  have hyle : y ≤ (2 : ℤ) ^ j := by
    have h1 : y ≤ (y.natAbs : ℤ) := Int.le_natAbs
    have h2 : ((y.natAbs : ℕ) : ℤ) < ((2 ^ j : ℕ) : ℤ) := by exact_mod_cast (by omega : y.natAbs < 2 ^ j)
    have h3 : ((y.natAbs : ℕ) : ℤ) = |y| := Int.natCast_natAbs y
    push_cast at h2; linarith [le_abs_self y]
  set k := ((2 : ℤ) ^ j - y).toNat with hk
  have hyk : y + (k : ℤ) = (2 : ℤ) ^ j := by
    rw [hk, Int.toNat_of_nonneg (by linarith)]; ring
  have hd : (2 : ℤ) ^ j / radZ ((2 : ℤ) ^ j) ∣ W 1 y := by
    rw [← shift k, hyk]; exact hdvd 1 _
  rw [radZ_two_pow hj0] at hd
  have e : (2 : ℤ) ^ j / 2 = 2 ^ (j - 1) := by
    have : (2 : ℤ) ^ j = 2 * 2 ^ (j - 1) := by
      rw [← pow_succ']; congr 1
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num : (2:ℤ) ≠ 0)]
  rw [e] at hd
  have hd' : 2 ^ (j - 1) ∣ M := by
    have := Int.natAbs_dvd_natAbs.mpr hd
    simpa [hM, Int.natAbs_pow] using this
  have hle := Nat.le_of_dvd hMpos hd'
  have : j - 1 < 2 ^ (j - 1) := Nat.lt_two_pow_self
  omega

/-- The integer template datum (true size `log|·|`, true radical); `κ` is irrelevant. -/
noncomputable abbrev Z : SecondMainTheoremData ℤ ℤ := intData 0

/-- **ε-relaxed nondegeneracy over ℤ, per triple**: for every coprime triple some nonzero `W`
is divisible by the three cofactors `x / rad x` and obeys the relaxed bound
`log|W| ≤ log a + log b + ε·log c + C` (`h = log c`). No derivation is required. -/
def IntNondegε (ε C : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → ∃ W : ℤ, W ≠ 0 ∧
    Z.drad (a : ℤ) ∣ W ∧ Z.drad (b : ℤ) ∣ W ∧ Z.drad ((a + b : ℕ) : ℤ) ∣ W ∧
    Z.size W ≤ Real.log a + Real.log b + ε * Real.log ((a + b : ℕ) : ℝ) + C

lemma Z_size_nat (n : ℕ) : Z.size (n : ℤ) = Real.log n := by
  change Real.log |((n : ℤ) : ℝ)| = _
  push_cast; rw [abs_of_nonneg (by positivity)]

lemma Z_size_split {x : ℤ} (hx : x ≠ 0) : Z.size x = Z.size (Z.rad x) + Z.size (Z.drad x) :=
  SecondMainTheoremData.size_split Z hx

/-- `Σ size rad = logRad(abc)` on a coprime triple. -/
lemma Z_trunc {a b c : ℕ} (hab : Nat.Coprime a b) (hs : a + b = c) :
    Z.size (Z.rad (a : ℤ)) + Z.size (Z.rad (b : ℤ)) + Z.size (Z.rad (c : ℤ))
      = P1Truncated.logRad (a * b * c) := by
  rw [intData_size_rad, intData_size_rad, intData_size_rad]
  simp only [Int.natAbs_natCast]
  have hac : Nat.Coprime a c := P1Truncated.coprime_ac hab hs
  have hbc : Nat.Coprime b c := P1Truncated.coprime_ac hab.symm (by omega)
  rw [logRad_mul_coprime (Nat.Coprime.mul_left hac hbc), logRad_mul_coprime hab]

lemma logRad_nonneg (n : ℕ) : 0 ≤ P1Truncated.logRad n := by
  unfold P1Truncated.logRad
  exact Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p

/-- The key inequality from a witness: `(1 − ε) log c ≤ logRad(abc) + C`. -/
lemma witness_bound {ε C : ℝ} (h : IntNondegε ε C) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) (hs : a + b = c) :
    (1 - ε) * Real.log c ≤ P1Truncated.logRad (a * b * c) + C := by
  obtain ⟨W, hW, hda, hdb, hdc, hsz⟩ := h a b ha hb hab
  have hab' : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  have hs' : (a : ℤ) + b = ((a + b : ℕ) : ℤ) := by push_cast; ring
  have hcnt := count_step Z.size Z.rad Z.drad Z.size_mul Z.size_le_of_dvd Z.rad_mul_drad
    (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne') (by positivity) hab' hs' hW hda hdb hdc
  rw [Z_size_nat, Z_size_nat, Z_size_nat, Z_trunc hab rfl, hs] at hcnt
  rw [hs] at hsz
  nlinarith

/-- **ε-relaxed field ⇒ abc** with `ε′ = ε/(1−ε)`, `C′ = C/(1−ε)`. -/
theorem abc_of_intNondegε {ε C : ℝ} (hε : ε < 1) (h : IntNondegε ε C) :
    P1Truncated.AbcHolds (ε / (1 - ε)) (C / (1 - ε)) := by
  intro a b c ha hb hab hs
  have key := witness_bound h ha hb hab hs
  have h1 : 0 < 1 - ε := by linarith
  have e : (1 + ε / (1 - ε)) = 1 / (1 - ε) := by field_simp; ring
  rw [e, div_mul_eq_mul_div, one_mul, ← add_div, le_div_iff₀ h1]
  linarith

/-- The canonical witness `W = drad a · drad b · drad c` (`= abc / rad(abc)`), and its size. -/
lemma canonical_witness {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hs : a + b = c) :
    Z.drad (a : ℤ) * Z.drad (b : ℤ) * Z.drad (c : ℤ) ≠ 0 ∧
    Z.size (Z.drad (a : ℤ) * Z.drad (b : ℤ) * Z.drad (c : ℤ))
      = Real.log a + Real.log b + Real.log c - P1Truncated.logRad (a * b * c) := by
  have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  have hc' : (c : ℤ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  have dn : ∀ x : ℤ, x ≠ 0 → Z.drad x ≠ 0 := fun x hx => SecondMainTheoremData.drad_ne_zero Z hx
  refine ⟨mul_ne_zero (mul_ne_zero (dn _ ha') (dn _ hb')) (dn _ hc'), ?_⟩
  rw [Z.size_mul _ _ (mul_ne_zero (dn _ ha') (dn _ hb')) (dn _ hc'),
    Z.size_mul _ _ (dn _ ha') (dn _ hb')]
  have sa := Z_size_split ha'
  have sb := Z_size_split hb'
  have sc := Z_size_split hc'
  rw [Z_size_nat] at sa sb sc
  have := Z_trunc hab hs
  linarith

/-- **abc ⇒ ε-relaxed field** (the witness is `abc / rad(abc)`). -/
theorem intNondegε_of_abc {ε C : ℝ} (hε : ε < 1)
    (h : P1Truncated.AbcHolds (ε / (1 - ε)) (C / (1 - ε))) : IntNondegε ε C := by
  intro a b ha hb hab
  obtain ⟨hW, hsz⟩ := canonical_witness ha hb hab rfl
  refine ⟨_, hW, ?_, ?_, ?_, ?_⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · exact dvd_mul_left _ _
  · rw [hsz]
    have key := h a b (a + b) ha hb hab rfl
    have h1 : 0 < 1 - ε := by linarith
    have e : (1 + ε / (1 - ε)) = 1 / (1 - ε) := by field_simp; ring
    rw [e, div_mul_eq_mul_div, one_mul, ← add_div, le_div_iff₀ h1] at key
    push_cast at key ⊢
    nlinarith

/-- **Restatement.** For `ε < 1`: `IntNondegε ε C ⇔ abc(ε/(1−ε), C/(1−ε))`. -/
theorem intNondegε_iff {ε C : ℝ} (hε : ε < 1) :
    IntNondegε ε C ↔ P1Truncated.AbcHolds (ε / (1 - ε)) (C / (1 - ε)) :=
  ⟨abc_of_intNondegε hε, intNondegε_of_abc hε⟩

/-- **Inverse dictionary.** `abc(ε′, C′) ⇔ IntNondegε (ε′/(1+ε′)) (C′/(1+ε′))` for `ε′ > −1`. -/
theorem abcHolds_iff_intNondegε {ε' C' : ℝ} (hε : -1 < ε') :
    P1Truncated.AbcHolds ε' C' ↔ IntNondegε (ε' / (1 + ε')) (C' / (1 + ε')) := by
  have h1 : 0 < 1 + ε' := by linarith
  have hlt : ε' / (1 + ε') < 1 := by rw [div_lt_one h1]; linarith
  rw [intNondegε_iff hlt]
  have e1 : 1 - ε' / (1 + ε') = 1 / (1 + ε') := by field_simp; ring
  have e2 : ε' / (1 + ε') / (1 - ε' / (1 + ε')) = ε' := by rw [e1]; field_simp
  have e3 : C' / (1 + ε') / (1 - ε' / (1 + ε')) = C' := by rw [e1]; field_simp
  rw [e2, e3]

/-- **ε = 0 still fails** (for every C): the relaxed field with ε = 0 is abc(0, C), false. -/
theorem not_intNondegε_zero (C : ℝ) : ¬ IntNondegε 0 C := by
  intro h
  have := abc_of_intNondegε (by norm_num) h
  simp only [sub_zero, zero_div, div_one] at this
  exact not_abcHolds_zero C this

/-- **ε ≥ 1 is trivial** (C ≥ 0): `W = abc/rad(abc)` always works. -/
theorem intNondegε_of_one_le {ε C : ℝ} (hε : 1 ≤ ε) (hC : 0 ≤ C) : IntNondegε ε C := by
  intro a b ha hb hab
  obtain ⟨hW, hsz⟩ := canonical_witness ha hb hab rfl
  refine ⟨_, hW, ?_, ?_, ?_, ?_⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · exact dvd_mul_left _ _
  · rw [hsz]
    have hr := logRad_nonneg (a * b * (a + b))
    have hc : 0 ≤ Real.log ((a + b : ℕ) : ℝ) := Real.log_natCast_nonneg _
    push_cast at hc ⊢
    nlinarith

/-- **The abc conjecture is the ε-relaxed template, ε ∈ (0,1).** -/
theorem abc_conjecture_iff_intNondegε :
    (∀ ε' > 0, ∃ C, P1Truncated.AbcHolds ε' C) ↔ (∀ ε, 0 < ε → ε < 1 → ∃ C, IntNondegε ε C) := by
  constructor
  · intro h ε h0 h1
    obtain ⟨C', hC⟩ := h (ε / (1 - ε)) (div_pos h0 (by linarith))
    refine ⟨C' * (1 - ε), (intNondegε_iff h1).mpr ?_⟩
    have : C' * (1 - ε) / (1 - ε) = C' := by field_simp
    rwa [this]
  · intro h ε' hε'
    obtain ⟨C, hC⟩ := h (ε' / (1 + ε')) (div_pos hε' (by linarith))
      (by rw [div_lt_one (by linarith)]; linarith)
    exact ⟨C * (1 + ε'), (abcHolds_iff_intNondegε (by linarith)).mpr (by
      have : C * (1 + ε') / (1 + ε') = C := by field_simp
      rwa [this])⟩

end Part1

/-! ## Part 2: the per-prime δ_p template -/

section Part2

open AdelesModPrimes.DeltaWronskian

/-- **Per-prime second-main-theorem data.** The derivation is replaced by a family of
p-derivations (Buium's two axioms, one per prime) and the per-prime drop field. -/
structure PerPrimeSMTData where
  δ : ℕ → ℤ → ℤ
  /-- additivity up to the carry `C_p(x,y) = ((x+y)^p − x^p − y^p)/p` -/
  δ_add : ∀ p : ℕ, p.Prime → ∀ x y, δ p (x + y) = δ p x + δ p y - carry p x y
  /-- Buium's product rule -/
  δ_mul : ∀ p : ℕ, p.Prime → ∀ x y,
    δ p (x * y) = x ^ p * δ p y + y ^ p * δ p x + (p : ℤ) * δ p x * δ p y
  /-- per-prime drop: `v_p(W3_p) = v_p(abc) − 1` at every `p ∣ abc` -/
  drop : ∀ p : ℕ, p.Prime → ∀ a b : ℤ, IsCoprime a b → (p : ℤ) ∣ a * b * (a + b) →
    emultiplicity (p : ℤ) (a * δ p (-b) + b * δ p a) + 1 = emultiplicity (p : ℤ) (a * b * (a + b))

namespace PerPrimeSMTData

variable (S : PerPrimeSMTData)

/-- The per-prime triple Wronskian `W3_p(a,b) = a·δ_p(−b) + b·δ_p(a)`. -/
def W3 (p : ℕ) (a b : ℤ) : ℤ := a * S.δ p (-b) + b * S.δ p a

lemma δ_zero {p : ℕ} (hp : p.Prime) : S.δ p 0 = 0 := by
  have h := S.δ_add p hp 0 0
  have hc : carry p 0 0 = 0 := by simp [carry, zero_pow hp.ne_zero]
  rw [hc, add_zero] at h; linarith

lemma δ_one {p : ℕ} (hp : p.Prime) : S.δ p 1 = 0 := by
  have h := S.δ_mul p hp 1 1
  simp only [one_pow, one_mul, mul_one] at h
  have h2 : S.δ p 1 * (1 + (p : ℤ) * S.δ p 1) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact h3
  · exfalso
    have hd : (p : ℤ) ∣ 1 := ⟨-S.δ p 1, by linear_combination h3⟩
    have : p ∣ 1 := by exact_mod_cast hd
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)

/-- **The per-prime fields are rigid**: Buium's axioms force `δ_p x = (x − x^p)/p`. -/
theorem δ_eq_delta {p : ℕ} (hp : p.Prime) (x : ℤ) : S.δ p x = delta p x := by
  have := Fact.mk hp
  have d0 : delta p 0 = 0 := by simp [delta, zero_pow hp.ne_zero]
  have d1 : delta p 1 = 0 := by simp [delta]
  have step : ∀ x, S.δ p (x + 1) - delta p (x + 1) = S.δ p x - delta p x := by
    intro x; rw [S.δ_add p hp x 1, delta_add x 1, S.δ_one hp, d1]; ring
  have key : ∀ x, S.δ p x - delta p x = 0 := by
    intro x
    refine Int.induction_on x ?_ ?_ ?_
    · rw [S.δ_zero hp, d0]; ring
    · intro i ih; rw [step, ih]
    · intro i ih
      have := step (-(i : ℤ) - 1)
      rw [show -(i : ℤ) - 1 + 1 = -i by ring, ih] at this
      exact this.symm
  linarith [key x]

/-- Hence every instance has the round-3 Wronskian `W3_p` of `DeltaWronskian`. -/
theorem W3_eq {p : ℕ} (hp : p.Prime) (a b : ℤ) : S.W3 p a b = DeltaWronskian.W3 p a b := by
  simp only [W3, DeltaWronskian.W3, wr, S.δ_eq_delta hp]; ring

/-- **Per-prime truncation (clause 6 = clause F, prime by prime)** for every instance:
`Σ_{q ∣ abc} log q · (v_q(abc) − v_q(W3_q)) = log rad(abc)`. -/
theorem log_rad_truncation {a b : ℤ} (hab : IsCoprime a b) (hn : a * b * (a + b) ≠ 0) :
    ∑ q ∈ (a * b * (a + b)).natAbs.primeFactors,
      Real.log q * (((a * b * (a + b)).natAbs.factorization q : ℝ)
        - ((S.W3 q a b).natAbs.factorization q : ℝ))
      = Real.log (rad (a * b * (a + b)).natAbs) := by
  rw [← log_rad_eq_wronskian_truncation hab hn]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [S.W3_eq (Nat.prime_of_mem_primeFactors hq)]

end PerPrimeSMTData

/-- **The instance over ℤ**: every local field holds (proved in `DeltaWronskian`). -/
def buium : PerPrimeSMTData where
  δ := delta
  δ_add p hp x y := by have := Fact.mk hp; exact delta_add x y
  δ_mul p hp x y := by
    have := Fact.mk hp
    rw [delta_mul]
    linear_combination (-(delta p x)) * (p_mul_delta (p := p) y)
  drop p hp a b hab hpd := by
    have := Fact.mk hp
    have h := emult_W3 (p := p) hab hpd
    have e : DeltaWronskian.W3 p a b = a * delta p (-b) + b * delta p a := by
      simp only [DeltaWronskian.W3, wr]; ring
    rwa [e] at h

/-- **The archimedean field** (the only one left): for every coprime triple, a nonzero `W`
glued from the local Wronskians (`v_q(W) ≥ v_q(W3_q)` at every `q ∣ abc`) with
`|W|_∞ ≤ K · a · b · c^ε`. -/
def ArchField (S : PerPrimeSMTData) (ε K : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → ∃ W : ℤ, W ≠ 0 ∧
    (∀ q ∈ (a * b * (a + b)).primeFactors,
      emultiplicity (q : ℤ) (S.W3 q a b) ≤ emultiplicity (q : ℤ) W) ∧
    |(W : ℝ)| ≤ K * a * b * ((a + b : ℕ) : ℝ) ^ ε

/-- abc in multiplicative form: `c ≤ K · c^ε · rad(abc)`. -/
def AbcMul (ε K : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
    ((a + b : ℕ) : ℝ) ≤ K * ((a + b : ℕ) : ℝ) ^ ε * (rad (a * b * (a + b)) : ℝ)

/-- Gluing = divisibility by the excess `E(N) = N / rad N`. -/
lemma glue_iff_excess (S : PerPrimeSMTData) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) {W : ℤ} (hW : W ≠ 0) :
    (∀ q ∈ (a * b * (a + b)).primeFactors,
      emultiplicity (q : ℤ) (S.W3 q a b) ≤ emultiplicity (q : ℤ) W)
      ↔ excess (a * b * (a + b)) ∣ W.natAbs := by
  set N := a * b * (a + b) with hN
  have hN0 : N ≠ 0 := by positivity
  have hab' : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  have hNZ : ((N : ℕ) : ℤ) = (a : ℤ) * b * (a + b) := by rw [hN]; push_cast; ring
  have hW' : W.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hW
  -- local reformulation at each q ∣ N
  have loc : ∀ q ∈ N.primeFactors,
      (emultiplicity (q : ℤ) (S.W3 q a b) ≤ emultiplicity (q : ℤ) W
        ↔ N.factorization q - 1 ≤ W.natAbs.factorization q) := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have := Fact.mk hqp
    have hdvd : (q : ℤ) ∣ (a : ℤ) * b * (a + b) := by
      rw [← hNZ]; exact Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hq)
    have hd := S.drop q hqp a b hab' hdvd
    change emultiplicity (q : ℤ) (S.W3 q a b) + 1 = _ at hd
    have hNz : (a : ℤ) * b * (a + b) ≠ 0 := by rw [← hNZ]; exact_mod_cast hN0
    obtain ⟨hW3, hf⟩ := fact_of_emult hNz hd
    rw [emult_eq_factorization hW3, emult_eq_factorization hW]
    have : ((a : ℤ) * b * (a + b)).natAbs = N := by rw [← hNZ]; simp
    rw [this] at hf
    have : (S.W3 q a b).natAbs.factorization q = N.factorization q - 1 := by omega
    rw [this]; exact_mod_cast Iff.rfl
  constructor
  · intro h
    apply excess_dvd hW'
    intro q hq
    exact (Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization hW' |>.mpr
      ((loc q hq).mp (h q hq))
  · intro h q hq
    rw [loc q hq]
    have := (Nat.factorization_le_iff_dvd (excess_ne_zero N) hW').mpr h q
    rw [factorization_excess] at this
    simpa [hq] using this

/-- **The archimedean field is abc (multiplicative form), for every per-prime datum.** -/
theorem archField_iff_abcMul (S : PerPrimeSMTData) (ε K : ℝ) :
    ArchField S ε K ↔ AbcMul ε K := by
  constructor
  · intro h a b ha hb hab
    obtain ⟨W, hW, hglue, hsz⟩ := h a b ha hb hab
    set N := a * b * (a + b) with hN
    have hN0 : N ≠ 0 := by positivity
    have hE := (glue_iff_excess S ha hb hab hW).mp hglue
    have hEle : (excess N : ℝ) ≤ |(W : ℝ)| := by
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hW) hE
      have h2 : ((W.natAbs : ℕ) : ℝ) = |(W : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [← h2]; exact_mod_cast this
    have hER : (excess N : ℝ) * rad N = (a : ℝ) * b * ((a + b : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, excess_mul_rad hN0, hN]; push_cast; ring
    have hr : (0 : ℝ) ≤ rad N := by positivity
    have hab0 : (0 : ℝ) < (a : ℝ) * b := by positivity
    have : (a : ℝ) * b * ((a + b : ℕ) : ℝ) ≤
        (a : ℝ) * b * (K * ((a + b : ℕ) : ℝ) ^ ε * rad N) := by
      rw [← hER]
      calc (excess N : ℝ) * rad N ≤ (K * a * b * ((a + b : ℕ) : ℝ) ^ ε) * rad N :=
            mul_le_mul_of_nonneg_right (hEle.trans hsz) hr
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hab0
  · intro h a b ha hb hab
    set N := a * b * (a + b) with hN
    have hN0 : N ≠ 0 := by positivity
    have hW : ((excess N : ℕ) : ℤ) ≠ 0 := by exact_mod_cast excess_ne_zero N
    refine ⟨_, hW, (glue_iff_excess S ha hb hab hW).mpr (by simp [hN]), ?_⟩
    have hER : (excess N : ℝ) * rad N = (a : ℝ) * b * ((a + b : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, excess_mul_rad hN0, hN]; push_cast; ring
    have hr : (0 : ℝ) < rad N := by exact_mod_cast Nat.pos_of_ne_zero (rad_ne_zero N)
    have hc := h a b ha hb hab
    have hab0 : (0 : ℝ) ≤ (a : ℝ) * b := by positivity
    have : (excess N : ℝ) * rad N ≤ (K * a * b * ((a + b : ℕ) : ℝ) ^ ε) * rad N := by
      rw [hER]
      calc (a : ℝ) * b * ((a + b : ℕ) : ℝ) ≤ (a : ℝ) * b * (K * ((a + b : ℕ) : ℝ) ^ ε * rad N) :=
            mul_le_mul_of_nonneg_left hc hab0
        _ = _ := by ring
    have h2 := le_of_mul_le_mul_right this hr
    simpa using h2

/-- Per-triple logarithmic dictionary. -/
lemma mul_form_iff_log {c R K ε : ℝ} (hc : 0 < c) (hR : 0 < R) (hK : 0 < K) (hε : ε < 1) :
    c ≤ K * c ^ ε * R ↔ Real.log c ≤ (1 + ε / (1 - ε)) * Real.log R + Real.log K / (1 - ε) := by
  have h1 : 0 < 1 - ε := by linarith
  rw [← Real.log_le_log_iff hc (by positivity), Real.log_mul (by positivity) hR.ne',
    Real.log_mul hK.ne' (by positivity), Real.log_rpow hc]
  have e : (1 + ε / (1 - ε)) * Real.log R + Real.log K / (1 - ε)
      = (Real.log R + Real.log K) / (1 - ε) := by field_simp; ring
  rw [e, le_div_iff₀ h1]
  constructor <;> intro h <;> nlinarith

lemma log_rad_eq_logRad (n : ℕ) : Real.log (rad n) = P1Truncated.logRad n := by
  rw [log_rad]; rfl

/-- **Dictionary to `AbcHolds`** (ε < 1, K > 0): `c ≤ K c^ε rad ⇔ abc(ε/(1−ε), log K/(1−ε))`. -/
theorem abcMul_iff_abcHolds {ε K : ℝ} (hε : ε < 1) (hK : 0 < K) :
    AbcMul ε K ↔ P1Truncated.AbcHolds (ε / (1 - ε)) (Real.log K / (1 - ε)) := by
  constructor
  · intro h a b c ha hb hab hs
    subst hs
    have hR : (0 : ℝ) < rad (a * b * (a + b)) := by exact_mod_cast Nat.pos_of_ne_zero (rad_ne_zero _)
    have := (mul_form_iff_log (by positivity) hR hK hε).mp (h a b ha hb hab)
    rwa [log_rad_eq_logRad] at this
  · intro h a b ha hb hab
    have hR : (0 : ℝ) < rad (a * b * (a + b)) := by exact_mod_cast Nat.pos_of_ne_zero (rad_ne_zero _)
    rw [mul_form_iff_log (by positivity) hR hK hε, log_rad_eq_logRad]
    exact h a b (a + b) ha hb hab rfl

/-- **Archimedean field ⇒ abc.** -/
theorem abc_of_archField (S : PerPrimeSMTData) {ε K : ℝ} (hε : ε < 1) (hK : 0 < K)
    (h : ArchField S ε K) : P1Truncated.AbcHolds (ε / (1 - ε)) (Real.log K / (1 - ε)) :=
  (abcMul_iff_abcHolds hε hK).mp ((archField_iff_abcMul S ε K).mp h)

/-- **Archimedean field ⇔ abc(ε)** (ε < 1, K > 0). -/
theorem archField_iff_abcHolds (S : PerPrimeSMTData) {ε K : ℝ} (hε : ε < 1) (hK : 0 < K) :
    ArchField S ε K ↔ P1Truncated.AbcHolds (ε / (1 - ε)) (Real.log K / (1 - ε)) :=
  (archField_iff_abcMul S ε K).trans (abcMul_iff_abcHolds hε hK)

/-- **ε = 0: the archimedean field fails for every K and every per-prime datum.** -/
theorem not_archField_zero (S : PerPrimeSMTData) (K : ℝ) : ¬ ArchField S 0 K := by
  intro h
  rcases le_or_gt K 0 with hK | hK
  · have := (archField_iff_abcMul S 0 K).mp h 1 1 one_pos one_pos (Nat.coprime_one_left 1)
    have hr : (0 : ℝ) ≤ rad (1 * 1 * (1 + 1)) := by positivity
    simp only [Real.rpow_zero, mul_one] at this
    norm_num at this
    nlinarith
  · have := abc_of_archField S (by norm_num) hK h
    simp only [sub_zero, zero_div, div_one] at this
    exact not_abcHolds_zero _ this

/-- **ε ≥ 1 is trivial** (K ≥ 1): `W = abc/rad` always fits. -/
theorem archField_of_one_le (S : PerPrimeSMTData) {ε K : ℝ} (hε : 1 ≤ ε) (hK : 1 ≤ K) :
    ArchField S ε K := by
  rw [archField_iff_abcMul]
  intro a b ha hb hab
  have hc : (1 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ a + b by omega)
  have hR : (1 : ℝ) ≤ rad (a * b * (a + b)) := by exact_mod_cast Nat.pos_of_ne_zero (rad_ne_zero _)
  have h1 : ((a + b : ℕ) : ℝ) ≤ ((a + b : ℕ) : ℝ) ^ ε := by
    calc ((a + b : ℕ) : ℝ) = ((a + b : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hc hε
  have h2 : (0 : ℝ) ≤ ((a + b : ℕ) : ℝ) ^ ε := by positivity
  calc ((a + b : ℕ) : ℝ) ≤ 1 * ((a + b : ℕ) : ℝ) ^ ε * 1 := by simpa using h1
    _ ≤ K * ((a + b : ℕ) : ℝ) ^ ε * rad (a * b * (a + b)) := by
      gcongr

/-- **ε = 0, integer K: the archimedean field is the round-3 glued Wronskian, verbatim**
(via `glued_wronskian_iff`). -/
theorem archField_zero_iff_glued (S : PerPrimeSMTData) (K : ℕ) :
    ArchField S 0 K ↔ ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
      ∃ W : ℕ, W ≠ 0 ∧ (∀ q ∈ (a * b * (a + b)).primeFactors,
        q ^ ((a * b * (a + b)).factorization q - 1) ∣ W) ∧ W ≤ K * (a * b) := by
  rw [archField_iff_abcMul]
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun ha =>
    forall_congr' fun hb => forall_congr' fun _ => ?_
  rw [glued_wronskian_iff ha hb K]
  simp only [Real.rpow_zero, mul_one]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

/-- **The abc conjecture ⇔ the archimedean field, for any per-prime datum.** -/
theorem abc_conjecture_iff_archField (S : PerPrimeSMTData) :
    (∀ ε' > 0, ∃ C, P1Truncated.AbcHolds ε' C) ↔
      (∀ ε, 0 < ε → ε < 1 → ∃ K > 0, ArchField S ε K) := by
  constructor
  · intro h ε h0 h1
    obtain ⟨C, hC⟩ := h (ε / (1 - ε)) (div_pos h0 (by linarith))
    refine ⟨Real.exp (C * (1 - ε)), Real.exp_pos _, (archField_iff_abcHolds S h1 (Real.exp_pos _)).mpr ?_⟩
    have : Real.log (Real.exp (C * (1 - ε))) / (1 - ε) = C := by
      rw [Real.log_exp]; field_simp [show (1 - ε) ≠ 0 by linarith]
    rwa [this]
  · intro h ε' hε'
    have hlt : ε' / (1 + ε') < 1 := by rw [div_lt_one (by linarith)]; linarith
    obtain ⟨K, hK, hA⟩ := h (ε' / (1 + ε')) (div_pos hε' (by linarith)) hlt
    have := abc_of_archField S hlt hK hA
    have e1 : 1 - ε' / (1 + ε') = 1 / (1 + ε') := by field_simp; ring
    have e2 : ε' / (1 + ε') / (1 - ε' / (1 + ε')) = ε' := by rw [e1]; field_simp
    rw [e2] at this
    exact ⟨_, this⟩

/-- **"The only missing piece is at ∞."** Over ℤ: (i) a per-prime datum exists (all local
fields proved); (ii) it is unique; (iii) for every datum the remaining archimedean field is
equivalent to abc(ε) and false at ε = 0. -/
theorem only_archimedean_missing :
    (∃ _ : PerPrimeSMTData, True) ∧
    (∀ S T : PerPrimeSMTData, ∀ p, p.Prime → S.δ p = T.δ p) ∧
    (∀ S : PerPrimeSMTData, ∀ ε K : ℝ, ε < 1 → 0 < K →
      (ArchField S ε K ↔ P1Truncated.AbcHolds (ε / (1 - ε)) (Real.log K / (1 - ε)))) ∧
    (∀ S : PerPrimeSMTData, ∀ K, ¬ ArchField S 0 K) :=
  ⟨⟨buium, trivial⟩,
   fun S T p hp => funext fun x => by rw [S.δ_eq_delta hp, T.δ_eq_delta hp],
   fun S _ _ hε hK => archField_iff_abcHolds S hε hK,
   not_archField_zero⟩

end Part2

/-! ## Part 3: one global object gives all fields (function field) vs ℤ -/

section Part3

open AdelesModPrimes.DeltaWronskian

/-- **Per-place data on a ring.** At each place `P` a local Wronskian `Wloc P a b` that drops
the multiplicity of every leg by at most one. -/
structure PlaceData (R : Type*) [CommRing R] where
  IsPlace : R → Prop
  Wloc : R → R → R → R
  drop : ∀ P, IsPlace P → ∀ a b : R, IsCoprime a b → ∀ x, (x = a ∨ x = b ∨ x = a + b) →
    emultiplicity P x ≤ emultiplicity P (Wloc P a b) + 1

/-- **The archimedean (gluing + size) field**: one nonzero `W`, at least as divisible as each
local Wronskian at each place dividing `abc`, with `size W ≤ bound`. -/
def GluedArch {R : Type*} [CommRing R] (D : PlaceData R) (size : R → ℝ) (bound : ℝ) (a b : R) :
    Prop :=
  ∃ W : R, W ≠ 0 ∧
    (∀ P, D.IsPlace P → P ∣ a * b * (a + b) → emultiplicity P (D.Wloc P a b) ≤ emultiplicity P W)
    ∧ size W ≤ bound

/-- Glued drop: the glued `W` inherits the drop at every place in the support. -/
lemma GluedArch.drop {R : Type*} [CommRing R] {D : PlaceData R} {size : R → ℝ} {bound : ℝ}
    {a b : R} (hab : IsCoprime a b) (h : GluedArch D size bound a b) :
    ∃ W : R, W ≠ 0 ∧ size W ≤ bound ∧ ∀ P, D.IsPlace P → P ∣ a * b * (a + b) →
      ∀ x, (x = a ∨ x = b ∨ x = a + b) → emultiplicity P x ≤ emultiplicity P W + 1 := by
  obtain ⟨W, hW, hg, hs⟩ := h
  exact ⟨W, hW, hs, fun P hP hd x hx =>
    (D.drop P hP a b hab x hx).trans (add_le_add (hg P hP hd) le_rfl)⟩

variable {k : Type*} [Field k] [DecidableEq k]

lemma emult_le_divRadical (P x : k[X]) (hP : Prime P) :
    emultiplicity P x ≤ emultiplicity P (EuclideanDomain.divRadical x) + 1 := by
  conv_lhs => rw [← EuclideanDomain.radical_mul_divRadical (a := x)]
  rw [emultiplicity_mul hP, add_comm]
  have hsq := (squarefree_iff_emultiplicity_le_one (radical x)).mp
    UniqueFactorizationMonoid.squarefree_radical P
  rcases hsq with h | h
  · exact add_le_add le_rfl h
  · exact absurd h hP.not_isUnit

lemma divRadical_dvd_wronskian (a b x : k[X]) (hx : x = a ∨ x = b ∨ x = a + b) :
    EuclideanDomain.divRadical x ∣ wronskian a b := by
  have dd : ∀ y : k[X], EuclideanDomain.divRadical y ∣ y :=
    fun y => Dvd.intro_left _ EuclideanDomain.radical_mul_divRadical
  have dD : ∀ y : k[X], EuclideanDomain.divRadical y ∣ derivative y := divRadical_dvd_derivative
  unfold wronskian
  rcases hx with rfl | rfl | rfl
  · exact dvd_sub (dvd_mul_of_dvd_left (dd _) _) (dvd_mul_of_dvd_left (dD _) _)
  · exact dvd_sub (dvd_mul_of_dvd_right (dD _) _) (dvd_mul_of_dvd_right (dd _) _)
  · have e : a * derivative b - derivative a * b
        = a * derivative (a + b) - derivative a * (a + b) := by rw [derivative_add]; ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right (dD _) _) (dvd_mul_of_dvd_right (dd _) _)

/-- **The function-field instance.** Places = primes of `k[X]`; the local Wronskian at EVERY
place is the one global `wronskian a b = a b′ − a′ b`. The drop holds at every place, in any
characteristic, with no coprimality used. -/
noncomputable def ffPlaceData (k : Type*) [Field k] [DecidableEq k] : PlaceData k[X] where
  IsPlace P := Prime P
  Wloc _ a b := wronskian a b
  drop P hP a b _ x hx :=
    (emult_le_divRadical P x hP).trans
      (add_le_add (emultiplicity_le_emultiplicity_of_dvd_right
        (divRadical_dvd_wronskian a b x hx)) le_rfl)

/-- **One global object gives all fields at once.** On `k[X]`, for every nondegenerate pair,
the global Wronskian is simultaneously (i) the local Wronskian at every finite place (gluing is
`le_rfl`), and (ii) satisfies the archimedean field at the place `∞`:
`deg W ≤ deg a + deg b − 1`, i.e. `v_∞(W) ≥ v_∞(a) + v_∞(b) + 1`. -/
theorem ff_gluedArch {a b : k[X]} (hW : wronskian a b ≠ 0) :
    GluedArch (ffPlaceData k) (fun W => (W.natDegree : ℝ))
      ((a.natDegree : ℝ) + b.natDegree - 1) a b := by
  refine ⟨wronskian a b, hW, fun P _ _ => le_rfl, ?_⟩
  have h := natDegree_wronskian_lt_add hW
  have h' : ((wronskian a b).natDegree : ℝ) + 1 ≤ (a.natDegree : ℝ) + b.natDegree := by
    exact_mod_cast h
  simp only
  linarith

/-- **ℤ instance from a per-prime datum.** Places = rational primes; the local Wronskian at
`p` is `W3_p`, a DIFFERENT object at each place. -/
def intPlaceData (S : PerPrimeSMTData) : PlaceData ℤ where
  IsPlace P := ∃ p : ℕ, p.Prime ∧ P = p
  Wloc P a b := S.W3 P.natAbs a b
  drop := by
    rintro P ⟨p, hp, rfl⟩ a b hab x hx
    simp only [Int.natAbs_natCast]
    by_cases hpd : (p : ℤ) ∣ a * b * (a + b)
    · have hd := S.drop p hp a b hab hpd
      change emultiplicity (p : ℤ) (S.W3 p a b) + 1 = _ at hd
      rw [hd]
      apply emultiplicity_le_emultiplicity_of_dvd_right
      rcases hx with rfl | rfl | rfl
      · exact ⟨b * (x + b), by ring⟩
      · exact ⟨a * (a + x), by ring⟩
      · exact dvd_mul_left _ _
    · have hpx : ¬ (p : ℤ) ∣ x := by
        intro h; apply hpd
        rcases hx with rfl | rfl | rfl
        · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _
        · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left h _) _
        · exact Dvd.dvd.mul_left h _
      rw [emultiplicity_eq_zero.mpr hpx]
      exact zero_le

/-- On ℤ the generic archimedean field, at every coprime triple, is `ArchField`. -/
theorem int_gluedArch_iff (S : PerPrimeSMTData) (ε K : ℝ) :
    (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
      GluedArch (intPlaceData S) (fun W => |(W : ℝ)|)
        (K * a * b * ((a + b : ℕ) : ℝ) ^ ε) (a : ℤ) (b : ℤ)) ↔ ArchField S ε K := by
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun ha =>
    forall_congr' fun hb => forall_congr' fun _ => ?_
  have hNZ : ((a * b * (a + b) : ℕ) : ℤ) = (a : ℤ) * b * (a + b) := by push_cast; ring
  have hN0 : a * b * (a + b) ≠ 0 := by positivity
  constructor
  · rintro ⟨W, hW, hg, hs⟩
    refine ⟨W, hW, fun q hq => ?_, hs⟩
    have hqp := Nat.prime_of_mem_primeFactors hq
    have := hg (q : ℤ) ⟨q, hqp, rfl⟩
      (by rw [← hNZ]; exact Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hq))
    simpa [intPlaceData] using this
  · rintro ⟨W, hW, hg, hs⟩
    refine ⟨W, hW, ?_, hs⟩
    rintro P ⟨q, hq, rfl⟩ hd
    have hq' : q ∈ (a * b * (a + b)).primeFactors := by
      rw [← hNZ] at hd
      exact Nat.mem_primeFactors.mpr ⟨hq, Int.natCast_dvd_natCast.mp hd, hN0⟩
    simpa [intPlaceData] using hg q hq'

end Part3

/-! ## Axioms -/

#print axioms count_step
#print axioms RelaxedSMTData.second_main_ε
#print axioms relaxed_int_W_eq_zero
#print axioms not_relaxed_nondeg
#print axioms legInvariant_one_eq_zero
#print axioms abc_of_intNondegε
#print axioms intNondegε_of_abc
#print axioms intNondegε_iff
#print axioms abcHolds_iff_intNondegε
#print axioms not_intNondegε_zero
#print axioms intNondegε_of_one_le
#print axioms abc_conjecture_iff_intNondegε
#print axioms PerPrimeSMTData.δ_eq_delta
#print axioms PerPrimeSMTData.W3_eq
#print axioms PerPrimeSMTData.log_rad_truncation
#print axioms buium
#print axioms glue_iff_excess
#print axioms archField_iff_abcMul
#print axioms abcMul_iff_abcHolds
#print axioms abc_of_archField
#print axioms archField_iff_abcHolds
#print axioms not_archField_zero
#print axioms archField_of_one_le
#print axioms archField_zero_iff_glued
#print axioms abc_conjecture_iff_archField
#print axioms only_archimedean_missing
#print axioms ffPlaceData
#print axioms ff_gluedArch
#print axioms intPlaceData
#print axioms int_gluedArch_iff

end AdelesModPrimes.EpsTemplate
