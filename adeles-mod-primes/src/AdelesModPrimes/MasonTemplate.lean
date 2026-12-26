import Mathlib
import AdelesModPrimes.P1Truncated

/-!
# MasonTemplate: the function-field template where the second main theorem IS a theorem

Round 3, slug `mason-template`.

## Part A (FF analogue of `P1Truncated`, names with suffix `FF`)
`k` a field, triples `a + b = c` in `k[X]`, the point `(a : c)` of `ℙ¹(k(t)) ∖ {0, 1, ∞}`.
Places of `k(t)`: monic irreducibles `P` (finite) and `∞`.
* `htFF`    : `h(P) = max(deg a, deg b, deg c)`                  (clause-1 datum)
* `countFF` : `N_D = Σ_{P ∈ normalizedFactors(abc)} deg P`         (`= deg (abc)`)
* `truncFF` : `N⁽¹⁾_D = Σ_{P ∈ primeFactors(abc)} deg P`           (`= deg rad(abc)`)
* `proxFF`  : `m_{D,∞} = Σ_{s ∈ {a,b,c}} (h − deg s)`              (local Weil function at `∞`)
Theorems: `countFF_eq`, `truncFF_eq`, `first_mainFF` (exact: `N_D + m_∞ = 3h`),
`truncFF_le_countFF`, and from Mathlib's `Polynomial.abc` (Mason–Stothers):
`vojtaFF_mason : VojtaFF 0 (-1)` and `defectFF_mason` (defect form, `ε = 0`, `C = −1`),
with the equivalence `vojtaFF_iff_defectFF` (same shape as `P1Truncated.vojtaP1_iff_defect`).

## Part B (abstract template)
`SecondMainTheoremData A R`: a derivation `D : Derivation A R R` (Leibniz, kills `A`),
a size `R → ℝ` (additive on products, monotone under divisibility), a factorisation
`x = rad x * drad x` with `drad x ∣ D x` (truncation), and the archimedean degree bound
`size (W a b) ≤ size a + size b − κ` for the Wronskian `W a b = a·Db − Da·b` when `W ≠ 0`.
`SecondMainTheoremData.second_main`: for coprime nonzero `a + b = c` with `W a b ≠ 0`,
`size s ≤ N⁽¹⁾ − κ` for `s = a, b, c`, where `N⁽¹⁾ = Σ size (rad s)`.
`ffData k` instantiates it on `k[X]` (κ = 1) and recovers Mason–Stothers (`mason_of_template`).

## Part C (the gap over ℤ, one hypothesis)
* `derivation_int_eq_zero`: every `Derivation ℤ ℤ ℤ` is `0`;
* `wronskian_int_eq_zero`: so for every datum on `ℤ`, `W a b = 0` for all `a b`:
  the nondegeneracy hypothesis `W a b ≠ 0` is never satisfied, the conclusion is vacuous;
* `intData κ`: every OTHER field is satisfiable on `ℤ` with the true size `log |·|`, the
  true radical and any `κ`;
* `not_abcHolds_zero`: and the ε = 0 conclusion itself is false over ℚ for every constant
  (`¬ P1Truncated.AbcHolds 0 C`, family `1 + (3^{2^{n+1}} − 1) = 3^{2^{n+1}}`), so no
  replacement of the derivation field can restore the template with `ε = 0`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace AdelesModPrimes.MasonTemplate

open Polynomial UniqueFactorizationMonoid

/-! ## Part A -/

section PartA

variable {k : Type*} [Field k] [DecidableEq k]

/-- Height `h(P) = max(deg a, deg b, deg c)` of the point `(a : b : c)` on the line `X + Y = Z`. -/
noncomputable def htFF (a b c : k[X]) : ℝ :=
  ((max (max a.natDegree b.natDegree) c.natDegree : ℕ) : ℝ)

/-- Counting function `N_D = Σ_P ord_P(abc) · deg P` over the finite places. -/
noncomputable def countFF (a b c : k[X]) : ℝ :=
  (((normalizedFactors (a * b * c)).map natDegree).sum : ℕ)

/-- Truncated counting function `N⁽¹⁾_D = Σ_{P ∣ abc} deg P` over the finite places. -/
noncomputable def truncFF (a b c : k[X]) : ℝ :=
  ((∑ P ∈ primeFactors (a * b * c), P.natDegree : ℕ) : ℝ)

/-- Local Weil function of the section `s` at the place `∞`: `h − deg s`. -/
noncomputable def lamInfFF (a b c s : k[X]) : ℝ := htFF a b c - (s.natDegree : ℝ)

/-- Proximity at `∞`: `m_{D,∞} = Σ_{s ∈ {a, b, c}} (h − deg s)`. -/
noncomputable def proxFF (a b c : k[X]) : ℝ := lamInfFF a b c a + lamInfFF a b c b + lamInfFF a b c c

lemma natDegree_eq_of_associated' {p q : k[X]} (h : Associated p q) (hq : q ≠ 0) :
    p.natDegree = q.natDegree :=
  le_antisymm (natDegree_le_of_dvd h.dvd hq)
    (natDegree_le_of_dvd h.symm.dvd (h.ne_zero_iff.mpr hq))

/-- `N_D = deg(abc)`. -/
theorem countFF_eq {a b c : k[X]} (h : a * b * c ≠ 0) :
    countFF a b c = ((a * b * c).natDegree : ℝ) := by
  unfold countFF
  congr 1
  have h0 : (0 : k[X]) ∉ normalizedFactors (a * b * c) := zero_notMem_normalizedFactors _
  rw [← natDegree_multiset_prod (t := normalizedFactors (a * b * c)) h0]
  exact natDegree_eq_of_associated' (prod_normalizedFactors h) h

/-- `N⁽¹⁾_D = deg rad(abc)`. -/
theorem truncFF_eq (a b c : k[X]) : truncFF a b c = ((radical (a * b * c)).natDegree : ℝ) := by
  unfold truncFF radical
  congr 1
  rw [natDegree_prod]
  · rfl
  · intro P hP
    exact (prime_of_normalized_factor P (mem_primeFactors.mp hP)).ne_zero

theorem truncFF_le_countFF {a b c : k[X]} (h : a * b * c ≠ 0) : truncFF a b c ≤ countFF a b c := by
  rw [truncFF_eq, countFF_eq h]
  exact_mod_cast natDegree_radical_le

/-- **First main theorem over `k(t)` (exact)**: `N_D + m_{D,∞} = 3 h`. -/
theorem first_mainFF {a b c : k[X]} (h : a * b * c ≠ 0) :
    countFF a b c + proxFF a b c = 3 * htFF a b c := by
  have ha : a ≠ 0 := by rintro rfl; simp at h
  have hb : b ≠ 0 := by rintro rfl; simp at h
  have hc : c ≠ 0 := by rintro rfl; simp at h
  rw [countFF_eq h, natDegree_mul (mul_ne_zero ha hb) hc, natDegree_mul ha hb]
  unfold proxFF lamInfFF
  push_cast; ring

lemma htFF_nonneg (a b c : k[X]) : 0 ≤ htFF a b c := by unfold htFF; positivity

/-- Nondegeneracy: not all three derivatives vanish (the hypothesis of Mason–Stothers). -/
def NondegFF (a b c : k[X]) : Prop := ¬ (derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0)

/-- Vojta / truncated second main theorem over `k(t)`: `h ≤ (1+ε) N⁽¹⁾_D + C`. -/
def VojtaFF (k : Type*) [Field k] [DecidableEq k] (ε C : ℝ) : Prop :=
  ∀ a b c : k[X], a ≠ 0 → b ≠ 0 → c ≠ 0 → IsCoprime a b → a + b = c → NondegFF a b c →
    htFF a b c ≤ (1 + ε) * truncFF a b c + C

/-- Defect form (Nevanlinna SMT for three points), same shape as `P1Truncated.vojtaP1_iff_defect`. -/
def DefectFF (k : Type*) [Field k] [DecidableEq k] (ε C : ℝ) : Prop :=
  ∀ a b c : k[X], a ≠ 0 → b ≠ 0 → c ≠ 0 → IsCoprime a b → a + b = c → NondegFF a b c →
    (1 + ε) * (proxFF a b c + (countFF a b c - truncFF a b c)) ≤ (2 + 3 * ε) * htFF a b c + C

theorem vojtaFF_iff_defectFF (ε C : ℝ) : VojtaFF k ε C ↔ DefectFF k ε C := by
  have e : ∀ a b c : k[X], a * b * c ≠ 0 →
      proxFF a b c + (countFF a b c - truncFF a b c) = 3 * htFF a b c - truncFF a b c := by
    intro a b c h; linarith [first_mainFF h]
  constructor
  · intro hV a b c ha hb hc hab hs hn
    rw [e a b c (mul_ne_zero (mul_ne_zero ha hb) hc)]
    have := hV a b c ha hb hc hab hs hn
    nlinarith
  · intro hD a b c ha hb hc hab hs hn
    have := hD a b c ha hb hc hab hs hn
    rw [e a b c (mul_ne_zero (mul_ne_zero ha hb) hc)] at this
    nlinarith

/-- **Mason–Stothers in the `P1Truncated` vocabulary** (from Mathlib's `Polynomial.abc`):
`h(P) ≤ N⁽¹⁾_D(P) − 1`, i.e. `VojtaFF 0 (−1)`. -/
theorem vojtaFF_mason : VojtaFF k 0 (-1) := by
  intro a b c ha hb hc hab hs hn
  have hsum : a + b + (-c) = 0 := by rw [hs]; ring
  have hm := Polynomial.abc ha hb (neg_ne_zero.mpr hc) hab hsum
  have hr : radical (a * b * -c) = radical (a * b * c) := by
    rw [mul_neg, UniqueFactorizationDomain.radical_neg]
  rw [hr, natDegree_neg] at hm
  rcases hm with ⟨h1, h2, h3⟩ | ⟨d1, d2, d3⟩
  · rw [truncFF_eq]
    unfold htFF
    have : max (max a.natDegree b.natDegree) c.natDegree + 1 ≤ (radical (a * b * c)).natDegree :=
      by omega
    have : ((max (max a.natDegree b.natDegree) c.natDegree : ℕ) : ℝ) + 1 ≤
        ((radical (a * b * c)).natDegree : ℝ) := by exact_mod_cast this
    linarith
  · exact absurd ⟨d1, d2, by simpa using d3⟩ hn

/-- **Defect form with `ε = 0`, `C = −1`**:
`m_{D,∞} + (N_D − N⁽¹⁾_D) ≤ 2 h − 1` (ramification + proximity ≤ (−deg K) h − 1). -/
theorem defectFF_mason : DefectFF k 0 (-1) := (vojtaFF_iff_defectFF 0 (-1)).mp vojtaFF_mason

/-- Char 0: nondegeneracy ⇔ not all of `a, b, c` constant. -/
lemma nondegFF_of_charZero [CharZero k] {a b c : k[X]} (h : 0 < max (max a.natDegree b.natDegree) c.natDegree) :
    NondegFF a b c := by
  rintro ⟨d1, d2, d3⟩
  rw [derivative_eq_zero] at d1 d2 d3
  omega

/-- Char 0 corollary: for coprime nonconstant `a + b = c`, `max deg ≤ deg rad(abc) − 1`. -/
theorem mason_charZero [CharZero k] {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hs : a + b = c) (hpos : 0 < max (max a.natDegree b.natDegree) c.natDegree) :
    htFF a b c ≤ truncFF a b c - 1 := by
  have := vojtaFF_mason a b c ha hb hc hab hs (nondegFF_of_charZero hpos)
  linarith

end PartA

/-! ## Part B: the abstract template -/

section PartB

/-- The data of a second main theorem in the Mason–Wronskian shape. -/
structure SecondMainTheoremData (A R : Type*) [CommRing A] [CommRing R] [Algebra A R] where
  /-- the derivation (Leibniz, `A`-linear, kills `A`) -/
  D : Derivation A R R
  /-- the size (`deg`, or `log |·|`) -/
  size : R → ℝ
  /-- radical and its cofactor -/
  rad : R → R
  drad : R → R
  /-- the constant in the archimedean degree bound -/
  κ : ℝ
  size_mul : ∀ x y, x ≠ 0 → y ≠ 0 → size (x * y) = size x + size y
  size_le_of_dvd : ∀ x y, x ∣ y → y ≠ 0 → size x ≤ size y
  rad_mul_drad : ∀ x, rad x * drad x = x
  /-- truncation: the non-reduced part divides the derivative (`f / rad f ∣ f'`) -/
  drad_dvd_D : ∀ x, drad x ∣ D x
  /-- archimedean degree bound on the Wronskian -/
  wronskian_bound : ∀ a b, a * D b - D a * b ≠ 0 → size (a * D b - D a * b) ≤ size a + size b - κ

namespace SecondMainTheoremData

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] [IsDomain R]
  (S : SecondMainTheoremData A R)

/-- The Wronskian of the datum. -/
def W (a b : R) : R := a * S.D b - S.D a * b

/-- The truncated count `N⁽¹⁾ = size rad a + size rad b + size rad c`. -/
noncomputable def trunc (a b c : R) : ℝ := S.size (S.rad a) + S.size (S.rad b) + S.size (S.rad c)

lemma drad_dvd (x : R) : S.drad x ∣ x := ⟨S.rad x, by rw [mul_comm, S.rad_mul_drad]⟩

lemma rad_ne_zero {x : R} (hx : x ≠ 0) : S.rad x ≠ 0 := by
  intro h; apply hx; rw [← S.rad_mul_drad x, h, zero_mul]

lemma drad_ne_zero {x : R} (hx : x ≠ 0) : S.drad x ≠ 0 := by
  intro h; apply hx; rw [← S.rad_mul_drad x, h, mul_zero]

lemma size_split {x : R} (hx : x ≠ 0) : S.size x = S.size (S.rad x) + S.size (S.drad x) := by
  conv_lhs => rw [← S.rad_mul_drad x]
  exact S.size_mul _ _ (S.rad_ne_zero hx) (S.drad_ne_zero hx)

lemma drad_dvd_W_left (x y : R) : S.drad x ∣ S.W x y :=
  dvd_sub (dvd_mul_of_dvd_left (S.drad_dvd x) _) (dvd_mul_of_dvd_left (S.drad_dvd_D x) _)

lemma drad_dvd_W_right (x y : R) : S.drad y ∣ S.W x y :=
  dvd_sub (dvd_mul_of_dvd_right (S.drad_dvd_D y) _) (dvd_mul_of_dvd_right (S.drad_dvd y) _)

lemma W_add_right (a b : R) : S.W a (a + b) = S.W a b := by
  unfold W; rw [S.D.map_add]; ring

lemma W_swap (a b : R) : S.W b a = - S.W a b := by unfold W; ring

/-- The core counting step, generic in the pair used for the Wronskian. -/
lemma core {x y z w : R} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (hdvd : S.drad x * S.drad y * S.drad z ∣ w)
    (hb : S.size w ≤ S.size x + S.size y - S.κ) :
    S.size z ≤ S.size (S.rad x) + S.size (S.rad y) + S.size (S.rad z) - S.κ := by
  have h1 := S.size_le_of_dvd _ _ hdvd hw
  rw [S.size_mul _ _ (mul_ne_zero (S.drad_ne_zero hx) (S.drad_ne_zero hy)) (S.drad_ne_zero hz),
    S.size_mul _ _ (S.drad_ne_zero hx) (S.drad_ne_zero hy)] at h1
  rw [S.size_split hx, S.size_split hy] at hb
  have := S.size_split hz
  linarith

lemma coprime_add {a b : R} (h : IsCoprime a b) : IsCoprime a (a + b) := by
  have := h.add_mul_left_right 1; rwa [mul_one, add_comm] at this

/-- **Abstract second main theorem** (Mason–Stothers shape): for nonzero coprime `a + b = c`
with nondegenerate Wronskian, `size s ≤ N⁽¹⁾ − κ` for each `s ∈ {a, b, c}`. -/
theorem second_main {a b c : R} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : IsCoprime a b)
    (hs : a + b = c) (hW : S.W a b ≠ 0) :
    S.size a ≤ S.trunc a b c - S.κ ∧ S.size b ≤ S.trunc a b c - S.κ ∧
      S.size c ≤ S.trunc a b c - S.κ := by
  subst hs
  have hac : IsCoprime a (a + b) := coprime_add hab
  have hbc : IsCoprime b (a + b) := by
    have := coprime_add hab.symm; rwa [add_comm] at this
  -- the three cofactors are pairwise coprime
  have dab : IsCoprime (S.drad a) (S.drad b) :=
    (hab.of_isCoprime_of_dvd_left (S.drad_dvd a)).of_isCoprime_of_dvd_right (S.drad_dvd b)
  have dac : IsCoprime (S.drad a) (S.drad (a + b)) :=
    (hac.of_isCoprime_of_dvd_left (S.drad_dvd a)).of_isCoprime_of_dvd_right (S.drad_dvd _)
  have dbc : IsCoprime (S.drad b) (S.drad (a + b)) :=
    (hbc.of_isCoprime_of_dvd_left (S.drad_dvd b)).of_isCoprime_of_dvd_right (S.drad_dvd _)
  have dvdW : S.drad a * S.drad b * S.drad (a + b) ∣ S.W a b := by
    refine (dac.mul_left dbc).mul_dvd (dab.mul_dvd (S.drad_dvd_W_left a b)
      (S.drad_dvd_W_right a b)) ?_
    rw [← S.W_add_right a b]; exact S.drad_dvd_W_right a (a + b)
  unfold trunc
  refine ⟨?_, ?_, ?_⟩
  · -- pair (b, c): `W b c = −W a b`
    have e : S.W b (a + b) = - S.W a b := by
      unfold W; rw [S.D.map_add]; ring
    have hW' : S.W b (a + b) ≠ 0 := by rw [e]; exact neg_ne_zero.mpr hW
    have := S.core hb hc ha hW'
      (by rw [e]; exact dvd_neg.mpr (by
        have : S.drad b * S.drad (a + b) * S.drad a = S.drad a * S.drad b * S.drad (a + b) := by ring
        rw [this]; exact dvdW))
      (S.wronskian_bound b (a + b) hW')
    linarith
  · -- pair (a, c): `W a c = W a b`
    have e : S.W a (a + b) = S.W a b := S.W_add_right a b
    have hW' : S.W a (a + b) ≠ 0 := by rw [e]; exact hW
    have := S.core ha hc hb hW'
      (by rw [e]; have : S.drad a * S.drad (a + b) * S.drad b
              = S.drad a * S.drad b * S.drad (a + b) := by ring
          rw [this]; exact dvdW)
      (S.wronskian_bound a (a + b) hW')
    linarith
  · have := S.core ha hb hc hW dvdW (S.wronskian_bound a b hW)
    linarith

end SecondMainTheoremData

/-- **The function-field instance**: `D = d/dt`, `size = deg`, `rad = radical`, `κ = 1`. -/
noncomputable def ffData (k : Type*) [Field k] [DecidableEq k] : SecondMainTheoremData k k[X] where
  D := derivative'
  size p := (p.natDegree : ℝ)
  rad := radical
  drad := EuclideanDomain.divRadical
  κ := 1
  size_mul x y hx hy := by simp [natDegree_mul hx hy]
  size_le_of_dvd x y h hy := by exact_mod_cast natDegree_le_of_dvd h hy
  rad_mul_drad x := EuclideanDomain.radical_mul_divRadical
  drad_dvd_D x := divRadical_dvd_derivative x
  wronskian_bound a b hw := by
    have h := natDegree_wronskian_lt_add (a := a) (b := b) (by simpa [wronskian] using hw)
    have h' : ((a * derivative b - derivative a * b).natDegree : ℝ) + 1 ≤
        (a.natDegree : ℝ) + b.natDegree := by
      exact_mod_cast (by simpa [wronskian] using h : (a * derivative b - derivative a * b).natDegree
        + 1 ≤ a.natDegree + b.natDegree)
    simp only [derivative'_apply]
    linarith

/-- The template's Wronskian on `k[X]` is Mathlib's `wronskian`. -/
lemma ffData_W {k : Type*} [Field k] [DecidableEq k] (a b : k[X]) :
    (ffData k).W a b = wronskian a b := by
  simp [SecondMainTheoremData.W, ffData, wronskian]

/-- **Mason–Stothers recovered from the template** (c-bound, in `P1Truncated` vocabulary):
`deg c ≤ deg rad a + deg rad b + deg rad c − 1`. -/
theorem mason_of_template {k : Type*} [Field k] [DecidableEq k] {a b c : k[X]} (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (hab : IsCoprime a b) (hs : a + b = c) (hn : NondegFF a b c) :
    htFF a b c ≤ (ffData k).trunc a b c - 1 := by
  have hW : (ffData k).W a b ≠ 0 := by
    rw [ffData_W]; intro h
    obtain ⟨d1, d2⟩ := hab.wronskian_eq_zero_iff.mp h
    exact hn ⟨d1, d2, by rw [← hs, derivative_add, d1, d2, add_zero]⟩
  obtain ⟨h1, h2, h3⟩ := (ffData k).second_main ha hb hc hab hs hW
  have e : (ffData k).κ = 1 := rfl
  simp only [e] at h1 h2 h3
  unfold htFF
  change (a.natDegree : ℝ) ≤ _ at h1
  change (b.natDegree : ℝ) ≤ _ at h2
  change (c.natDegree : ℝ) ≤ _ at h3
  rcases le_total a.natDegree b.natDegree with h | h <;>
    rcases le_total (max a.natDegree b.natDegree) c.natDegree with h' | h' <;>
    simp_all [max_eq_left, max_eq_right]

/-- For a coprime triple the template's `N⁽¹⁾ = Σ deg rad(s)` is `deg rad(abc) = truncFF`. -/
lemma ffData_trunc_eq {k : Type*} [Field k] [DecidableEq k] {a b c : k[X]} (_ha : a ≠ 0)
    (_hb : b ≠ 0) (_hc : c ≠ 0) (hab : IsCoprime a b) (hs : a + b = c) :
    (ffData k).trunc a b c = truncFF a b c := by
  subst hs
  have hac : IsCoprime a (a + b) := by
    have := hab.add_mul_left_right 1; rwa [mul_one, add_comm] at this
  have hbc : IsCoprime b (a + b) := by
    have := hab.symm.add_mul_left_right 1; rwa [mul_one] at this
  rw [truncFF_eq, radical_mul ((hac.mul_left hbc).isRelPrime), radical_mul hab.isRelPrime,
    natDegree_mul (mul_ne_zero radical_ne_zero radical_ne_zero) radical_ne_zero,
    natDegree_mul radical_ne_zero radical_ne_zero]
  simp [SecondMainTheoremData.trunc, ffData]

/-- Mason–Stothers from the template, stated exactly as `vojtaFF_mason`. -/
theorem vojtaFF_of_template {k : Type*} [Field k] [DecidableEq k] : VojtaFF k 0 (-1) := by
  intro a b c ha hb hc hab hs hn
  have := mason_of_template ha hb hc hab hs hn
  rw [ffData_trunc_eq ha hb hc hab hs] at this
  linarith

end PartB

/-! ## Part C: the gap over ℤ -/

section PartC

/-- `Der(ℤ) = 0`. -/
theorem derivation_int_eq_zero (D : Derivation ℤ ℤ ℤ) : D = 0 := by
  ext n
  have : n = algebraMap ℤ ℤ n := rfl
  rw [this, Derivation.map_algebraMap]; rfl

/-- Hence for every template datum on `ℤ` the Wronskian vanishes identically: the
nondegeneracy hypothesis `W a b ≠ 0` of `second_main` is never satisfied. -/
theorem wronskian_int_eq_zero (S : SecondMainTheoremData ℤ ℤ) (a b : ℤ) : S.W a b = 0 := by
  unfold SecondMainTheoremData.W
  rw [derivation_int_eq_zero S.D]; simp

/-- The real radical on `ℤ`. -/
def radZ (x : ℤ) : ℤ := ((∏ p ∈ x.natAbs.primeFactors, p : ℕ) : ℤ)

lemma radZ_dvd (x : ℤ) : radZ x ∣ x := by
  unfold radZ
  exact Int.natCast_dvd.mpr (Nat.prod_primeFactors_dvd _)

/-- **Every other field is satisfiable on `ℤ`**, with the true size `log |·|`, the true radical
and any constant `κ`: the derivation is forced to be `0`, which makes the degree bound vacuous. -/
noncomputable def intData (κ : ℝ) : SecondMainTheoremData ℤ ℤ where
  D := 0
  size x := Real.log |(x : ℝ)|
  rad := radZ
  drad x := x / radZ x
  κ := κ
  size_mul x y hx hy := by
    rw [Int.cast_mul, abs_mul]
    exact Real.log_mul (by simpa using hx) (by simpa using hy)
  size_le_of_dvd x y h hy := by
    have hx : x ≠ 0 := by rintro rfl; exact hy (zero_dvd_iff.mp h)
    apply Real.log_le_log (by simpa using hx)
    have := Int.le_of_dvd (abs_pos.mpr hy) ((abs_dvd_abs _ _).mpr h)
    exact_mod_cast this
  rad_mul_drad x := Int.mul_ediv_cancel' (radZ_dvd x)
  drad_dvd_D x := by simp
  wronskian_bound a b h := by simp at h

lemma intData_size_rad (κ : ℝ) (x : ℤ) :
    (intData κ).size ((intData κ).rad x) = P1Truncated.logRad x.natAbs := by
  change Real.log |((radZ x : ℤ) : ℝ)| = _
  rw [P1Truncated.logRad_eq_log_prod]
  unfold radZ
  push_cast
  rw [abs_of_nonneg (Finset.prod_nonneg fun p _ => by positivity)]

/-! ### ε = 0 is false over ℚ for every constant -/

lemma two_pow_dvd (n : ℕ) : 2 ^ (n + 3) ∣ 3 ^ (2 ^ (n + 1)) - 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hpos : 1 ≤ 3 ^ (2 ^ (n + 1)) := Nat.one_le_pow _ _ (by norm_num)
    have e : 3 ^ (2 ^ (n + 1 + 1)) - 1 = (3 ^ (2 ^ (n + 1)) - 1) * (3 ^ (2 ^ (n + 1)) + 1) := by
      rw [pow_succ 2 (n + 1), pow_mul]
      zify [hpos, Nat.one_le_pow 2 (3 ^ 2 ^ (n + 1)) (by omega)]
      ring
    rw [e, pow_succ]
    apply Nat.mul_dvd_mul ih
    have : Odd (3 ^ (2 ^ (n + 1))) := Odd.pow (by decide)
    exact (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr this)).two_dvd

lemma logRad_le_log {m : ℕ} (hm : m ≠ 0) : P1Truncated.logRad m ≤ Real.log m := by
  rw [P1Truncated.logRad_eq_log_prod]
  apply Real.log_le_log (Finset.prod_pos fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

lemma sum_insert_le' {s : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (a : ℕ) :
    ∑ i ∈ insert a s, f i ≤ f a + ∑ i ∈ s, f i := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]; linarith [hf a]
  · rw [Finset.sum_insert ha]

lemma logRad_mono_sub {m n : ℕ} (h : m.primeFactors ⊆ n.primeFactors) :
    P1Truncated.logRad m ≤ P1Truncated.logRad n := by
  unfold P1Truncated.logRad
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun p _ _ => Real.log_natCast_nonneg p

/-- `log rad(2^j m · 3^e) ≤ log 6 + log m`. -/
lemma logRad_bound {j m e : ℕ} (hm : m ≠ 0) :
    P1Truncated.logRad (2 ^ j * m * 3 ^ e) ≤ Real.log 6 + Real.log m := by
  have hsub : (2 ^ j * m * 3 ^ e).primeFactors ⊆ insert 2 (insert 3 m.primeFactors) := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    rcases (Nat.Prime.dvd_mul hp').mp hd with hd | hd
    · rcases (Nat.Prime.dvd_mul hp').mp hd with hd | hd
      · simp [(Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp (hp'.dvd_of_dvd_pow hd)]
      · simp [Nat.mem_primeFactors, hp', hd, hm]
    · simp [(Nat.prime_dvd_prime_iff_eq hp' Nat.prime_three).mp (hp'.dvd_of_dvd_pow hd)]
  have h1 : P1Truncated.logRad (2 ^ j * m * 3 ^ e) ≤
      Real.log 2 + (Real.log 3 + P1Truncated.logRad m) := by
    unfold P1Truncated.logRad
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.log_natCast_nonneg p).trans ?_
    have hf : ∀ i : ℕ, 0 ≤ Real.log (i : ℝ) := fun i => Real.log_natCast_nonneg i
    refine (sum_insert_le' hf 2).trans ?_
    have := sum_insert_le' (s := m.primeFactors) hf 3
    push_cast at this ⊢
    linarith
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith [logRad_le_log hm]

/-- **abc with ε = 0 is false for every constant** (`1 + (3^{2^{n+1}} − 1) = 3^{2^{n+1}}`):
the conclusion of the function-field template (ε = 0) cannot hold over ℚ, whatever replaces
the derivation. -/
theorem not_abcHolds_zero (C : ℝ) : ¬ P1Truncated.AbcHolds 0 C := by
  intro hA
  -- choose n with (n+3) log 2 > C + log 6
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + Real.log 6) / Real.log 2)
  set c := 3 ^ (2 ^ (n + 1)) with hcdef
  have hc1 : 1 ≤ c := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨m, hm⟩ := two_pow_dvd n
  have hc2 : 2 ≤ c := by
    have : 3 ≤ c := by
      have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) (Nat.one_le_two_pow (n := n + 1))
      simpa [hcdef] using this
    omega
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; omega
  have hb : 0 < c - 1 := by omega
  have hcop : Nat.Coprime 1 (c - 1) := Nat.coprime_one_left _
  have h := hA 1 (c - 1) c one_pos hb hcop (by omega)
  have hrad : P1Truncated.logRad ((c - 1) * c) ≤ Real.log 6 + Real.log m := by
    rw [hcdef, hm]; exact logRad_bound hm0
  -- log c ≥ (n+3) log 2 + log m
  have hcm : (2 : ℝ) ^ (n + 3) * m ≤ c := by
    have : 2 ^ (n + 3) * m ≤ c := by omega
    exact_mod_cast this
  have hlogc : (n + 3 : ℝ) * Real.log 2 + Real.log m ≤ Real.log c := by
    have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
    calc (n + 3 : ℝ) * Real.log 2 + Real.log m = Real.log ((2 : ℝ) ^ (n + 3) * m) := by
          rw [Real.log_mul (by positivity) hmpos.ne', Real.log_pow]; push_cast; ring
      _ ≤ Real.log c := Real.log_le_log (by positivity) hcm
  have hn' : C + Real.log 6 < n * Real.log 2 := by
    rwa [div_lt_iff₀ hl2] at hn
  simp only [add_zero, one_mul] at h
  nlinarith

/-! ### The gap as one named hypothesis -/

lemma logRad_mul_coprime {m n : ℕ} (h : Nat.Coprime m n) :
    P1Truncated.logRad (m * n) = P1Truncated.logRad m + P1Truncated.logRad n := by
  unfold P1Truncated.logRad
  rw [h.primeFactors_mul, Finset.sum_union h.disjoint_primeFactors]

/-- **The one hypothesis**: the template's Wronskian is nondegenerate on abc triples. -/
def IntNondeg (S : SecondMainTheoremData ℤ ℤ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → S.W (a : ℤ) (b : ℤ) ≠ 0

/-- **The template over ℤ yields abc**: with the true size and radical, the single hypothesis
`IntNondeg` (all other fields hold, `intData κ`) gives abc with `ε = 0`, `C = −κ`. -/
theorem abc_of_intNondeg (κ : ℝ) (hN : IntNondeg (intData κ)) : P1Truncated.AbcHolds 0 (-κ) := by
  intro a b c ha hb hab hs
  have hab' : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  have hc : 0 < c := by omega
  have hs' : (a : ℤ) + b = c := by exact_mod_cast hs
  obtain ⟨-, -, h3⟩ := (intData κ).second_main (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne')
    (by exact_mod_cast hc.ne') hab' hs' (hN a b ha hb hab)
  unfold SecondMainTheoremData.trunc at h3
  rw [intData_size_rad, intData_size_rad, intData_size_rad] at h3
  simp only [Int.natAbs_natCast] at h3
  have hac : Nat.Coprime a c := P1Truncated.coprime_ac hab hs
  have hbc : Nat.Coprime b c := P1Truncated.coprime_ac hab.symm (by omega)
  rw [logRad_mul_coprime (Nat.Coprime.mul_left hac hbc), logRad_mul_coprime hab]
  change Real.log |((c : ℤ) : ℝ)| ≤ _ - κ at h3
  have e : |((c : ℤ) : ℝ)| = (c : ℝ) := by push_cast; exact abs_of_nonneg (by positivity)
  rw [e] at h3
  have e2 : (intData κ).κ = κ := rfl
  linarith

/-- The hypothesis fails for EVERY datum on `ℤ`, because `Der ℤ = 0`. -/
theorem not_intNondeg (S : SecondMainTheoremData ℤ ℤ) : ¬ IntNondeg S :=
  fun h => h 1 1 one_pos one_pos (Nat.coprime_one_left 1) (wronskian_int_eq_zero S 1 1)

/-- And it would fail for any replacement of the derivation keeping the other fields: its
conclusion `abc(0, −κ)` is false for every `κ`. -/
theorem not_intNondeg' (κ : ℝ) : ¬ IntNondeg (intData κ) :=
  fun h => not_abcHolds_zero (-κ) (abc_of_intNondeg κ h)

end PartC

#print axioms first_mainFF
#print axioms countFF_eq
#print axioms truncFF_eq
#print axioms vojtaFF_mason
#print axioms defectFF_mason
#print axioms vojtaFF_iff_defectFF
#print axioms mason_charZero
#print axioms SecondMainTheoremData.second_main
#print axioms mason_of_template
#print axioms derivation_int_eq_zero
#print axioms wronskian_int_eq_zero
#print axioms intData_size_rad
#print axioms not_abcHolds_zero
#print axioms ffData_trunc_eq
#print axioms vojtaFF_of_template
#print axioms abc_of_intNondeg
#print axioms not_intNondeg
#print axioms not_intNondeg'

end AdelesModPrimes.MasonTemplate
