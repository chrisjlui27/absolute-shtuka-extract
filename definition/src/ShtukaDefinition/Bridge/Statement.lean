import Mathlib

/-!
# Bridge, statements: the archive's `AbcInequality` against Sernau's abc statements

Our chain (`src/AbsoluteShtuka/Chain`, Lean 4.34.1, Sutherland's archive of Alpöge's release) ends in
`AbcInequalityRationals.AbcStatement.AbcInequality`, reached from `Nonempty ArithmeticGaussianGeometry`
(34 fields). Sernau's refactor (`lsernau/abc-lean` @ `6b1a33c`, Lean 4.36.0) ends in
`Theorems.abc_explicit`, reached from `Nonempty (AdelicModel K)` (15 fields), and the candidate
Definition of this package (`SchmidtDatum` + `GaussianLayer`) is equivalent to the input of
Sernau's step 4 (`SchmidtDatum.localLogVolumeFamilyEquiv`).

The two models cannot be joined by a map of structures: `AdelicModel` has no Gaussian law (`chain`,
`normal`) and no product rule (`prod`), which a Rademacher model shows are not consequences of its
fields (`src/AbsoluteShtuka/GaussianLaw.lean`, PR #11), and `ArithmeticGaussianGeometry` has no
rotations, which `GaussianModel.action` requires. The trees also sit on different toolchains. They
are joined here at the conclusion instead.

* `AbcStatement` below is the archive's statement, copied verbatim from
  `src/Statements/AbcInequalityRationals.lean` of the extract (Mathlib only).
* `abcInequality_of_explicit`: Sernau's explicit statement implies the archive's, because his
  constant `exp (2 ^ 2 ^ (12 n + 89))` is at most the archive's `2 ^ 2 ^ 2 ^ (12 n + 90)`
  (`exp_le_tower`).
* `abc_of_abcInequality`: the archive's statement implies Sernau's `ε` form (`Statements.abc`).
* `abcInequality`: the archive's `AbcInequality`, proved by Sernau's tree. `Check.lean` shows that its
  proof reaches the existence theorems of steps 1–3 only through `LocalLogVolumeFamily.nonempty`,
  the statement the candidate Definition is equivalent to.
-/

open UniqueFactorizationMonoid

set_option linter.unusedVariables false

namespace ShtukaDefinition.Bridge

/-! ### The archive's statement, verbatim -/

namespace AbcStatement

def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

end AbcStatement

/-! ### Sernau's statements, verbatim from `Statements.lean` of `lsernau/abc-lean` -/

/-- `Statements.abc`. -/
def SernauAbc : Prop :=
  ∀ {ε : ℝ} (hε : 0 < ε),
    ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      c ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε)

/-- `Statements.abc_explicit`. -/
def SernauAbcExplicit : Prop :=
  ∀ (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c),
    c ≤ Real.exp (2 ^ 2 ^ (12 * n + 89)) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ)

open AbcStatement

/-! ### Comparison of the two statements -/

/-- The two radicals agree. -/
theorem naturalRadical_eq_radical (m : ℕ) : naturalRadical m = radical m :=
  (Nat.radical_eq_prod_primeFactors).symm

/-- `tower 3 (x + 1) = 2 ^ ((2 ^ 2 ^ x) ^ 2)`. -/
theorem tower_three_succ (x : ℕ) : tower 3 (x + 1) = 2 ^ ((2 ^ 2 ^ x) ^ 2) := by
  simp only [tower]
  rw [pow_succ, pow_mul]

/-- `exp Y ≤ 2 ^ (Y ^ 2)` for `Y = 2 ^ 2 ^ m`, `m ≥ 1`. -/
theorem exp_le_tower_succ (m : ℕ) (hm : 1 ≤ m) :
    Real.exp (2 ^ 2 ^ m) ≤ ((tower 3 (m + 1) : ℕ) : ℝ) := by
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = 2 ^ 2 ^ m := ⟨_, rfl⟩
  have hcast : (2 : ℝ) ^ 2 ^ m = (Y : ℝ) := by rw [hY]; push_cast; rfl
  have htow : tower 3 (m + 1) = 2 ^ (Y ^ 2) := by rw [tower_three_succ, hY]
  have h4 : (4 : ℝ) ≤ Y := by
    have : 4 ≤ Y := by
      rw [hY]
      calc 4 = 2 ^ 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm)
    exact_mod_cast this
  have hpow : (((2 ^ (Y ^ 2) : ℕ)) : ℝ) = Real.exp (((Y ^ 2 : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    push_cast
    ring
  rw [hcast, htow, hpow, Real.exp_le_exp]
  have hl := Real.log_two_gt_d9
  push_cast
  nlinarith

/-- Sernau's constant is at most the archive's: `exp Y ≤ 2 ^ (Y ^ 2)` for `Y = 2 ^ 2 ^ (12 n + 89)`. -/
theorem exp_le_tower (n : ℕ) :
    Real.exp (2 ^ 2 ^ (12 * n + 89)) ≤ ((tower 3 (12 * n + 90) : ℕ) : ℝ) :=
  exp_le_tower_succ (12 * n + 89) (by omega)

/-- **Sernau's explicit abc implies the archive's `AbcInequality`.** -/
theorem abcInequality_of_explicit (h : SernauAbcExplicit) : AbcInequality := by
  intro n a b c ha hb hco hc
  have key := h n ha hb hco hc
  rw [naturalRadical_eq_radical]
  refine key.trans ?_
  gcongr
  exact exp_le_tower n

/-- **The archive's `AbcInequality` implies Sernau's `ε` form of abc.** -/
theorem abc_of_abcInequality (h : AbcInequality) : SernauAbc := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨(tower 3 (12 * n + 90) : ℕ), fun a b c ha hb hco hc => ?_⟩
  have key := h n a b c ha hb hco hc
  rw [naturalRadical_eq_radical] at key
  refine key.trans ?_
  have hr : (1 : ℝ) ≤ ((radical (a * b * c) : ℕ) : ℝ) := by
    exact_mod_cast Nat.radical_pos _
  have hε' : (1 : ℝ) / (n + 1) ≤ ε := hn.le
  gcongr

end ShtukaDefinition.Bridge
