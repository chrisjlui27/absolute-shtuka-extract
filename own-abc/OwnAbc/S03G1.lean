import OwnAbc.S03Root
import P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialCondition

/-!
# Step 3a: the one-variable lemma G(1) from the elimination output

Status: **ours, given the elimination output** (the release's `PrimeIsAlgClosedCondition_2`, taken here as a
hypothesis). `step3-math.md`, §2.3, with the rounding done explicitly.

One Witt variable of length `m + 1`. Suppose `Q ≠ 0` has weight `≤ Mθ` and vanishes to order `> θ` at the Witt points
of `0, …, B`, where `B = m! (2(m+1)M + 1)^(m+1) < p`.
1. Replace `Q` by `Q^(N+1)`: weight `≤ MΘ`, order `> Θ`, with `Θ = (N+1)θ` as large as we like.
2. Take `γ = ⌈MΘ⌉`, `e = (2m+3)M + 1` and `δ = ⌈(γ+1)/e⌉`, and eliminate the `m` higher digits: `R ≠ 0` in the level-0
   digit, `R ∈ idealDep(c, Q)^ρ` with `c = (2m+1)δ`, and `wt R ≤ γ m! e^m ρ`.
3. Generators `D_I Q` (`wt I ≤ c`) vanish to order `> Θ − c`, so `R` vanishes to order `> ρ(Θ − c)`.
4. The numbers: `M e^(m+1) < (2M+1)(2(m+1)M+1)^(m+1)`, because `(1 + x)^k ≤ 2` when `2kx ≤ 1`. For `Θ` large this gives
   `γ m! e^m ≤ B (Θ − c)`, and the root count at level 0 gives `R = 0`.
-/

noncomputable section

namespace OwnAbc.Step3
open MvPolynomial OwnAbc.WittWeight OwnAbc.WittTaylor
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittCoordinateVanishing

section Numbers

/-- `(a + M)^k ≤ 2 a^k` when `2kM ≤ a`. -/
theorem add_pow_le_two {a M k : ℕ} (ha : 0 < a) (h : 2 * k * M ≤ a) :
    ((a + M : ℕ) : ℝ) ^ k ≤ 2 * (a : ℝ) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  set x : ℝ := M / a with hx
  have hx0 : 0 ≤ x := by positivity
  have hkx : 2 * ((k : ℝ) * x) ≤ 1 := by
    rw [hx, ← mul_div_assoc, ← mul_div_assoc, div_le_one ha']
    exact_mod_cast (show 2 * (k * M) ≤ a by linarith)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx1 : x ≤ 1 / 2 := by nlinarith
  have hB := one_add_mul_le_pow (a := -x) (by linarith) k
  have hprod : (1 + x) ^ k * (1 + -x) ^ k ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hpos : 0 ≤ (1 + x) ^ k := by positivity
  have h2 : (1 + x) ^ k ≤ 2 := by nlinarith
  have heq : ((a + M : ℕ) : ℝ) = a * (1 + x) := by
    rw [hx]; push_cast; field_simp
  rw [heq, mul_pow]
  nlinarith [pow_pos ha' k]

/-- The numbers of G(1): with `a = 2(m+1)M + 1` and `e = (2m+3)M + 1 = a + M`. -/
theorem key_numbers (m M : ℕ) (hM : 1 ≤ M) :
    M * ((2 * m + 3) * M + 1) ^ (m + 1) < (2 * M + 1) * (2 * (m + 1) * M + 1) ^ (m + 1) ∧
      ((2 * m + 3) * M + 1) ^ m ≤ (2 * (m + 1) * M + 1) ^ (m + 1) := by
  have he : (2 * m + 3) * M + 1 = (2 * (m + 1) * M + 1) + M := by ring
  have ha : 0 < 2 * (m + 1) * M + 1 := Nat.succ_pos _
  have h1 := add_pow_le_two (k := m + 1) ha (M := M) (by nlinarith)
  have h2 := add_pow_le_two (k := m) ha (M := M) (by nlinarith)
  rw [← he] at h1 h2
  have hapos : (0 : ℝ) < ((2 * (m + 1) * M + 1 : ℕ) : ℝ) ^ m := by positivity
  have ha3 : (3 : ℝ) ≤ ((2 * (m + 1) * M + 1 : ℕ) : ℝ) := by
    have : 3 ≤ 2 * (m + 1) * M + 1 := by nlinarith
    exact_mod_cast this
  constructor
  · have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hapos' : (0 : ℝ) < ((2 * (m + 1) * M + 1 : ℕ) : ℝ) ^ (m + 1) := by positivity
    have : (M : ℝ) * (((2 * m + 3) * M + 1 : ℕ) : ℝ) ^ (m + 1) <
        (2 * M + 1) * ((2 * (m + 1) * M + 1 : ℕ) : ℝ) ^ (m + 1) := by nlinarith
    exact_mod_cast this
  · have : (((2 * m + 3) * M + 1 : ℕ) : ℝ) ^ m ≤ ((2 * (m + 1) * M + 1 : ℕ) : ℝ) ^ (m + 1) := by
      rw [pow_succ]; nlinarith
    exact_mod_cast this

end Numbers

section Order
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} {dep : ι → ℕ} (K : Type) [Field K] (ω : ι → ℝ)

theorem sD4_anti (y : Pt p ι K) {θ θ' : ℝ} (h : θ' ≤ θ) {Q : idealMvPowerSeries K dep}
    (hQ : Q ∈ submoduleDep_4 dep K y ω θ) : Q ∈ submoduleDep_4 dep K y ω θ' := by
  rw [ord_iff] at hQ ⊢
  exact fun L hL => hQ L (hL.trans h)

theorem ord_pow_self (hω : ∀ l, 0 ≤ ω l) (y : Pt p ι K) {θ : ℝ} {Q : idealMvPowerSeries K dep}
    (hQ : Q ∈ submoduleDep_4 dep K y ω θ) (N : ℕ) : Q ^ (N + 1) ∈ submoduleDep_4 dep K y ω ((N + 1) * θ) := by
  induction N with
  | zero => rw [zero_add, pow_one, Nat.cast_zero, zero_add, one_mul]; exact hQ
  | succ N ih =>
    rw [pow_succ]
    have := ord_mul K ω hω y ih hQ
    rw [show ((N + 1 : ℕ) : ℝ) + 1 = (N + 1) * 1 + 1 by push_cast; ring,
      show ((N : ℝ) + 1) * 1 + 1 = (N + 1 : ℝ) + 1 by ring, add_mul, one_mul]
    exact this

/-- A nonzero constant does not vanish at any point. -/
theorem C_eq_zero_of_ord (y : Pt p ι K) {θ : ℝ} (hθ : 0 ≤ θ) {a : K}
    (h : (C a : idealMvPowerSeries K dep) ∈ submoduleDep_4 dep K y ω θ) : a = 0 := by
  classical
  by_contra ha
  rw [mem_sD4_iff_support] at h
  have hC : algebraicIndependentEqZero dep K y (C a) = C a := by
    rw [← MvPolynomial.algebraMap_eq]; exact (algebraicIndependentEqZero dep K y).commutes a
  rw [hC, support_C, if_neg ha] at h
  have := h 0 (Finset.mem_singleton_self _)
  rw [asIdealEqP_eq, wt_zero] at this
  linarith

end Order

section Const
variable {p : ℕ} [hp : Fact p.Prime] (K : Type) [Field K]

/-- Weight 0 means constant. -/
theorem eq_C_of_W_zero {r n : ℕ} {Q : idealMvPowerSeries K (depInProof r n)}
    (hQ : Q ∈ submoduleDep p _ K 1 0) : Q = C (Q.coeff 0) := by
  classical
  rw [mem_submoduleDep_iff, mem_polyF] at hQ
  ext s
  rw [coeff_C]
  split_ifs with h
  · subst h; rfl
  by_contra hne
  have hs := hQ s (mem_support_iff.2 hne)
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.2 (fun h' : s = 0 => h h'.symm)
  have hw : ∀ t, 0 < wW p (depInProof r n) 1 t := by
    intro t
    rw [wW, Pi.one_apply, one_mul, natDegreeBound_eq]
    have : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    positivity
  have hpos : 0 < wt (wW p (depInProof r n) 1) s := by
    unfold wt Finsupp.sum
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun t => (s t : ℝ) * wW p (depInProof r n) 1 t)
      (fun t _ => mul_nonneg (Nat.cast_nonneg _) (hw t).le) hv)
    have : (0 : ℝ) < s v := by exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv)
    exact mul_pos this (hw v)
  linarith

end Const

section G1

/-- The inequality of G(1), with the integers replaced by reals: `F = m!`, `P = e^m`. -/
theorem numbers_real {M F P B Θ γ δ e m : ℝ} (hFP : 0 ≤ F * P) (hB0 : 0 ≤ B) (hm : 0 ≤ m) (hepos : 0 < e)
    (hkey : M * F * (P * e) + 1 ≤ B * (2 * M + 1)) (hδe : e * δ ≤ γ + e) (hγ1 : γ ≤ M * Θ + 1)
    (heM : e = (2 * m + 1) * M + (2 * M + 1)) (hT : F * (P * e) + B * (2 * m + 1) * (1 + e) ≤ Θ) :
    γ * F * P ≤ B * (Θ - (2 * m + 1) * δ) := by
  rw [← mul_le_mul_iff_of_pos_left hepos]
  have hFPe : 0 ≤ F * P * e := mul_nonneg hFP hepos.le
  have lhs : e * (γ * F * P) ≤ (M * Θ + 1) * (F * (P * e)) := by
    have : e * (γ * F * P) = γ * (F * P * e) := by ring
    rw [this, show F * (P * e) = F * P * e by ring]
    exact mul_le_mul_of_nonneg_right hγ1 hFPe
  have h2 : B * ((2 * m + 1) * (e * δ)) ≤ B * ((2 * m + 1) * (M * Θ + 1 + e)) := by
    apply mul_le_mul_of_nonneg_left _ hB0
    apply mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have rhs : B * ((2 * M + 1) * Θ - (2 * m + 1) * (1 + e)) ≤ e * (B * (Θ - (2 * m + 1) * δ)) := by
    have : e * (B * (Θ - (2 * m + 1) * δ)) = B * (e * Θ) - B * ((2 * m + 1) * (e * δ)) := by ring
    rw [this, heM]
    rw [heM] at h2
    nlinarith
  have hΘ0 : 0 ≤ Θ := by
    have h1 : 0 ≤ F * (P * e) := by rw [← mul_assoc]; exact hFPe
    have h2 : 0 ≤ B * (2 * m + 1) * (1 + e) := mul_nonneg (mul_nonneg hB0 (by linarith)) (by linarith)
    linarith
  have mid : (M * Θ + 1) * (F * (P * e)) ≤ B * ((2 * M + 1) * Θ - (2 * m + 1) * (1 + e)) := by
    have e1 : (M * Θ + 1) * (F * (P * e)) = Θ * (M * F * (P * e)) + F * (P * e) := by ring
    have e2 : Θ * (M * F * (P * e)) ≤ Θ * (B * (2 * M + 1) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hΘ0
    rw [e1]; nlinarith
  linarith

/-- The weight and order of a power. -/
theorem pow_W {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {a : ℝ}
    {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K 1 a) (N : ℕ) :
    Q ^ N ∈ submoduleDep p dep K 1 (N * a) := by
  rw [mem_submoduleDep_iff] at hQ ⊢
  exact (polyFil _ K _).pow_mem hQ N

/-- **G(1) from the elimination output** (`step3-math.md`, §2.3). -/
theorem g1_of_elim (hE3 : PrimeIsAlgClosedCondition_2) : PrimeIsAlgClosedCondition_3 1 := by
  intro n M p _ hBp K _ _ _ θ Q hθ hQw hvan
  by_contra hQ
  have hω1 : ∀ l : Fin 1, (0 : ℝ) ≤ (1 : Fin 1 → ℝ) l := fun _ => zero_le_one
  have hbox0 : ∀ i : Fin 1, (0 : ℤ) ≤ (0 : Fin 1 → ℤ) i ∧ (0 : Fin 1 → ℤ) i ≤
      arithmeticExplicitInequalities 1 n M := fun _ => ⟨le_rfl, by positivity⟩
  -- the constant case
  have hconst : ∀ a : K, Q = C a → False := by
    intro a ha
    have h := hvan 0 hbox0
    rw [ha] at h
    exact hQ (by rw [ha, C_eq_zero_of_ord K 1 _ hθ.le h, C_0])
  rcases Nat.eq_zero_or_pos M with hM0 | hM
  · subst hM0
    rw [Nat.cast_zero, zero_mul] at hQw
    exact hconst _ (eq_C_of_W_zero K hQw)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    rcases n with _ | m
    · exfalso
      haveI : IsEmpty (elimInr (depInProof 1 0)) := ⟨fun v => Nat.not_lt_zero _ v.2⟩
      exact hconst _ (MvPolynomial.eq_C_of_isEmpty Q)
    · exact ⟨m, rfl⟩
  -- the constants
  set a := 2 * (m + 1) * M + 1 with ha
  set e := (2 * m + 3) * M + 1 with he
  set B := arithmeticExplicitInequalities 1 (m + 1) M with hBdef
  have hB : B = m.factorial * a ^ (m + 1) := by
    rw [hBdef]; unfold arithmeticExplicitInequalities; simp only [Nat.add_sub_cancel, mul_one]; rfl
  obtain ⟨hkey, hpow⟩ := key_numbers m M hM
  rw [← ha, ← he] at hkey hpow
  have hfac : 0 < m.factorial := Nat.factorial_pos m
  have hkeyB : M * m.factorial * e ^ (m + 1) + 1 ≤ B * (2 * M + 1) := by
    rw [hB]
    have := Nat.mul_le_mul_left m.factorial hkey
    nlinarith
  have hpcond : (1 * m).factorial * e ^ (1 * m) ≤ p := by
    rw [one_mul]
    have : m.factorial * e ^ m ≤ B := by rw [hB]; exact Nat.mul_le_mul_left _ hpow
    omega
  have he2 : 2 ≤ e := by rw [he]; nlinarith
  -- the Frobenius-free power trick: make `Θ` large
  set T : ℝ := ((m.factorial * e ^ (m + 1) + B * (2 * m + 1) * (1 + e) : ℕ) : ℝ) with hT
  obtain ⟨N, hN⟩ := exists_nat_gt (T / θ)
  set Θ : ℝ := (N + 1) * θ with hΘ
  have hTΘ : T ≤ Θ := by
    rw [div_lt_iff₀ hθ] at hN
    rw [hΘ]; nlinarith
  have hΘpos : 0 < Θ := by positivity
  set Q' := Q ^ (N + 1) with hQ'
  have hQ'0 : Q' ≠ 0 := pow_ne_zero _ hQ
  have hQ'w : Q' ∈ submoduleDep p _ K 1 (M * Θ) := by
    have := pow_W hQw (N + 1)
    rw [show (M : ℝ) * Θ = ((N + 1 : ℕ) : ℝ) * (M * θ) by rw [hΘ]; push_cast; ring]
    exact this
  have hQ'v : ∀ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
      Q' ∈ submoduleDep_4 _ K (wittVector_2 p K ω) 1 Θ := fun ω hω =>
    ord_pow_self K 1 hω1 _ (hvan ω hω) N
  -- the elimination parameters
  set γ : ℕ := ⌈(M : ℝ) * Θ⌉₊ with hγ
  have hγ0 : (M : ℝ) * Θ ≤ γ := Nat.le_ceil _
  have hγ1 : (γ : ℝ) < M * Θ + 1 := Nat.ceil_lt_add_one (by positivity)
  set δ : ℕ := (γ + e) / e with hδ
  have hδe : e * δ ≤ γ + e := by rw [hδ, mul_comm]; exact Nat.div_mul_le_self _ _
  have hγe : γ + 1 ≤ e * δ := by
    have h1 := Nat.div_add_mod (γ + e) e
    have h2 := Nat.mod_lt (γ + e) (by omega : 0 < e)
    rw [← hδ] at h1; omega
  have hδ0 : 0 < δ := by
    rcases Nat.eq_zero_or_pos δ with h | h
    · rw [h] at hγe; omega
    · exact h
  have hMΘ : (e : ℝ) ≤ M * Θ := by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have : (e : ℝ) ≤ T := by
      rw [hT]
      have : e ≤ m.factorial * e ^ (m + 1) + B * (2 * m + 1) * (1 + e) := by
        have hBpos : 0 < B := by rw [hB]; positivity
        have : 1 ≤ B * (2 * m + 1) := Nat.mul_pos hBpos (by omega)
        calc e ≤ 1 * (1 + e) := by omega
          _ ≤ B * (2 * m + 1) * (1 + e) := Nat.mul_le_mul_right _ this
          _ ≤ _ := Nat.le_add_left _ _
      exact_mod_cast this
    nlinarith
  have hγe' : e ≤ γ := by exact_mod_cast hMΘ.trans hγ0
  have hδγ : δ ≤ γ := by
    rw [hδ]
    apply Nat.div_le_of_le_mul
    nlinarith
  have hQ'γ : Q' ∈ submoduleDep p _ K 1 (γ : ℝ) := by
    rw [mem_submoduleDep_iff] at hQ'w ⊢
    exact (polyFil _ K _).mono hγ0 hQ'w
  -- eliminate
  obtain ⟨ρ, R, hρ, hR0, hRlev, hRI, hRw⟩ :=
    hE3 p K 1 m Q' γ δ e hQ'0 hQ'γ hδ0 hδγ hγe hpcond
  set c : ℝ := (((2 * (1 * m) + 1) * δ : ℕ) : ℝ) with hc
  have hcδ : c = (2 * m + 1) * δ := by rw [hc]; push_cast; ring
  -- the order of `R`
  obtain ⟨k, rfl⟩ : ∃ k, ρ = k + 1 := ⟨ρ - 1, by omega⟩
  have hRI' : R ∈ Iω (p := p) K 1 c Q' ^ (k + 1) := by
    have hc' : (2 * (((1 : ℕ) : ℝ) * (m : ℝ)) + 1) * (δ : ℝ) = c := by rw [hc]; push_cast; ring
    rw [← hc']; exact hRI
  have hRord : ∀ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
      R ∈ submoduleDep_4 _ K (wittVector_2 p K ω) 1 ((k + 1 : ℕ) * (Θ - c)) := by
    intro ω hω
    have := ord_pow K 1 hω1 1 (wittVector_2 p K ω) (a := Θ - c) (fun I hI =>
      sD4_anti K 1 _ (by linarith) (ord_D K 1 _ (hQ'v ω hω) I)) k hRI'
    rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
    exact this
  -- the numbers
  have hnum : (γ : ℝ) * m.factorial * e ^ m ≤ B * (Θ - c) := by
    have hepos : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
    have hkeyR : (M : ℝ) * m.factorial * e ^ (m + 1) + 1 ≤ B * (2 * M + 1) := by exact_mod_cast hkeyB
    have hδeR : (e : ℝ) * δ ≤ γ + e := by exact_mod_cast hδe
    have heM : (e : ℝ) = (2 * m + 1) * M + (2 * M + 1) := by rw [he]; push_cast; ring
    have hTR : (m.factorial : ℝ) * e ^ (m + 1) + B * (2 * m + 1) * (1 + e) ≤ Θ := by
      have := hTΘ; rw [hT] at this; push_cast at this; exact this
    rw [pow_succ] at hkeyR hTR
    rw [hcδ]
    exact numbers_real (M := M) (F := m.factorial) (P := (e : ℝ) ^ m) (by positivity) (by positivity)
      (by positivity) hepos (by linarith) hδeR hγ1.le heM hTR
  -- the root count
  have hθ0 : 0 ≤ ((k + 1 : ℕ) : ℝ) * (Θ - c) := by
    have h1 : (0 : ℝ) ≤ γ * m.factorial * e ^ m := by positivity
    have hBpos : (0 : ℝ) < B := by
      have : 0 < B := by rw [hB]; positivity
      exact_mod_cast this
    have : 0 ≤ Θ - c := by
      by_contra hneg; push Not at hneg
      nlinarith
    positivity
  have hRB : R ∈ submoduleDep p _ K 1 (B * (((k + 1 : ℕ) : ℝ) * (Θ - c))) := by
    rw [mem_submoduleDep_iff] at hRw ⊢
    refine (polyFil _ K _).mono ?_ hRw
    simp only [one_mul]
    push_cast
    have : (0 : ℝ) ≤ (k + 1 : ℝ) := by positivity
    calc (γ : ℝ) * m.factorial * e ^ m * (k + 1) ≤ B * (Θ - c) * (k + 1) := mul_le_mul_of_nonneg_right hnum this
      _ = _ := by ring
  exact hR0 (root_count K R hBp hθ0 hRlev hRB hRord)

end G1

end OwnAbc.Step3
