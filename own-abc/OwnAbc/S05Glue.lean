import OwnAbc.S03Graded
import OwnAbc.S03Ideal
import OwnAbc.S03Slice
import P.AbcPolynomialMethod.AbcOverRationals.EncodingVar

/-!
# Steps 5a + 3b, the glue: the auxiliary form and the elimination give the vanishing statement

Status: **ours** (Mathlib + release *definitions*). `step5a-math.md`, §7.

The elimination (3b) gives `grpOver h = R ∈ (D_I P : wt I ≤ 4m+3)`, with `R` isobaric of weight `δ`. Four facts finish:

* **Homogeneous split.** `R = Σ c · D_I P · A` with each `A` a monomial of weight `≤ δ`: write `R = Σ f_I D_I P`,
  expand `f_I` into monomials, and keep the weight-`δ` part. Each `x^b D_I P` is isobaric of weight
  `wt b + (N − wt I)`, so it either survives whole or vanishes; when it survives, `wt b ≤ δ` because `N − wt I ≥ 0`.
* **Weights of `grpOver`.** `x_l ↦ x_{l,0}^(p^(m))` has weight one, so a degree-`δ` form goes to weight `δ`.
* **Taylor lowers weights.** `D_I` lowers every weight `ω` by `ω(I)` (`WittTaylor.D_mem`).
* **Taylor of Taylor, with constant coefficients.** `D_J (D_I P) = Σ_L c_L D_L P` with `c_L ∈ K` and
  `wt L = wt J + wt I`: the coefficient `c_L` comes from `(y + y')^L`, which is defined over `K`. So the conditions
  `P ∈ _122(g)` (all `D_J P` vanish to order `g − (e+m+1) wt J` on the chart) pass to `D_I P ∈ _122(g − (e+m+1) wt I)`.
-/

noncomputable section

namespace OwnAbc.Glue
open MvPolynomial OwnAbc.WittWeight OwnAbc.WittTaylor OwnAbc.Step3
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section Const
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} {dep : ι → ℕ} (K : Type) [Field K]

/-- Two copies of the digits, over `K` itself. -/
abbrev S2K (K : Type) [Field K] (dep : ι → ℕ) : Type := MvPolynomial (elimInr dep ⊕ elimInr dep) K

/-- The generic point `y` over `K`. -/
def Ylk : Pt p ι (S2K K dep) :=
  Pt.map ((rename Sum.inl : MvPolynomial (elimInr dep) K →ₐ[K] S2K K dep) : _ →+* _) (aevalIdentity p dep K)

/-- The generic point `y'` over `K`. -/
def Yrk : Pt p ι (S2K K dep) :=
  Pt.map ((rename Sum.inr : MvPolynomial (elimInr dep) K →ₐ[K] S2K K dep) : _ →+* _) (aevalIdentity p dep K)

/-- Constants `K → K[x]` on the coefficients. -/
def ψ : S2K K dep →ₐ[K] S2 K dep := MvPolynomial.mapAlgHom (Algebra.ofId K (idealMvPowerSeries K dep))

theorem ψ_apply (q : S2K K dep) : ψ K q = map (algebraMap K (idealMvPowerSeries K dep)) q := rfl

theorem Yl_eq : Yl (p := p) (dep := dep) K = Pt.map (ψ (dep := dep) K : S2K K dep →+* S2 K dep) (Ylk (p := p) K) := by
  funext l
  refine WittVector.ext fun j => ?_
  rw [Yl, Ylk, pt_map_apply, pt_map_apply, pt_map_apply, WittVector.map_coeff, WittVector.map_coeff,
    WittVector.map_coeff, aevalIdentity_coeff, aevalIdentity_coeff]
  split_ifs
  · erw [rename_X, rename_X, ψ_apply, map_X]
  · simp

theorem Yr_eq : Yr (p := p) (dep := dep) K = Pt.map (ψ (dep := dep) K : S2K K dep →+* S2 K dep) (Yrk (p := p) K) := by
  funext l
  refine WittVector.ext fun j => ?_
  rw [Yr, Yrk, pt_map_apply, pt_map_apply, pt_map_apply, WittVector.map_coeff, WittVector.map_coeff,
    WittVector.map_coeff, aevalIdentity_coeff, aevalIdentity_coeff]
  split_ifs
  · erw [rename_X, rename_X, ψ_apply, map_X]
  · simp

/-- **The coefficients of `(y + y')^L` are constants.** -/
theorem coeff_const (L : ProjectiveVarietiesCondition dep) (m : (elimInr dep ⊕ elimInr dep) →₀ ℕ) :
    (ev K dep (Yl (p := p) (dep := dep) K + Yr (p := p) (dep := dep) K) (monomial L 1)).coeff m =
      C ((ev K dep (Ylk (p := p) (dep := dep) K + Yrk (p := p) (dep := dep) K) (monomial L 1)).coeff m) := by
  have hsum : Yl (p := p) (dep := dep) K + Yr (p := p) (dep := dep) K =
      Pt.map (ψ (dep := dep) K : S2K K dep →+* S2 K dep) (Ylk (p := p) K + Yrk (p := p) K) := by
    rw [Yl_eq, Yr_eq]
    funext l
    rw [Pi.add_apply, pt_map_apply, pt_map_apply, pt_map_apply, Pi.add_apply, map_add]
  rw [hsum, Encoding.ev_map, ψ_apply, coeff_map, MvPolynomial.algebraMap_eq]

/-- **Taylor of Taylor, over `K`**: `D_J (D_I P)` is a `K`-combination of the `D_L P` with `wv L = wv J + wv I`. -/
theorem D_D_span (P : idealMvPowerSeries K dep) (I J : ProjectiveVarietiesCondition dep) :
    D p K J (D p K I P) ∈ Submodule.span K {Q | ∃ L, wv p L = wv p J + wv p I ∧ Q = D p K L P} := by
  classical
  rw [D_D_eq]
  refine Submodule.sum_mem _ fun L _ => ?_
  by_cases hc : (ev K dep (Yl (p := p) (dep := dep) K + Yr (p := p) (dep := dep) K) (monomial L 1)).coeff
      (J.mapDomain Sum.inl + I.mapDomain Sum.inr) = 0
  · rw [hc, mul_zero]; exact zero_mem _
  · have hw := wv_eq_of_coeff_ne_zero K L _ hc
    rw [wv2_add, wv2_inl, wv2_inr] at hw
    rw [coeff_const, mul_comm, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, hw, rfl⟩)

end Const

section Weights
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} {dep : ι → ℕ} (K : Type) [Field K]

/-- `D_I` lowers the `ω`-weight bound by `ω(I)`. -/
theorem D_mem_dep {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l) {γ : ℝ} {Q : idealMvPowerSeries K dep}
    (h : Q ∈ submoduleDep p dep K ω γ) (I : ProjectiveVarietiesCondition dep) :
    D p K I Q ∈ submoduleDep p dep K ω (γ - asIdealEqP p ω I) := by
  rw [mem_submoduleDep_iff] at h ⊢
  rw [asIdealEqP_eq]
  exact D_mem p dep K ω hω γ Q h I

theorem dep_mono {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : idealMvPowerSeries K dep}
    (h : Q ∈ submoduleDep p dep K ω γ) : Q ∈ submoduleDep p dep K ω γ' :=
  (mem_restrictSupport_iff K).2 fun a ha => le_trans ((mem_restrictSupport_iff K).1 h ha) hγ

theorem dep_of_dep2 {ω : ι → ℝ} {γ : ℝ} {Q : idealMvPowerSeries K dep}
    (h : Q ∈ submoduleDep_2 p dep K ω γ) : Q ∈ submoduleDep p dep K ω γ :=
  (mem_restrictSupport_iff K).2 fun a ha => le_of_eq ((mem_restrictSupport_iff K).1 h ha)

theorem isobaric_of_dep2 {γ : ℝ} {Q : idealMvPowerSeries K dep} (h : Q ∈ submoduleDep_2 p dep K 1 γ) :
    ∀ a ∈ Q.support, wt (wW p dep 1) a = γ := fun a ha => by
  rw [← asIdealEqP_eq]; exact (mem_restrictSupport_iff K).1 h ha

theorem wt_nonneg (a : ProjectiveVarietiesCondition dep) : 0 ≤ wt (wW p dep 1) a := by
  rw [← asIdealEqP_eq]; exact asIdealEqP_nonneg (p := p) 1 (fun _ => zero_le_one) a

end Weights

section Split
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} {dep : ι → ℕ} (K : Type) [Field K]

/-- The products `x^b · D_I Q`. -/
def Mset (c : ℝ) (Q : idealMvPowerSeries K dep) : Set (idealMvPowerSeries K dep) :=
  {x | ∃ b : ProjectiveVarietiesCondition dep, ∃ I : ProjectiveVarietiesCondition dep,
    asIdealEqP p 1 I ≤ c ∧ x = monomial b 1 * D p K I Q}

theorem mul_mem_span (c : ℝ) (Q : idealMvPowerSeries K dep) (a : idealMvPowerSeries K dep) {x : idealMvPowerSeries K dep}
    (hx : x ∈ Submodule.span K (Mset (p := p) K c Q)) : a * x ∈ Submodule.span K (Mset (p := p) K c Q) := by
  induction a using MvPolynomial.induction_on' with
  | monomial u r =>
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, I, hI, rfl⟩ := hy
      have : monomial u r * (monomial b 1 * D p K I Q) = r • (monomial (u + b) 1 * D p K I Q) := by
        rw [← mul_assoc, monomial_mul_monomial, mul_one, smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u + b, I, hI, rfl⟩)
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul k y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
  | add f g hf hg => rw [add_mul]; exact add_mem hf hg

theorem ideal_le_span (c : ℝ) (Q : idealMvPowerSeries K dep) {R : idealMvPowerSeries K dep}
    (h : R ∈ idealDep p c Q) : R ∈ Submodule.span K (Mset (p := p) K c Q) := by
  have h' : R ∈ Submodule.span (idealMvPowerSeries K dep)
      {x | ∃ I : ProjectiveVarietiesCondition dep, asIdealEqP p 1 I ≤ c ∧ x = D p K I Q} := h
  clear h
  induction h' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨I, hI, rfl⟩ := hy
    exact Submodule.subset_span ⟨0, I, hI, by rw [monomial_zero', C_1, one_mul]⟩
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul a y _ hy => rw [smul_eq_mul]; exact mul_mem_span K c Q a hy

/-- **Homogeneous split** (our `rMemSubmodule`). -/
theorem split_mem {c γ δ : ℝ} {Q R : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep_2 p dep K 1 γ)
    (hR : R ∈ submoduleDep_2 p dep K 1 δ) (h : R ∈ idealDep p c Q) :
    R ∈ Submodule.span K {x | ∃ I : ProjectiveVarietiesCondition dep, asIdealEqP p 1 I ≤ c ∧
      ∃ A ∈ submoduleDep p dep K 1 δ, x = D p K I Q * A} := by
  classical
  set w := wW p dep 1 with hw
  set Φ := weightedHomogeneousComponent (R := K) w δ with hΦ
  have hQ' := isobaric_of_dep2 K hQ
  have hRh : IsWeightedHomogeneous w R δ := fun {d} hd => by
    rw [weight_eq_wt]; exact isobaric_of_dep2 K hR d (mem_support_iff.2 hd)
  have hRR : Φ R = R := weightedHomogeneousComponent_eq_self hRh
  rw [← hRR]
  have hspan := Submodule.mem_map_of_mem (f := Φ) (ideal_le_span K c Q h)
  rw [Submodule.map_span] at hspan
  refine Submodule.span_le.2 ?_ hspan
  rintro _ ⟨_, ⟨b, I, hI, rfl⟩, rfl⟩
  have hD : IsWeightedHomogeneous w (D p K I Q) (γ - wt w I) := fun {d} hd => by
    rw [weight_eq_wt]; exact D_isobaric K Q hQ' I d (mem_support_iff.2 hd)
  have hx := (isWeightedHomogeneous_monomial w b (1 : K) rfl).mul hD
  by_cases hδ : Finsupp.weight w b + (γ - wt w I) = δ
  · rw [hδ] at hx
    show Φ (monomial b 1 * D p K I Q) ∈ _
    rw [hΦ, weightedHomogeneousComponent_eq_self hx]
    by_cases h0 : D p K I Q = 0
    · rw [h0, mul_zero]; exact zero_mem _
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 (fun he => h0 (support_eq_empty.1 he))
      have hγ : 0 ≤ γ - wt w I := by
        rw [← D_isobaric K Q hQ' I a ha]; exact wt_nonneg (p := p) a
      refine Submodule.subset_span ⟨I, hI, monomial b 1, ?_, mul_comm _ _⟩
      refine (mem_restrictSupport_iff K).2 fun a' ha' => ?_
      have hb : a' = b := Finset.mem_singleton.1 (support_monomial_subset ha')
      subst hb
      show asIdealEqP p 1 a' ≤ δ
      rw [asIdealEqP_eq, ← weight_eq_wt]; linarith
  · show Φ (monomial b 1 * D p K I Q) ∈ _
    rw [hΦ, hx.weightedHomogeneousComponent_ne δ (Ne.symm hδ)]
    exact zero_mem _

end Split

section Chart
variable {p : ℕ} [hp : Fact p.Prime] (K : Type) [Field K] {m : ℕ}

theorem mem_101_mono {s s' : ℝ} (hs : s' ≤ s) {x : idealMvPowerSeries K (depInProof 3 (m + 1))}
    (hx : x ∈ submoduleInProof_101 p K m s) : x ∈ submoduleInProof_101 p K m s' :=
  (mem_restrictSupport_iff K).2 fun a ha => by
    show s' ≤ _
    exact le_trans hs ((mem_restrictSupport_iff K).1 hx ha)

/-- Membership in `_122`, unfolded: every Taylor coefficient vanishes to its order on the chart. -/
theorem mem_122_iff {v : Fin 3} {e : ℕ} {g : ℝ} {P : idealMvPowerSeries K (depInProof 2 (m + 1))} :
    P ∈ submoduleInProof_122 p K m v e g ↔ ∀ J : ProjectiveVarietiesCondition (depInProof 2 (m + 1)),
      ev K _ (sigInProof p K m v e) (D p K J P) ∈
        submoduleInProof_101 p K m (g - (e + m + 1) * asIdealEqP p 1 J) :=
  Submodule.mem_iInf _

theorem mem_122_mono {v : Fin 3} {e : ℕ} {g g' : ℝ} (hg : g' ≤ g) {P : idealMvPowerSeries K (depInProof 2 (m + 1))}
    (h : P ∈ submoduleInProof_122 p K m v e g) : P ∈ submoduleInProof_122 p K m v e g' :=
  (mem_122_iff (p := p) K).2 fun J => mem_101_mono K (by linarith) ((mem_122_iff (p := p) K).1 h J)

/-- **Taylor coefficients of a chart-vanishing form vanish to the lowered order** (our `submoduleMembership_31`). -/
theorem D_mem_122 {v : Fin 3} {e : ℕ} {g : ℝ} {P : idealMvPowerSeries K (depInProof 2 (m + 1))}
    (h : P ∈ submoduleInProof_122 p K m v e g) (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    D p K I P ∈ submoduleInProof_122 p K m v e (g - (e + m + 1) * asIdealEqP p 1 I) := by
  refine (mem_122_iff (p := p) K).2 fun J => ?_
  have hs := D_D_span (p := p) K P I J
  have hle : Submodule.span K {Q | ∃ L, wv p L = wv p J + wv p I ∧ Q = D p K L P} ≤
      Submodule.comap (ev K _ (sigInProof p K m v e)).toLinearMap
        (submoduleInProof_101 p K m (g - (e + m + 1) * asIdealEqP p 1 I - (e + m + 1) * asIdealEqP p 1 J)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨L, hL, rfl⟩
    have hw : asIdealEqP p 1 L = asIdealEqP p 1 J + asIdealEqP p 1 I := asIdealEqP_of_wv 1 hL
    have := (mem_122_iff (p := p) K).1 h L
    rw [hw] at this
    exact mem_101_mono K (le_of_eq (by ring)) this
  exact hle hs

end Chart

section Assembly
open Arithmetic Arithmetic.RationalAbc
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K]

theorem valuationLtOne_2_nonneg (j : Fin 2) (l : Fin 2) : 0 ≤ valuationLtOne_2 ({j} : Finset (Fin 2)) l := by
  show (0 : ℝ) ≤ if l ∈ ({j} : Finset (Fin 2)) then 1 else 0
  split_ifs <;> norm_num

/-- The Taylor coefficients of order `≤ 4m+3` of the auxiliary form satisfy all the conditions of `_171`. -/
theorem D_mem_171 {r m d i N : ℕ} {P : idealMvPowerSeries K (depInProof 2 (m + 1))} (hr : r < p) (hi : 1 ≤ i)
    (hPN : P ∈ submoduleDep_2 p _ K 1 N)
    (hPj : ∀ j : Fin 2, P ∈ submoduleDep p _ K (valuationLtOne_2 {j}) (N - d - i))
    (hPv : ∀ (v : Fin 3) (e : ℕ), ¬ p ∣ e → P ∈ submoduleInProof_122 p K m v e ((e - 1) * d))
    {I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))} (hI : asIdealEqP p 1 I ≤ 4 * m + 3) :
    D p K I P ∈ submoduleInProof_171 p K r m d N := by
  have h1 : 0 ≤ asIdealEqP p 1 I := asIdealEqP_nonneg (p := p) 1 (fun _ => zero_le_one) I
  have h1' : 0 ≤ asIdealEqP p (fun _ => (1 : ℝ)) I := h1
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, (Submodule.mem_iInf _).2 fun j => ?_⟩,
    (Submodule.mem_iInf _).2 fun v => (Submodule.mem_iInf _).2 fun e => (Submodule.mem_iInf _).2 fun he =>
      (Submodule.mem_iInf _).2 fun her => ?_⟩
  · exact dep_mono K (by linarith) (D_mem_dep K (fun _ => zero_le_one) (dep_of_dep2 K hPN) I)
  · have hj := asIdealEqP_nonneg (p := p) _ (valuationLtOne_2_nonneg j) I
    exact dep_mono K (by linarith) (D_mem_dep K (valuationLtOne_2_nonneg j) (hPj j) I)
  · have hpe : ¬ p ∣ e := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    refine mem_122_mono K ?_ (D_mem_122 K (hPv v e hpe) I)
    have : (0 : ℝ) ≤ e + m + 1 := by positivity
    nlinarith

/-- **Weights of `grpOver`**: `x_l ↦ x_{l,0}^(p^(dep l − 1))` has weight one, so a form of degree `δ` goes to an
isobaric polynomial of weight `δ` (our `grpOverMemSubmoduleDep`). -/
theorem grpOver_mem {ι : Type} {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l) {f : MvPolynomial ι K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) : grpOver p dep K f ∈ submoduleDep_2 p dep K 1 δ := by
  classical
  set w := wW p dep 1 with hw
  have congrW : ∀ {φ : idealMvPowerSeries K dep} {a b : ℝ}, IsWeightedHomogeneous w φ a → a = b →
      IsWeightedHomogeneous w φ b := fun h e => e ▸ h
  have hg : ∀ l, IsWeightedHomogeneous w
      ((aevalIdentity p dep K l).coeff 0 ^ p ^ (dep l - 1) : idealMvPowerSeries K dep) 1 := by
    intro l
    have hl : 0 < dep l := h0 l
    rw [aevalIdentity_coeff, dite_cond_eq_true (eq_true hl)]
    refine congrW ((isWeightedHomogeneous_X K w _).pow (p ^ (dep l - 1))) ?_
    obtain ⟨k, hk⟩ : ∃ k, dep l = k + 1 := ⟨dep l - 1, by omega⟩
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    show (p ^ (dep l - 1) : ℕ) • ((1 : ι → ℝ) l * natDegreeBound p (⟨(l, 0), hl⟩ : elimInr dep)) = 1
    erw [natDegreeBound_eq, nsmul_eq_mul, Pi.one_apply]
    simp only [hk, Nat.add_sub_cancel, pow_zero, mul_one, one_mul, Nat.cast_pow]
    field_simp
    ring
  have hall : IsWeightedHomogeneous w
      (aeval (fun l => (aevalIdentity p dep K l).coeff 0 ^ p ^ (dep l - 1)) f) (δ : ℝ) := by
    rw [f.as_sum, map_sum]
    refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
    rw [aeval_monomial, MvPolynomial.algebraMap_eq]
    refine congrW ((IsWeightedHomogeneous.prod a.support _ (fun l => a l • (1 : ℝ))
      fun l _ => (hg l).pow (a l)).C_mul _) ?_
    have hd : ((Finsupp.weight (1 : ι → ℕ) a : ℕ) : ℝ) = δ := by exact_mod_cast hf (mem_support_iff.1 ha)
    rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum] at hd
    rw [← hd]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp
  refine (mem_restrictSupport_iff K).2 fun a ha => ?_
  show asIdealEqP p 1 a = δ
  rw [asIdealEqP_eq, ← weight_eq_wt]
  exact hall (mem_support_iff.1 ha)

/-- **Steps 5a + 3b, glued** (our `sizeValue`): the auxiliary form and the elimination give a nonzero form `h`
of degree `δ ≤ κ` with `grpOver h ∈ _171 · (weight ≤ δ)`. -/
theorem sizeValue_own : CardConditionCondition := by
  intro aux elim r m d i N T hT hm hi hN hAdd p _ hr hκ
  obtain ⟨P, hP0, hPN, hPj, hPv⟩ := aux p (PrimeFieldClosure p) m d i N T hT hm hi hAdd
  obtain ⟨h, δ, hne, hh, hδ, hI⟩ := elim p (PrimeFieldClosure p) 2 m N P N hN hκ hP0 hPN le_rfl
  refine ⟨h, δ, hne, hh, hδ, ?_⟩
  refine Submodule.span_le.2 ?_
    (split_mem _ hPN (grpOver_mem (p := p) (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine Submodule.mul_mem_mul (D_mem_171 hr hi hPN hPj hPv ?_) hA
  push_cast at hIc
  linarith

end Assembly

end OwnAbc.Glue
