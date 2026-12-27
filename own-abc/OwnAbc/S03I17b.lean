import OwnAbc.S03I17a

/-!
# Input 17, part b: `D_(l,j)^p = D_(l,j+1)` in characteristic `p`

Status: **ours** (Mathlib + release *definitions*). `step3-math.md`, "Input 17, worked out".

Perturb the generic point `x` at digit `j` of variable `l` by `p` Teichmüller vectors, over `K[x][ε_0, ε_1, …]`:
`Θ(F) = F(x + V^j([ε_0] + … + [ε_(p−1)]))`, and read off the coefficient of `ε_0 ⋯ ε_(p−1)` in two ways.
* One `ε` at a time (`coeff_iter`): `F(Z + V^j[ε_m]) = Σ_a (D_(a e) F)(Z) ε_m^a`, and `F(Z)` is free of `ε_m`, so the
  coefficient is `D_(l,j)^p F`.
* In one go (`coeff_once`): `F(x + V^j T) = Σ_J (D_J F)(x) Π_u T_(u − j)^(J u)`. The digit `T_i` is homogeneous of
  degree `p^i`, so only `J = p e_(l,j)` (giving `(Σ ε)^p = Σ ε^p`, no multilinear term) and `J = e_(l,j+1)` (giving
  `T_1`, multilinear coefficient `1`) reach degree `p`.
-/

noncomputable section

namespace OwnAbc.Step3
open MvPolynomial OwnAbc.WittWeight OwnAbc.WittTaylor
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section Helpers
variable {p : ℕ} [hp : Fact p.Prime]

theorem iterate_verschiebung_add {S : Type*} [CommRing S] (j : ℕ) (x y : WittVector p S) :
    WittVector.verschiebung^[j] (x + y) = WittVector.verschiebung^[j] x + WittVector.verschiebung^[j] y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

theorem iterate_verschiebung_zero {S : Type*} [CommRing S] (j : ℕ) :
    WittVector.verschiebung^[j] (0 : WittVector p S) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, map_zero]

theorem iterate_verschiebung_sum {S : Type*} [CommRing S] (j : ℕ) {α : Type*} (s : Finset α)
    (f : α → WittVector p S) :
    WittVector.verschiebung^[j] (∑ k ∈ s, f k) = ∑ k ∈ s, WittVector.verschiebung^[j] (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, iterate_verschiebung_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, iterate_verschiebung_add, ih]

/-- The digits of `V^j w`. -/
theorem iterate_verschiebung_coeff' {S : Type*} [CommRing S] (j i : ℕ) (w : WittVector p S) :
    (WittVector.verschiebung^[j] w).coeff i = if j ≤ i then w.coeff (i - j) else 0 := by
  split_ifs with h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm j k, WittVector.iterate_verschiebung_coeff, Nat.add_sub_cancel]
  · exact WittVector.iterate_verschiebung_coeff_eq_zero _ (by omega)

/-- Witt vectors with digits in a subring are closed under addition. -/
theorem witt_add_mem {S : Type*} [CommRing S] (B : Subring S) {x y : WittVector p S}
    (hx : ∀ n, x.coeff n ∈ B) (hy : ∀ n, y.coeff n ∈ B) (n : ℕ) : (x + y).coeff n ∈ B := by
  let x' : WittVector p B := WittVector.mk p fun i => ⟨x.coeff i, hx i⟩
  let y' : WittVector p B := WittVector.mk p fun i => ⟨y.coeff i, hy i⟩
  have ex : WittVector.map B.subtype x' = x := WittVector.ext fun i => by rw [WittVector.map_coeff]; rfl
  have ey : WittVector.map B.subtype y' = y := WittVector.ext fun i => by rw [WittVector.map_coeff]; rfl
  rw [← ex, ← ey, ← map_add, WittVector.map_coeff]
  exact ((x' + y').coeff n).2

end Helpers

section Pow
open Classical
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} {dep : ι → ℕ} (K : Type) [Field K]

/-- The coefficient ring `K[x][ε_0, ε_1, …]`. -/
abbrev SE (K : Type) [Field K] (dep : ι → ℕ) : Type := MvPolynomial ℕ (idealMvPowerSeries K dep)

/-- The generic point, as constants. -/
def X0e : Pt p ι (SE K dep) :=
  Pt.map (IsScalarTower.toAlgHom K (idealMvPowerSeries K dep) (SE K dep) : idealMvPowerSeries K dep →+* SE K dep)
    (aevalIdentity p dep K)

theorem ev_X0e (Q : idealMvPowerSeries K dep) : ev K dep (X0e (p := p) K) Q = C Q := by
  rw [X0e, Encoding.ev_map, ev_aevalIdentity, Algebra.algebraMap_self, MvPolynomial.map_id]; rfl

theorem X0e_coeff (l : ι) (n : ℕ) :
    (X0e (p := p) (dep := dep) K l).coeff n = C ((aevalIdentity p dep K l).coeff n) := by
  rw [X0e, pt_map_apply, WittVector.map_coeff]; rfl

/-- The point `V^j w` placed in variable `l` (and `0` elsewhere). -/
def pert (l : ι) (j : ℕ) {S : Type} [CommRing S] (w : WittVector p S) : Pt p ι S :=
  fun l' => if l' = l then WittVector.verschiebung^[j] w else 0

theorem pert_coeff (l : ι) (j : ℕ) {S : Type} [CommRing S] (w : WittVector p S) (l' : ι) (n : ℕ) :
    (pert l j w l').coeff n = if l' = l ∧ j ≤ n then w.coeff (n - j) else 0 := by
  classical
  unfold pert
  by_cases h : l' = l
  · rw [if_pos h, iterate_verschiebung_coeff']
    by_cases hn : j ≤ n
    · rw [if_pos hn, if_pos ⟨h, hn⟩]
    · rw [if_neg hn, if_neg fun h' => hn h'.2]
  · rw [if_neg h, if_neg fun h' => h h'.1]; exact WittVector.zero_coeff _ _ _

theorem pert_teich_coeff (l : ι) (j : ℕ) {S : Type} [CommRing S] (t : S) (l' : ι) (n : ℕ) :
    (pert l j (WittVector.teichmuller p t) l').coeff n = if l' = l ∧ n = j then t else 0 := by
  rw [pert_coeff]
  by_cases h : l' = l ∧ j ≤ n
  · rw [if_pos h]
    by_cases hn : n = j
    · rw [if_pos ⟨h.1, hn⟩, hn, Nat.sub_self, WittVector.teichmuller_coeff_zero]
    · rw [if_neg fun h' => hn h'.2, WittVector.teichmuller_coeff_pos _ _ _ (by omega)]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1, h'.2.ge⟩]

theorem pert_sum (l : ι) (j : ℕ) {S : Type} [CommRing S] (s : Finset ℕ) (w : ℕ → WittVector p S) :
    ∑ k ∈ s, pert l j (w k) = pert l j (∑ k ∈ s, w k) := by
  classical
  funext l'
  rw [Finset.sum_apply]
  unfold pert
  by_cases h : l' = l
  · simp only [if_pos h]; rw [iterate_verschiebung_sum]
  · simp only [if_neg h, Finset.sum_const_zero]

theorem ev_monomial_one {S : Type} [CommRing S] [Algebra K S] (z : Pt p ι S) (J : ProjectiveVarietiesCondition dep) :
    ev K dep z (monomial J 1) = J.prod fun u k => ((z u.1.1).coeff u.1.2) ^ k := by
  rw [ev_def, aeval_monomial, map_one, one_mul]

variable {K}

/-- Evaluations at points with digits in a subalgebra stay in it. -/
theorem ev_mem_of_digits {B : Subalgebra (idealMvPowerSeries K dep) (SE K dep)} (z : Pt p ι (SE K dep))
    (hz : ∀ l n, (z l).coeff n ∈ B) (Q : idealMvPowerSeries K dep) : ev K dep z Q ∈ B := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [show (C a : idealMvPowerSeries K dep) = algebraMap K _ a from rfl, AlgHom.commutes, IsScalarTower.algebraMap_apply K (idealMvPowerSeries K dep) (SE K dep)]
    exact Subalgebra.algebraMap_mem _ _
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | mul_X f v hf =>
    rw [map_mul]
    refine mul_mem hf ?_
    rw [ev_def, aeval_X]
    exact hz _ _

/-- `F(x + V^j([ε_0] + … + [ε_(m−1)]))` is free of `ε_m`. -/
theorem ev_free (l : ι) (j m : ℕ) (Q : idealMvPowerSeries K dep) :
    ev K dep (X0e (p := p) K + ∑ k ∈ Finset.range m, pert l j (WittVector.teichmuller p (X k : SE K dep))) Q ∈
      supported (idealMvPowerSeries K dep) {i : ℕ | i ≠ m} := by
  set B := supported (idealMvPowerSeries K dep) {i : ℕ | i ≠ m}
  refine ev_mem_of_digits _ ?_ Q
  have key : ∀ z : Pt p ι (SE K dep), z ∈ ({X0e (p := p) K} : Set _) ∪
      ((fun k => pert l j (WittVector.teichmuller p (X k : SE K dep))) '' {k | k < m}) →
      ∀ l n, (z l).coeff n ∈ B := by
    rintro z (hz | ⟨k, hk, rfl⟩) l' n
    · rw [Set.mem_singleton_iff] at hz; subst hz
      rw [X0e_coeff]; exact Subalgebra.algebraMap_mem _ _
    · rw [pert_teich_coeff]
      split_ifs
      · exact X_mem_supported.2 (by simp only [Set.mem_setOf_eq] at hk ⊢; omega)
      · exact zero_mem _
  have hadd : ∀ z z' : Pt p ι (SE K dep), (∀ l n, (z l).coeff n ∈ B) → (∀ l n, (z' l).coeff n ∈ B) →
      ∀ l n, ((z + z') l).coeff n ∈ B := fun z z' hz hz' l n =>
    witt_add_mem B.toSubring (hz l) (hz' l) n
  refine hadd _ _ (key _ (Or.inl rfl)) ?_
  refine Finset.sum_induction _ (fun z : Pt p ι (SE K dep) => ∀ l n, (z l).coeff n ∈ B) hadd
    (fun l n => by rw [Pi.zero_apply, WittVector.zero_coeff]; exact zero_mem _) fun k hk => ?_
  exact key _ (Or.inr ⟨k, Finset.mem_range.1 hk, rfl⟩)

variable (K)

/-- One `ε` at a time: the term `J` contributes to `a + e_m` only for `J = e_v`. -/
theorem term_coeff (l : ι) (j : ℕ) (hj : j < dep l) (m : ℕ) {P : SE K dep}
    (hP : P ∈ supported (idealMvPowerSeries K dep) {i : ℕ | i ≠ m}) {a : ℕ →₀ ℕ} (ha : a m = 0)
    (J : ProjectiveVarietiesCondition dep) :
    (P * ev K dep (pert l j (WittVector.teichmuller p (X m : SE K dep))) (monomial J 1)).coeff
        (a + Finsupp.single m 1) =
      if J = (Finsupp.single (⟨(l, j), hj⟩ : elimInr dep) 1 : ProjectiveVarietiesCondition dep) then P.coeff a else 0 := by
  classical
  set v : elimInr dep := ⟨(l, j), hj⟩
  have hc : ∀ u : elimInr dep, (pert l j (WittVector.teichmuller p (X m : SE K dep)) u.1.1).coeff u.1.2 =
      if u = v then X m else 0 := by
    intro u
    rw [pert_teich_coeff]
    refine if_congr ⟨fun h => Subtype.ext (Prod.ext h.1 h.2), fun h => by subst h; exact ⟨rfl, rfl⟩⟩ rfl rfl
  rw [ev_monomial_one]
  simp only [hc]
  by_cases hsupp : ∀ u ∈ J.support, u = v
  · have hJ : J = Finsupp.single v (J v) := by
      ext u
      by_cases hu : u = v
      · subst hu; rw [Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne hu]
        by_contra h
        exact hu (hsupp u (Finsupp.mem_support_iff.2 h))
    rw [hJ, Finsupp.prod_single_index (by rw [pow_zero]), if_pos rfl, coeff_mul_X_pow_free hP ha]
    by_cases h1 : J v = 1
    · rw [if_pos h1, if_pos (congrArg (Finsupp.single v) h1)]
    · rw [if_neg h1, if_neg fun h => h1 (by have := congrArg (· v) h; simpa only [Finsupp.single_eq_same] using this)]
  · push Not at hsupp
    obtain ⟨u, hu, huv⟩ := hsupp
    rw [Finsupp.prod, Finset.prod_eq_zero hu (by rw [if_neg huv]; exact zero_pow (Finsupp.mem_support_iff.1 hu)),
      mul_zero]
    rw [if_neg ?_]
    · rfl
    rintro rfl
    exact huv (by simpa using hu)

theorem D_iterate_zero (I : ProjectiveVarietiesCondition dep) (m : ℕ) :
    (⇑(D p K I))^[m] 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, map_zero, ih]

/-- **One `ε` at a time**: the coefficient of `ε_0 ⋯ ε_(m−1)` is `D_(l,j)^m Q`. -/
theorem coeff_iter (l : ι) (j : ℕ) (hj : j < dep l) (m : ℕ) (Q : idealMvPowerSeries K dep) :
    (ev K dep (X0e (p := p) K + ∑ k ∈ Finset.range m, pert l j (WittVector.teichmuller p (X k : SE K dep))) Q).coeff
        (mlin m) =
      (⇑(D p K (Finsupp.single (⟨(l, j), hj⟩ : elimInr dep) 1 : ProjectiveVarietiesCondition dep)))^[m] Q := by
  classical
  induction m generalizing Q with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, ev_X0e, show mlin 0 = 0 by simp [mlin], coeff_zero_C]; rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ev_add_eq_sum, mlin_succ, coeff_sum]
    simp only [term_coeff K l j hj m (ev_free l j m _) (mlin_apply_self m)]
    rw [Finset.sum_ite_eq', Function.iterate_succ_apply]
    split_ifs with h
    · exact ih _
    · rw [D_eq_zero_of_not_mem K h, D_iterate_zero]

/-- The weighted degree of the multilinear monomial. -/
theorem wt_mlin (n : ℕ) : wt (fun _ : ℕ => (1 : ℝ)) (mlin n) = n := by
  induction n with
  | zero => simp [mlin, wt_zero]
  | succ n ih => rw [mlin_succ, wt_add, ih, wt_single]; push_cast; ring

theorem wt_neg' {σ : Type*} (f : σ → ℝ) (s : σ →₀ ℕ) : wt (fun t => -f t) s = -wt f s := by
  unfold wt; rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem monomial_mem_polyF {σ R : Type*} [CommRing R] (w : σ → ℝ) (J : σ →₀ ℕ) (r : R) :
    monomial J r ∈ polyF w (wt w J) := by
  classical
  refine (mem_polyF _ _ _).2 fun s hs => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hs)]

theorem algebraMap_mem_polyF (w : ℕ → ℝ) (k : K) :
    algebraMap K (SE K dep) k ∈ polyF w 0 := by
  rw [IsScalarTower.algebraMap_apply K (idealMvPowerSeries K dep) (SE K dep), MvPolynomial.algebraMap_eq]
  exact C_mem_polyF _ _

theorem prod_single_pvc (v : elimInr dep) (k : ℕ) {M : Type*} [CommMonoid M] (g : elimInr dep → ℕ → M)
    (h : g v 0 = 1) : (Finsupp.single v k : ProjectiveVarietiesCondition dep).prod g = g v k :=
  Finsupp.prod_single_index h

variable {K}

/-- The degree count: only `p e_(l,j)` and `e_(l,j+1)` have weight `p`. -/
theorem classify (l : ι) (j : ℕ) (hj : j < dep l) (hj' : j + 1 < dep l) (J : ProjectiveVarietiesCondition dep)
    (hcond : ∀ u ∈ J.support, u.1.1 = l ∧ j ≤ u.1.2) (hN : (J.sum fun u k => k * p ^ (u.1.2 - j)) = p)
    (hJ : J ≠ (Finsupp.single (⟨(l, j + 1), hj'⟩ : elimInr dep) 1 : ProjectiveVarietiesCondition dep)) :
    J = (Finsupp.single (⟨(l, j), hj⟩ : elimInr dep) p : ProjectiveVarietiesCondition dep) := by
  classical
  set v : elimInr dep := ⟨(l, j), hj⟩
  set v' : elimInr dep := ⟨(l, j + 1), hj'⟩
  have hp2 := hp.out.two_le
  have hN' : ∑ u ∈ J.support, J u * p ^ (u.1.2 - j) = p := hN
  have hle : ∀ u ∈ J.support, J u * p ^ (u.1.2 - j) ≤ p := fun u hu =>
    (Finset.single_le_sum (f := fun u => J u * p ^ (u.1.2 - j)) (fun _ _ => Nat.zero_le _) hu).trans (le_of_eq hN')
  have hpos : ∀ u ∈ J.support, 1 ≤ J u := fun u hu => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hu)
  have hext : ∀ w : elimInr dep, w.1.1 = l → w.1.2 = j → w = v := fun w h1 h2 => Subtype.ext (Prod.ext h1 h2)
  have hext' : ∀ w : elimInr dep, w.1.1 = l → w.1.2 = j + 1 → w = v' := fun w h1 h2 => Subtype.ext (Prod.ext h1 h2)
  -- `v'` does not occur
  have hv' : v' ∉ J.support := by
    intro hv'
    apply hJ
    have h1 : J v' = 1 := by
      have := hle v' hv'
      have h' : (v'.1.2 - j) = 1 := by simp [v']
      rw [h', pow_one] at this
      have := hpos v' hv'
      nlinarith
    ext w
    by_cases hw : w = v'
    · rw [hw, h1, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hw]
      by_contra hw0
      have hsub : ({v', w} : Finset (elimInr dep)) ⊆ J.support := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hv'
        · rw [Finset.mem_singleton.1 hx]; exact Finsupp.mem_support_iff.2 hw0
      have := Finset.sum_le_sum_of_subset (f := fun u => J u * p ^ (u.1.2 - j)) hsub
      rw [Finset.sum_pair (Ne.symm hw), hN', h1] at this
      have h' : (v'.1.2 - j) = 1 := by simp [v']
      simp only [h', pow_one, one_mul] at this
      have := Nat.mul_le_mul (hpos w (Finsupp.mem_support_iff.2 hw0)) (Nat.one_le_pow (w.1.2 - j) p hp.out.pos)
      omega
  -- so every digit is `v`
  have hv : ∀ u ∈ J.support, u = v := by
    intro u hu
    obtain ⟨h1, h2⟩ := hcond u hu
    by_contra huv
    have hgt : j < u.1.2 := lt_of_le_of_ne h2 fun h => huv (hext u h1 h.symm)
    by_cases he : u.1.2 = j + 1
    · exact hv' (hext' u h1 he ▸ hu)
    · have h3 : 2 ≤ u.1.2 - j := by omega
      have := hle u hu
      have h4 : p ^ 2 ≤ p ^ (u.1.2 - j) := Nat.pow_le_pow_right hp.out.pos h3
      have h5 : p ^ (u.1.2 - j) ≤ J u * p ^ (u.1.2 - j) := Nat.le_mul_of_pos_left _ (hpos u hu)
      nlinarith
  have hJv : J = Finsupp.single v (J v) := by
    ext u
    by_cases hu : u = v
    · rw [hu, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hu]
      by_contra h
      exact hu (hv u (Finsupp.mem_support_iff.2 h))
  rw [hJv] at hN ⊢
  rw [Finsupp.sum_single_index (by simp), show v.1.2 - j = 0 by simp [v], pow_zero, mul_one] at hN
  rw [hN]

variable (K)

/-- **In one go**: the multilinear coefficient of `Π_u T_(u − j)^(J u)` is `1` for `J = e_(l,j+1)`, else `0`. -/
theorem Y_coeff [CharP K p] (l : ι) (j : ℕ) (hj : j < dep l) (hj' : j + 1 < dep l)
    (J : ProjectiveVarietiesCondition dep) :
    (ev K dep (pert l j (teichSum p (idealMvPowerSeries K dep))) (monomial J 1)).coeff (mlin p) =
      if J = (Finsupp.single (⟨(l, j + 1), hj'⟩ : elimInr dep) 1 : ProjectiveVarietiesCondition dep) then 1
      else 0 := by
  classical
  set T := teichSum p (idealMvPowerSeries K dep)
  set v' : elimInr dep := ⟨(l, j + 1), hj'⟩
  by_cases hJ : J = (Finsupp.single v' 1 : ProjectiveVarietiesCondition dep)
  · rw [if_pos hJ, hJ, ev_monomial_one, prod_single_pvc _ _ _ (by exact pow_zero _), pow_one, pert_coeff,
      if_pos ⟨rfl, by simp [v']⟩, show v'.1.2 - j = 1 by simp [v']]
    exact teichSum_coeff_one p _
  rw [if_neg hJ]
  by_contra hne
  -- every digit of `J` sits in variable `l`, at level `≥ j`
  have hcond : ∀ u ∈ J.support, u.1.1 = l ∧ j ≤ u.1.2 := by
    by_contra hc
    push Not at hc
    obtain ⟨u, hu, hu'⟩ := hc
    apply hne
    rw [ev_monomial_one, Finsupp.prod, Finset.prod_eq_zero hu (by
      rw [pert_coeff, if_neg (fun h => absurd h.2 (not_le.2 (hu' h.1)))]; exact zero_pow (Finsupp.mem_support_iff.1 hu))]
    rfl
  -- the weight count
  set w : elimInr dep → ℝ := fun u => (p : ℝ) ^ (u.1.2 - j)
  have hup := aeval_mem (polyFil ℕ (idealMvPowerSeries K dep) (fun _ => (1 : ℝ))) (algebraMap_mem_polyF K _) w
    (wt w J) 1 zero_le_one (monomial J (1 : K)) (monomial_mem_polyF w J 1)
    (fun u => (pert l j T u.1.1).coeff u.1.2) fun u => by
      rw [pert_coeff]
      split_ifs
      · exact teichSum_upper p _ _
      · exact zero_mem _
  have hlow := aeval_mem (polyFil ℕ (idealMvPowerSeries K dep) (fun _ => (-1 : ℝ))) (algebraMap_mem_polyF K _)
    (fun u => -w u) (wt (fun u => -w u) J) 1 zero_le_one (monomial J (1 : K)) (monomial_mem_polyF _ J 1)
    (fun u => (pert l j T u.1.1).coeff u.1.2) fun u => by
      rw [pert_coeff]
      split_ifs
      · refine (polyFil _ _ _).mono (le_of_eq ?_) (teichSum_lower p _ _); simp [w]
      · exact zero_mem _
  rw [← ev_def] at hup hlow
  have hs : mlin p ∈ (ev K dep (pert l j T) (monomial J 1)).support := mem_support_iff.2 hne
  have h1 := (mem_polyF _ _ _).1 hup _ hs
  have h2 := (mem_polyF _ _ _).1 hlow _ hs
  rw [wt_mlin, one_mul] at h1
  rw [show (fun _ : ℕ => (-1 : ℝ)) = fun t => -(fun _ : ℕ => (1 : ℝ)) t from rfl, wt_neg', wt_mlin, wt_neg',
    one_mul] at h2
  have hW : wt w J = p := by linarith
  have hN : (J.sum fun u k => k * p ^ (u.1.2 - j)) = p := by
    have : wt w J = ((J.sum fun u k => k * p ^ (u.1.2 - j) : ℕ) : ℝ) := by
      unfold wt; rw [Finsupp.sum, Finsupp.sum]; push_cast; rfl
    exact_mod_cast this.symm.trans hW
  have hJp := classify l j hj hj' J hcond hN hJ
  apply hne
  rw [hJp, ev_monomial_one]
  erw [prod_single_pvc _ _ _ (by exact pow_zero _)]
  rw [pert_coeff, if_pos ⟨rfl, le_refl _⟩,
    Nat.sub_self, teichSum_coeff_zero, sum_pow_char]
  exact coeff_mlin_sum_X_pow p p hp.out.two_le

/-- **`D_(l,j)^p = D_(l,j+1)`** in characteristic `p`. -/
theorem pow_identity [CharP K p] (l : ι) (j : ℕ) (hj : j < dep l) (hj' : j + 1 < dep l)
    (F : idealMvPowerSeries K dep) :
    (⇑(D p K (Finsupp.single (⟨(l, j), hj⟩ : elimInr dep) 1 : ProjectiveVarietiesCondition dep)))^[p] F =
      D p K (Finsupp.single (⟨(l, j + 1), hj'⟩ : elimInr dep) 1 : ProjectiveVarietiesCondition dep) F := by
  classical
  rw [← coeff_iter K l j hj p F, pert_sum, ← teichSum, ev_add_eq_sum, coeff_sum]
  simp only [ev_X0e, coeff_C_mul, Y_coeff K l j hj hj', mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [D_eq_zero_of_not_mem K h]

end Pow

end OwnAbc.Step3
