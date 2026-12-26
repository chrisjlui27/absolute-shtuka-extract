import Mathlib
import AdelesModPrimes.PrimeLevelCone

/-!
# Split layer (round 5, slug `split-layer`)

The arithmetic variables `π_d : ℤ/m → ℤ/d` (`d ∣ m`, reduction mod `d`) on uniform `ℤ/m`:

1. `entropy_castHom` : `H(π_d) = log d`.
2. `entropy_joint` : `H(π_d, π_e) = log lcm(d,e)` (the joint is `π_lcm` up to an injection).
3. `mi_castHom` : `I(π_d; π_e) = log gcd(d,e)`.
4. `log_gcd_eq_sum_min` : `log gcd(d,e) = Σ_p log p · min(v_p d, v_p e)` (sum of min-kernels).
5. `vec`, `pair` : explicit Hilbert vectors `v_d = Σ_p Σ_{k < v_p d} √(log p) e_{p,k}`;
   `pair_vec` : `⟪v_d, v_e⟫ = log gcd(d,e)`;
   `flat_layer` : `⟪v_d, v_e⟫ = I(π_d; π_e)` and `‖v_d‖² = H(π_d)` (Theorem B with equality),
   `chain_tight` : `d ∣ e ⇒ ⟪v_d, v_e⟫ = ‖v_d‖²`;
   `gram_psd` : `Σ c_i c_j log gcd(d_i,d_j) ≥ 0`.
6. Dictionary (clause 1/6): `norm_sq_vec` (`‖v_d‖² = log d`, the height),
   `block_support` (the prime blocks where `v_d ≠ 0` are exactly the primes of `d`, so their
   number is `ω(d)`), `first_slice_rad` (the `k = 0` slice has `‖·‖² = log rad d`).
-/

open Real Finset

namespace AdelesModPrimes.SplitLayer
open AdelesModPrimes.CommutativeNoGo AdelesModPrimes.AffineLayer AdelesModPrimes.PrimeLevelCone

/-! ### 1. Uniform law of an additive homomorphism -/

section hom
variable {G H : Type} [AddCommGroup G] [Fintype G] [Nonempty G] [AddCommGroup H] [DecidableEq H]

lemma law_hom_translate (f : G →+ H) (g : G) :
    (FinProb.uniform G).law f (f g) = (FinProb.uniform G).law f 0 := by
  unfold FinProb.law
  refine Fintype.sum_equiv (Equiv.subRight g) _ _ fun ω => ?_
  simp only [Equiv.subRight_apply, map_sub, sub_eq_zero, FinProb.uniform]

lemma law_hom_out (f : G →+ H) (a : H) (ha : a ∉ Finset.univ.image f) :
    (FinProb.uniform G).law f a = 0 := by
  unfold FinProb.law
  refine Finset.sum_eq_zero fun ω _ => ?_
  rw [ite_eq_right_iff]; intro h; exact absurd (Finset.mem_image.mpr ⟨ω, by simp, h⟩) ha

lemma law_hom (f : G →+ H) (a : H) :
    (FinProb.uniform G).law f a =
      if a ∈ Finset.univ.image f then (FinProb.uniform G).law f 0 else 0 := by
  split_ifs with ha
  · obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp ha
    exact law_hom_translate f g
  · exact law_hom_out f a ha

variable [Fintype H]

/-- The law of a homomorphic image of the uniform measure is uniform on the range, so its
entropy is `log |range f|`. -/
theorem entropy_hom (f : G →+ H) :
    (FinProb.uniform G).entropy f = Real.log (Finset.univ.image f).card := by
  have hsum := sum_law (FinProb.uniform G) (fun ω => f ω)
  rw [Finset.sum_congr rfl fun a _ => law_hom f a, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul] at hsum
  unfold FinProb.entropy
  rw [Finset.sum_congr rfl fun a _ => congrArg Real.negMulLog (law_hom f a)]
  have h0 : ∀ a, Real.negMulLog (if a ∈ Finset.univ.image f then
      (FinProb.uniform G).law f 0 else 0) =
      if a ∈ Finset.univ.image f then Real.negMulLog ((FinProb.uniform G).law f 0) else 0 := by
    intro a; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun a _ => h0 a, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  have hc : (0 : ℝ) < (Finset.univ.image f).card := by
    have : (Finset.univ.image f).Nonempty := Finset.univ_nonempty.image f
    exact_mod_cast this.card_pos
  have hL : (FinProb.uniform G).law f 0 = 1 / (Finset.univ.image f).card := by
    field_simp; linarith
  rw [hL, Real.negMulLog, one_div, Real.log_inv]
  field_simp

theorem entropy_hom_surj (f : G →+ H) (hf : Function.Surjective f) :
    (FinProb.uniform G).entropy f = Real.log (Fintype.card H) := by
  rw [entropy_hom]
  congr 2
  rw [Finset.image_univ_of_surjective hf, Finset.card_univ]

end hom

/-! ### 2. Arithmetic variables on uniform `ℤ/m` -/

/-- `π_d : ℤ/m → ℤ/d`, reduction modulo `d ∣ m`. -/
abbrev piMod {m d : ℕ} (h : d ∣ m) : ZMod m →+ ZMod d :=
  (ZMod.castHom h (ZMod d)).toAddMonoidHom

variable {m : ℕ} [NeZero m]

theorem entropy_castHom {d : ℕ} [NeZero d] (h : d ∣ m) :
    (FinProb.uniform (ZMod m)).entropy (piMod h) = Real.log d := by
  rw [entropy_hom_surj _ (ZMod.ringHom_surjective _), ZMod.card]

/-- The joint reduction `ℤ/L → ℤ/d × ℤ/e` is injective for `L = lcm d e`. -/
lemma joint_inj {d e : ℕ} [NeZero d] [NeZero e] :
    Function.Injective (fun x : ZMod (Nat.lcm d e) =>
      ((ZMod.castHom (Nat.dvd_lcm_left d e) (ZMod d)) x,
        (ZMod.castHom (Nat.dvd_lcm_right d e) (ZMod e)) x)) := by
  have hL : NeZero (Nat.lcm d e) :=
    ⟨Nat.lcm_ne_zero (NeZero.ne d) (NeZero.ne e)⟩
  let F : ZMod (Nat.lcm d e) →+* ZMod d × ZMod e :=
    (ZMod.castHom (Nat.dvd_lcm_left d e) (ZMod d)).prod
      (ZMod.castHom (Nat.dvd_lcm_right d e) (ZMod e))
  change Function.Injective F
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [← ZMod.natCast_zmod_val x] at hx ⊢
  simp only [F, RingHom.prod_apply, ZMod.castHom_apply, Prod.mk_eq_zero] at hx
  rw [ZMod.cast_natCast (Nat.dvd_lcm_left d e), ZMod.cast_natCast (Nat.dvd_lcm_right d e),
    ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff] at hx
  rw [ZMod.natCast_eq_zero_iff]
  exact Nat.lcm_dvd hx.1 hx.2

theorem entropy_joint {d e : ℕ} [NeZero d] [NeZero e] (hd : d ∣ m) (he : e ∣ m) :
    (FinProb.uniform (ZMod m)).entropy (fun n => (piMod hd n, piMod he n)) =
      Real.log (Nat.lcm d e) := by
  have hL : NeZero (Nat.lcm d e) :=
    ⟨Nat.lcm_ne_zero (NeZero.ne d) (NeZero.ne e)⟩
  have hLm : Nat.lcm d e ∣ m := Nat.lcm_dvd hd he
  have e1 : (fun n => (piMod hd n, piMod he n)) = fun n =>
      (fun x : ZMod (Nat.lcm d e) =>
        ((ZMod.castHom (Nat.dvd_lcm_left d e) (ZMod d)) x,
          (ZMod.castHom (Nat.dvd_lcm_right d e) (ZMod e)) x)) (piMod hLm n) := by
    funext n
    simp only [piMod, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
    rw [← RingHom.comp_apply, ← RingHom.comp_apply, ZMod.castHom_comp, ZMod.castHom_comp]
  rw [e1, entropy_comp_inj _ _ joint_inj, entropy_castHom]

/-- **Arithmetic mutual information**: `I(n mod d; n mod e) = log gcd(d,e)`. -/
theorem mi_castHom {d e : ℕ} [NeZero d] [NeZero e] (hd : d ∣ m) (he : e ∣ m) :
    mi (FinProb.uniform (ZMod m)) (piMod hd) (piMod he) = Real.log (Nat.gcd d e) := by
  unfold mi
  rw [entropy_castHom, entropy_castHom, entropy_joint hd he]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne e
  have hg0 : (Nat.gcd d e : ℝ) ≠ 0 := by
    exact_mod_cast Nat.gcd_ne_zero_left (NeZero.ne d)
  have hl0 : (Nat.lcm d e : ℝ) ≠ 0 := by
    exact_mod_cast Nat.lcm_ne_zero (NeZero.ne d) (NeZero.ne e)
  have hgl : (Nat.gcd d e : ℝ) * Nat.lcm d e = d * e := by exact_mod_cast Nat.gcd_mul_lcm d e
  rw [← Real.log_mul hd0 he0, ← hgl, Real.log_mul hg0 hl0]; ring

/-! ### 3. `log gcd` is a sum of min-kernels over the primes -/

/-- `log n = Σ_{p ≤ N} v_p(n) log p` for `n ≤ N`. -/
lemma log_eq_sum_range {n N : ℕ} (hnN : n ≤ N) :
    Real.log n = ∑ p ∈ Finset.range (N + 1), (n.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ ?_ _ (fun _ _ => by simp)
  intro p hp
  rw [Nat.support_factorization] at hp
  exact Finset.mem_range.mpr (by have := Nat.le_of_mem_primeFactors hp; omega)

lemma log_gcd_eq_sum_min {d e N : ℕ} (hd : d ≠ 0) (he : e ≠ 0) (hdN : d ≤ N) :
    Real.log (Nat.gcd d e) = ∑ p ∈ Finset.range (N + 1),
      Real.log p * (min (d.factorization p) (e.factorization p) : ℕ) := by
  rw [log_eq_sum_range (le_trans (Nat.gcd_le_left e (Nat.pos_of_ne_zero hd)) hdN)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Nat.factorization_gcd hd he, Finsupp.inf_apply]
  simp only [Nat.cast_min]; ring_nf

/-! ### 4. The explicit Hilbert layer -/

/-- `v_d(p,k) = √(log p)` if `k < v_p(d)`, else `0`: the "divisor of `d` with weights `log p`",
one coordinate `e_{p,k}` for each power `p^{k+1} ∣ d`. -/
noncomputable def vec (d : ℕ) (x : ℕ × ℕ) : ℝ :=
  if x.2 < d.factorization x.1 then √(Real.log x.1) else 0

/-- Euclidean pairing on the box `[0,N] × [0,N]` (contains the support of every `v_d`, `d ≤ N`). -/
noncomputable def pair (N : ℕ) (v w : ℕ × ℕ → ℝ) : ℝ :=
  ∑ x ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), v x * w x

lemma count_lt {a N : ℕ} (c : ℝ) (ha : a ≤ N + 1) :
    ∑ k ∈ Finset.range (N + 1), (if k < a then c else 0) = a * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 2
  have : (Finset.range (N + 1)).filter (fun k => k < a) = Finset.range a := by
    ext k; simp; omega
  rw [this, Finset.card_range]

/-- **The flat layer**: `⟪v_d, v_e⟫ = log gcd(d,e)`. -/
theorem pair_vec {d e N : ℕ} (hd : d ≠ 0) (he : e ≠ 0) (hdN : d ≤ N) :
    pair N (vec d) (vec e) = Real.log (Nat.gcd d e) := by
  rw [log_gcd_eq_sum_min hd he hdN]
  unfold pair
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have h1 : ∀ k, vec d (p, k) * vec e (p, k) =
      if k < min (d.factorization p) (e.factorization p) then Real.log p else 0 := by
    intro k
    unfold vec
    simp only
    by_cases h1 : k < d.factorization p <;> by_cases h2 : k < e.factorization p <;>
      simp [h1, h2, Real.mul_self_sqrt hlog, lt_min_iff]
  simp_rw [h1]
  rw [count_lt]
  · ring
  · have := Nat.factorization_lt p hd; omega

theorem norm_sq_vec {d N : ℕ} (hd : d ≠ 0) (hdN : d ≤ N) :
    pair N (vec d) (vec d) = Real.log d := by
  rw [pair_vec hd hd hdN, Nat.gcd_self]

/-- **Theorem B as an equality, on the arithmetic variables of uniform `ℤ/m`**:
`⟪v_d, v_e⟫ = I(n mod d; n mod e)` and `‖v_d‖² = H(n mod d)`. -/
theorem flat_layer {d e : ℕ} [NeZero d] [NeZero e] (hd : d ∣ m) (he : e ∣ m) :
    pair m (vec d) (vec e) = mi (FinProb.uniform (ZMod m)) (piMod hd) (piMod he) ∧
    pair m (vec d) (vec d) = (FinProb.uniform (ZMod m)).entropy (piMod hd) := by
  have hdm : d ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) hd
  refine ⟨?_, ?_⟩
  · rw [pair_vec (NeZero.ne d) (NeZero.ne e) hdm, mi_castHom]
  · rw [norm_sq_vec (NeZero.ne d) hdm, entropy_castHom]

/-- **Chain bound is tight**: `d ∣ e ⇒ ⟪v_d, v_e⟫ = ‖v_d‖² = c·H(π_d)`. -/
theorem chain_tight {d e N : ℕ} (hd : d ≠ 0) (he : e ≠ 0) (hdN : d ≤ N) (hde : d ∣ e) :
    pair N (vec d) (vec e) = pair N (vec d) (vec d) := by
  rw [pair_vec hd he hdN, norm_sq_vec hd hdN, Nat.gcd_eq_left hde]

/-- **The Gram matrix `[log gcd(d_i, d_j)]` is positive semidefinite.** -/
theorem gram_psd {ι : Type*} (s : Finset ι) (d : ι → ℕ) (c : ι → ℝ) (N : ℕ)
    (hd : ∀ i ∈ s, d i ≠ 0) (hN : ∀ i ∈ s, d i ≤ N) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * Real.log (Nat.gcd (d i) (d j)) := by
  have e : ∑ i ∈ s, ∑ j ∈ s, c i * c j * Real.log (Nat.gcd (d i) (d j)) =
      ∑ x ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (∑ i ∈ s, c i * vec (d i) x) ^ 2 := by
    have : ∀ i ∈ s, ∀ j ∈ s, c i * c j * Real.log (Nat.gcd (d i) (d j)) =
        ∑ x ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
          (c i * vec (d i) x) * (c j * vec (d j) x) := by
      intro i hi j hj
      rw [← pair_vec (hd i hi) (hd j hj) (hN i hi), pair, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => this i hi j hj]
    simp_rw [sq, Finset.sum_mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [e]
  exact Finset.sum_nonneg fun x _ => sq_nonneg _

/-! ### 5. Dictionary (clauses 1 and 6) -/

open Classical in
/-- The prime blocks on which `v_d` is non-zero are exactly the primes dividing `d`
(so there are `ω(d)` of them: `rad d` is the support). -/
theorem block_support {d N : ℕ} (hd : d ≠ 0) (hdN : d ≤ N) :
    (Finset.range (N + 1)).filter (fun p => ∃ k, vec d (p, k) ≠ 0) = d.primeFactors := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, vec, ne_eq, ite_eq_right_iff, not_forall,
    Nat.mem_primeFactors]
  constructor
  · rintro ⟨-, k, hk, hs⟩
    refine ⟨?_, ?_, hd⟩
    · by_contra hp; rw [Nat.factorization_eq_zero_of_not_prime d hp] at hk; omega
    · by_contra hp
      rw [Nat.factorization_eq_zero_of_not_dvd hp] at hk; omega
  · rintro ⟨hp, hpd, -⟩
    refine ⟨by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hpd; omega, 0, ?_, ?_⟩
    · exact (hp.factorization_pos_of_dvd hd hpd)
    · rw [Real.sqrt_eq_zero (Real.log_natCast_nonneg p)]
      exact (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'

/-- The `k = 0` slice of `v_d` (one coordinate per prime of `d`) has squared norm
`log rad d = Σ_{p ∣ d} log p`, while the whole vector has `log d` (`norm_sq_vec`). -/
theorem first_slice_rad {d N : ℕ} (hd : d ≠ 0) (hdN : d ≤ N) :
    ∑ p ∈ Finset.range (N + 1), vec d (p, 0) ^ 2 =
      Real.log (∏ p ∈ d.primeFactors, p) := by
  rw [Real.log_prod (fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  rw [← Finset.sum_subset (s₁ := d.primeFactors)]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hd
      (Nat.dvd_of_mem_primeFactors hp)
    simp [vec, this, Real.sq_sqrt (Real.log_natCast_nonneg p)]
  · intro p hp
    simp only [Finset.mem_range]
    have := Nat.le_of_mem_primeFactors hp; omega
  · intro p _ hp
    have : d.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp
    simp [vec, this]

/-! ### 6. What every metric-cone layer must do on arithmetic variables

In ANY metric-cone layer (Theorem B + chain, `PrimeLevelCone.MetricConeLayer`; no exactness,
no curvature assumption) the arithmetic angles are: forced on comparable pairs, forced `= π/2`
on coprime pairs (pair law), and bounded below by the flat value on all pairs.  The upper bound
on incomparable non-coprime pairs (e.g. `(4,6)` at `ℤ/12`) needs CAT(1) (memo, §2). -/

omit [NeZero m] in
lemma reduce_comp {d e : ℕ} (hd : d ∣ m) (he : e ∣ m) (hde : d ∣ e) (n : ZMod m) :
    piMod hd n = ZMod.castHom hde (ZMod d) (piMod he n) := by
  simp only [piMod, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
  rw [← RingHom.comp_apply, ZMod.castHom_comp]

theorem arith_angle_lower {c : ℝ} (M : MetricConeLayer (FinProb.uniform (ZMod m)) c)
    (hc : 0 < c) {d e : ℕ} [NeZero d] [NeZero e] (hd : d ∣ m) (he : e ∣ m)
    (hd1 : 1 < d) (he1 : 1 < e) :
    arccos (Real.log (Nat.gcd d e) / √(Real.log d * Real.log e)) ≤
      min (M.d (piMod hd) (piMod he)) π := by
  obtain ⟨t0, tπ⟩ := ConeLayer.min_pi_mem _ (M.d_nonneg (piMod hd) (piMod he))
  have h := M.thmB (piMod hd) (piMod he)
  rw [mi_castHom, entropy_castHom, entropy_castHom] at h
  exact ConeLayer.angle_ge_of_B hc (Real.log_pos (by exact_mod_cast hd1))
    (Real.log_pos (by exact_mod_cast he1)) t0 tπ h

theorem arith_angle_dvd {c : ℝ} (M : MetricConeLayer (FinProb.uniform (ZMod m)) c)
    (hc : 0 < c) {d e : ℕ} [NeZero d] [NeZero e] (hd : d ∣ m) (he : e ∣ m) (hde : d ∣ e)
    (hd1 : 1 < d) :
    M.d (piMod hd) (piMod he) = arccos √(Real.log d / Real.log e) := by
  have he1 : 1 < e := lt_of_lt_of_le hd1 (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne e)) hde)
  rw [metric_forced M hc (piMod hd) (piMod he) (ZMod.castHom hde (ZMod d))
    (reduce_comp hd he hde) (by rw [entropy_castHom]; exact Real.log_pos (by exact_mod_cast hd1))
    (by rw [entropy_castHom]; exact Real.log_pos (by exact_mod_cast he1)),
    entropy_castHom, entropy_castHom]

/-- Coprime arithmetic variables are at angle exactly `π/2`, with `n mod de` on the geodesic
(pair law), in every metric-cone layer. -/
theorem arith_angle_coprime {c : ℝ} (M : MetricConeLayer (FinProb.uniform (ZMod m)) c)
    (hc : 0 < c) {d e : ℕ} [NeZero d] [NeZero e] (hd : d ∣ m) (he : e ∣ m)
    (hcop : Nat.Coprime d e) (hd1 : 1 < d) (he1 : 1 < e) :
    min (M.d (piMod hd) (piMod he)) π = π / 2 ∧
    M.d (piMod hd) (piMod (hcop.mul_dvd_of_dvd_of_dvd hd he)) +
      M.d (piMod (hcop.mul_dvd_of_dvd_of_dvd hd he)) (piMod he) = π / 2 := by
  have : NeZero (d * e) := ⟨Nat.mul_ne_zero (NeZero.ne d) (NeZero.ne e)⟩
  have hJ := hcop.mul_dvd_of_dvd_of_dvd hd he
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne e
  obtain ⟨h1, h2, -, -⟩ := pair_law M hc (piMod hd) (piMod he) (piMod hJ)
    (ZMod.castHom (Nat.dvd_mul_right d e) (ZMod d)) (ZMod.castHom (Nat.dvd_mul_left e d) (ZMod e))
    (reduce_comp hd hJ _) (reduce_comp he hJ _)
    (by rw [entropy_castHom]; exact Real.log_pos (by exact_mod_cast hd1))
    (by rw [entropy_castHom]; exact Real.log_pos (by exact_mod_cast he1))
    (by rw [entropy_castHom, entropy_castHom, entropy_castHom, Nat.cast_mul,
      Real.log_mul hd0 he0])
    (by rw [mi_castHom, Nat.Coprime.gcd_eq_one hcop, Nat.cast_one, Real.log_one])
  exact ⟨h1, h2⟩

end AdelesModPrimes.SplitLayer

#print axioms AdelesModPrimes.SplitLayer.entropy_hom
#print axioms AdelesModPrimes.SplitLayer.entropy_castHom
#print axioms AdelesModPrimes.SplitLayer.entropy_joint
#print axioms AdelesModPrimes.SplitLayer.mi_castHom
#print axioms AdelesModPrimes.SplitLayer.log_gcd_eq_sum_min
#print axioms AdelesModPrimes.SplitLayer.pair_vec
#print axioms AdelesModPrimes.SplitLayer.flat_layer
#print axioms AdelesModPrimes.SplitLayer.chain_tight
#print axioms AdelesModPrimes.SplitLayer.gram_psd
#print axioms AdelesModPrimes.SplitLayer.block_support
#print axioms AdelesModPrimes.SplitLayer.first_slice_rad
#print axioms AdelesModPrimes.SplitLayer.arith_angle_lower
#print axioms AdelesModPrimes.SplitLayer.arith_angle_dvd
#print axioms AdelesModPrimes.SplitLayer.arith_angle_coprime
