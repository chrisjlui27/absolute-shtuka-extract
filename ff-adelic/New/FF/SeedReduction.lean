import New.Seed.Uncrossing.ThinCycles
import Mathlib.Algebra.Polynomial.Degree.CardPowDegree

/-!
# The seed over `F_q[t]`: reduction to one statement about counts modulo `p`

Long-term item L1 (Dec 30 plan): existence of Sernau's `AdelicModel` over `F_q(t)`. Of the four
existence steps only step 1 (the seed, `PlaneNet.hasNonTreeFunctional`) uses `ℤ ⊂ 𝓞 K`. This file

1. gives `F_q[t]` the scalar structure of the dictionary: trivial absolute value, and the house
   `‖f‖ = q ^ deg f` as norm (`FFSeed.instValuedSeminormedRing`);
2. states the seed over any `ValuedSeminormedRing` (`HasNonTreeFunctionalOver`), which for `𝓞 K` is
   Sernau's statement verbatim (`hasNonTreeFunctionalOver_iff`);
3. proves that over every ring `R` of characteristic `p` with the trivial absolute value on which the
   constants `F_p` have norm at most one (for example `F_q[t]` with the house, or `F_q` itself),
   the failure of the seed gives an **exact** identity of counts modulo `p`
   (`crossingCollapse_of_not_hasNonTreeFunctionalOver`): each network on `n` crossing chords is,
   modulo `p`, an `F_p`-combination of fewer than `2 ^ r` networks on thin cycles. There is no
   error term and no modulus `2 ^ b`: the number-field transference step disappears.

So the seed over `F_q[t]` follows from one combinatorial statement, `¬ CrossingCollapse p`, which
depends only on the characteristic `p` (not on `q`, not on `t`). That statement is the
characteristic-`p` analogue of what Sernau's folders `VertexReduction` and `Diagonalization`
refute over `ℤ` with real values modulo one. It is NOT proved here.
-/

open Finset Filter Real Tensor TensorClass Polynomial PlaneNet
open Fintype (card)

namespace FFSeed

/-! ### 1. The scalars `F_q[t]` -/

section Scalars

variable (Fq : Type) [Field Fq] [Fintype Fq]

/-- The house of `F_q[t]` as a real absolute value: `f ↦ q ^ deg f`, `0 ↦ 0`. It is the absolute
value at the place `∞`, the function-field analogue of the largest conjugate. -/
noncomputable def house : AbsoluteValue Fq[X] ℝ where
  toFun f := ((cardPowDegree f : ℤ) : ℝ)
  map_mul' f g := by simp
  nonneg' f := by exact_mod_cast (cardPowDegree (Fq := Fq)).nonneg f
  eq_zero' f := by simp
  add_le' f g := by exact_mod_cast (cardPowDegree (Fq := Fq)).add_le f g

theorem house_C_le_one (a : Fq) : house Fq (C a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · simp [house, cardPowDegree_of_ne_zero _ (C_ne_zero.2 ha)]

/-- `F_q[t]` with the house as norm. -/
noncomputable instance normedCommRing : NormedCommRing Fq[X] :=
  { (house Fq).toNormedRing with mul_comm := mul_comm }

theorem norm_eq_house (f : Fq[X]) : ‖f‖ = house Fq f := rfl

/-- The ring structure of the normed ring is that of `Fq[X]` (no diamond). -/
example : (normedCommRing Fq).toCommRing = (inferInstance : CommRing Fq[X]) := rfl

open Classical in
/-- **The dictionary's scalars.** `F_q[t]` with the trivial absolute value (it only tells zero from
nonzero) and the house as seminorm, as `𝓞 K` has in Sernau's tree (`Tensor.ValuedSeminormedRing`). -/
noncomputable instance instValuedSeminormedRing : ValuedSeminormedRing Fq[X] where
  __ := normedCommRing Fq
  abv := 1
  norm_one_le := by
    rw [norm_eq_house, ← C_1]
    exact house_C_le_one Fq 1

end Scalars

/-! ### 2. The seed over any scalar ring -/

/-- **Step 1 (Seed) over any scalar ring.** Some functional on four points has a wire metric that
breaks the four-point condition of trees. For `𝓞 K` this is `Tensor.HasNonTreeFunctional K`. -/
def HasNonTreeFunctionalOver (R : Type) [ValuedSeminormedRing R] : Prop :=
  ∃ F : Functional R (Fin 4),
    max (F.dist 0 1 + F.dist 2 3) (F.dist 0 3 + F.dist 1 2) < F.dist 0 2 + F.dist 1 3

open NumberField in
theorem hasNonTreeFunctionalOver_iff (K : Type) [Field K] [NumberField K] :
    HasNonTreeFunctionalOver (𝓞 K) ↔ HasNonTreeFunctional K := Iff.rfl

/-! ### 3. Failure of the seed in characteristic `p` -/

section CharP

variable {R : Type} [ValuedSeminormedRing R]

/-- For the trivial absolute value a comparison of sizes is a test of vanishing
(Sernau's `Tensor.forall_abv_lt_exp_iff`, for any ring with trivial `abv`). -/
theorem forall_abv_lt_exp_iff' (triv : ∀ a : R, a ≠ 0 → abv R a = 1) {J : Type} {z : J → R}
    {y : J → ℝ} {s : R} {x : ℝ} :
    (∀ t, (∀ j, abv R (z j) < Real.exp (y j + t)) → abv R s < Real.exp (x + t)) ↔
      ((∀ j, y j ≤ x → z j = 0) → s = 0) := by
  classical
  have lt_iff (a : R) (t : ℝ) : abv R a < Real.exp t ↔ (t ≤ 0 → a = 0) := by
    by_cases ha : a = 0
    · simp [ha, Real.exp_pos]
    · rw [triv a ha]
      simp only [ha, imp_false, not_le]
      constructor
      · intro h; by_contra h'; push Not at h'
        exact absurd h (not_lt.2 (by simpa using Real.exp_le_one_iff.2 h'))
      · intro h; simpa using Real.one_lt_exp_iff.2 h
  simp only [lt_iff]
  exact ⟨fun bound => by simpa using bound (-x),
    fun vanishes t small le => vanishes fun j cheap => small j (by linarith)⟩

variable (h : ¬HasNonTreeFunctionalOver R)
include h

/-- Sernau's `PlaneNet.diagonals_isAsympRestriction_sides` over any scalar ring: the proof is his,
with `𝓞 K` replaced by `R`. -/
theorem diagonals_isAsympRestriction_sides' {ε : ℝ} (hε : 0 < ε) :
    (wires R PlaneNet.diagonals, 1 + ε) ≼
      AddSubmonoid.closure (.range fun p => (wires R (PlaneNet.sides p), (1 : ℝ))) := by
  set U := AddSubmonoid.closure (.range fun p => (wires R (PlaneNet.sides p), (1 : ℝ)))
  have given (p) : (wires R (PlaneNet.sides p), 1) ∈ U := AddSubmonoid.subset_closure ⟨p, rfl⟩
  have wire_le (p) : wire R 0 p ≤ wires R (PlaneNet.sides 0) + wires R (PlaneNet.sides 1) :=
    calc _ ≤ push id (ghz Bool) := by grw [wire, push_ghz_le, push_id]
      _ ≤ wires R (∑ i, {s(i, i + 1)}) := PlaneNet.push_ghz_le_wires id
      _ = _ := (congrArg _ (by decide)).trans (map_add ..)
  have finite (a : TensorClass R (Fin 4)) : ∃ x, (a, x) ≼ U :=
    exists_rel_of_wire_le 0 (fun p => ⟨_, add_mem (given 0) (given 1), wire_le p⟩) a
  have diagonals_le (F : Functional R (Fin 4)) (obeys : U ≤ F.logBounds) :
      F (wires R PlaneNet.diagonals) ≤ exp 1 := by
    have pair (u v u' v') :
        F (wires R ({s(u, v)} + {s(u', v')})) = exp ((F.dist u v + F.dist u' v') * log 2) := by
      simp [add_mul, exp_add, -Multiset.singleton_add]
    have sides_le (p) : F (wires R (PlaneNet.sides p)) ≤ exp 1 := by
      simpa only [Functional.mem_logBounds] using obeys (given p)
    have tree : F.dist 0 2 + F.dist 1 3 ≤ max (F.dist 0 1 + F.dist 2 3) (F.dist 0 3 + F.dist 1 2) :=
      le_of_not_gt fun lt => h ⟨F, lt⟩
    calc F (wires R PlaneNet.diagonals)
      _ ≤ max (F (wires R ({s(0, 1)} + {s(2, 3)})))
          (F (wires R ({s(0, 3)} + {s(1, 2)}))) := by
        simp only [pair]
        grw [tree, max_mul_of_nonneg _ _ (by positivity), exp_monotone.map_max]
      _ ≤ exp 1 := max_le (sides_le 0) (sides_le 1)
  exact rel_of_forall_lt finite fun F obeys => (diagonals_le F obeys).trans_lt (by simpa)

omit h in
/-- **Where characteristic `p` enters** (replaces Sernau's
`PlaneNet.IsNetwork.exists_orthogonal_of_imagesInHull`). Over `R` of characteristic `p`, with the
trivial absolute value and constants of norm at most one, a hull statement for the tensor of a
multigraph says: every vector over `F_p` orthogonal to few networks on cheap multigraphs is
orthogonal to `U`, all counts read modulo `p`. Sernau reads a short *integer* vector inside `𝓞 K`;
here the test vectors are constant, so there is no size condition beyond the number of inputs. -/
theorem exists_orthogonal_zmod (p : ℕ) [Fact p.Prime] [CharP R p] [Nontrivial R]
    (triv : ∀ a : R, a ≠ 0 → abv R a = 1)
    (unit_norm : ∀ z : ZMod p, ‖ZMod.castHom (dvd_refl p) R z‖ ≤ 1)
    {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] {m : Multiset (Sym2 V)}
    {U : (V → A) → ℤ} (network : PlaneNet.IsNetwork m U)
    {δ e t : ℝ} {B : Set (TensorClass R V × ℝ)} (hull : ImagesInHull δ e (wires R m, t) B)
    {c : ℕ} (inputs : card (V → A) ≤ 2 ^ c) {M : Set (Multiset (Sym2 V))}
    (cheap : ∀ q ∈ B, q.2 ≤ t + e + δ * c → ∃ m' ∈ M, q.1 = wires R m') :
    ∃ (ι : Type) (_ : Fintype ι) (Y : ι → (V → A) → ℤ), card ι ≤ exp e ∧
      (∀ i, ∃ m' ∈ M, PlaneNet.IsNetwork m' (Y i)) ∧
        ∀ y : (V → A) → ZMod p, (∀ i, y ⬝ᵥ (fun x => (Y i x : ZMod p)) = 0) →
          y ⬝ᵥ (fun x => (U x : ZMod p)) = 0 := by
  set ι₀ := ZMod.castHom (dvd_refl p) R
  have inj : Function.Injective ι₀ := ι₀.injective
  have U_mem : (↑) ∘ U ∈ (wires R m).images (PlaneNet.knowing Function.eval) :=
    PlaneNet.mem_images_wires_iff.2 ⟨U, network, rfl⟩
  obtain ⟨J, _, q, Rj, few, mem, image, bound⟩ := hull id _ _ (by simpa using U_mem)
  let ι := {j // (q j).2 ≤ t + e + δ * c}
  have span (φ : (V → A) → R) (light : mass φ ≤ exp c) (kills : ∀ j : ι, φ ⬝ᵥ Rj j = 0) :
      φ ⬝ᵥ (↑) ∘ U = 0 :=
    (forall_abv_lt_exp_iff' triv).1 (bound φ c light) fun j small => kills ⟨j, small⟩
  choose m' m'_mem wires_eq using fun j : ι => cheap (q j) (mem j) j.2
  have counts (j : ι) : ∃ Y, PlaneNet.IsNetwork (m' j) Y ∧ (↑) ∘ Y = Rj j :=
    PlaneNet.mem_images_wires_iff.1 (by simpa only [push_id, wires_eq] using image j)
  choose Y networks value_eq using counts
  refine ⟨ι, inferInstance, Y, by grw [Fintype.card_subtype_le, few],
    fun j => ⟨m' j, m'_mem j, networks j⟩, fun y orthogonal => ?_⟩
  -- Read `y` as a constant form over `R`.
  let φ : (V → A) → R := fun x => ι₀ (y x)
  have cast_eq (n : ℤ) : ((n : ℤ) : R) = ι₀ (n : ZMod p) := (map_intCast ι₀ n).symm
  have vanishes_iff (T : (V → A) → ℤ) :
      φ ⬝ᵥ (↑) ∘ T = 0 ↔ y ⬝ᵥ (fun x => (T x : ZMod p)) = 0 := by
    have : φ ⬝ᵥ (↑) ∘ T = ι₀ (y ⬝ᵥ (fun x => (T x : ZMod p))) := by
      simp only [dotProduct, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Function.comp_apply, φ, map_mul, map_intCast]
    rw [this, ← map_zero ι₀, inj.eq_iff]
  have light : mass φ ≤ exp c := calc mass φ
    _ ≤ ∑ _x : V → A, (1 : ℝ) := sum_le_sum fun x _ => unit_norm (y x)
    _ = card (V → A) := by simp
    _ ≤ 2 ^ c := by exact_mod_cast inputs
    _ ≤ exp c := by grw [← exp_one_pow, ← add_one_le_exp, one_add_one_eq_two]
  have kills (j : ι) : φ ⬝ᵥ Rj j = 0 := by rw [← value_eq, vanishes_iff, orthogonal]
  exact (vanishes_iff U).1 (span φ light kills)

omit h in
/-- Exact linear algebra over a field: orthogonality tests put `U` in the span of the `Y i`
(from `ff-seed/FFSeed.lean`, Dec 26). -/
theorem exists_eq_sum_of_orthogonal {F : Type*} [Field F] {I ι : Type*} [Fintype I]
    [DecidableEq I] [Fintype ι] (U : I → F) (Y : ι → I → F)
    (hyp : ∀ y : I → F, (∀ i, y ⬝ᵥ Y i = 0) → y ⬝ᵥ U = 0) : ∃ c : ι → F, U = ∑ i, c i • Y i := by
  have hU : U ∈ Submodule.span F (Set.range Y) := by
    by_contra hU
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hU inferInstance
    let y : I → F := fun j => f (Pi.single j 1)
    have hy : ∀ v : I → F, f v = y ⬝ᵥ v := fun v => by
      have := LinearMap.pi_apply_eq_sum_univ f v
      rw [this, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [y, smul_eq_mul, mul_comm]
      congr 2; ext k; simp [Pi.single_apply, eq_comm]
    refine hf ?_
    rw [hy]
    refine hyp y fun i => ?_
    rw [← hy]
    have : f (Y i) ∈ (Submodule.span F (Set.range Y)).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
    rw [hmap] at this
    simpa using this
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hU
  exact ⟨c, hc.symm⟩

end CharP

/-- **The residual combinatorial statement** (characteristic `p`). For each `C`, for all large `r`:
every network `U` on `n ≤ C r` chords along each diagonal of a square, with at most `2 ^ (C r)`
families of inputs, is **modulo `p` exactly** an `F_p`-combination of fewer than `2 ^ r` networks on
thin cycles (at most `n + r` chords at each corner). This is the char-`p` form of Sernau's
`HasThinApproximation` with error `0` and no modulus. The seed over `F_q[t]` follows from its
negation (`hasNonTreeFunctionalOver_polynomial_of_not_crossingCollapse`). -/
def CrossingCollapse (p : ℕ) : Prop :=
  ∀ C : ℕ, ∀ᶠ r in atTop, ∀ n ≤ C * r, ∀ {A : Type} [Fintype A] {U : (Fin 4 → A) → ℤ},
    card (Fin 4 → A) ≤ 2 ^ (C * r) → PlaneNet.IsNetwork (n • PlaneNet.diagonals) U →
      ∃ (ι : Type) (_ : Fintype ι) (Y : ι → (Fin 4 → A) → ℤ) (c : ι → ZMod p), card ι < 2 ^ r ∧
        (∀ i, ∃ m ∈ PlaneNet.thinCycles (n + r), PlaneNet.IsNetwork m (Y i)) ∧
          (fun x => (U x : ZMod p)) = ∑ i, c i • fun x => (Y i x : ZMod p)

open scoped Pointwise in
/-- **Failure of the seed in characteristic `p` collapses crossings exactly.** Let `R` have
characteristic `p`, the trivial absolute value, and constants of norm at most one. If no functional
over `R` breaks the four-point condition, then `CrossingCollapse p`. The proof follows Sernau's
`eventually_exists_thinCycles`; the transference step (`eventually_hasThinApproximation`) is
replaced by exact linear algebra over `F_p`. -/
theorem crossingCollapse_of_not_hasNonTreeFunctionalOver {R : Type} [ValuedSeminormedRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] [Nontrivial R]
    (triv : ∀ a : R, a ≠ 0 → abv R a = 1)
    (unit_norm : ∀ z : ZMod p, ‖ZMod.castHom (dvd_refl p) R z‖ ≤ 1)
    (h : ¬HasNonTreeFunctionalOver R) : CrossingCollapse p := by
  intro C
  obtain ⟨ε, ε_pos, small⟩ : ∃ ε > 0, C * ε < (1 / 4 : ℝ) := exists_pos_mul_lt (by norm_num) _
  obtain ⟨D, hull⟩ := (diagonals_isAsympRestriction_sides' h ε_pos).exists_forall_imagesInHull ε_pos
  filter_upwards [(eventually_gt_atTop (4 * D)).natCast_atTop] with r large n hn A _ U inputs network
  have quarter : ε * (C * r : ℕ) ≤ r / 4 := by
    grw [Nat.cast_mul, ← mul_assoc, mul_comm ε, small, mul_comm, mul_one_div]
  have share : ε * n ≤ r / 4 := by grw [hn, quarter]
  set S := AddSubmonoid.closure (.range fun p => (wires R (PlaneNet.sides p), (1 : ℝ)))
  have power : ImagesInHull ε (ε * n + D) (wires R (n • PlaneNet.diagonals), n + ε * n) (n • S) := by
    simpa [mul_add, mul_comm] using hull n _ (Set.nsmul_mem_nsmul rfl)
  have thin (q) (mem : q ∈ n • (S : Set (TensorClass R _ × ℝ)))
      (cheap : q.2 ≤ n + ε * n + (ε * n + D) + ε * (C * r : ℕ)) :
      ∃ m ∈ PlaneNet.thinCycles (n + r), q.1 = wires R m := by
    obtain ⟨k, factors⟩ : ∃ k : Fin 2 → ℕ, q = ∑ p, k p • (wires R (PlaneNet.sides p), 1) :=
      AddSubmonoid.mem_closure_range_iff_of_fintype.1 (AddSubmonoid.nsmul_subset le_rfl mem)
    have number := calc ((∑ p, k p : ℕ) : ℝ)
      _ = q.2 := by simp [factors]
      _ ≤ n + r := by linarith only [cheap, quarter, share, large]
    refine ⟨∑ p, k p • PlaneNet.sides p, ⟨k, mod_cast number, rfl⟩, ?_⟩
    simp [factors, -Multiset.singleton_add]
  obtain ⟨ι, _, Y, few, networks, orth⟩ :=
    exists_orthogonal_zmod p triv unit_norm network power inputs thin
  have few' : card ι < 2 ^ r := by
    exact_mod_cast calc (card ι : ℝ)
      _ ≤ exp (ε * n + D) := few
      _ < exp (r * log 2) := exp_lt_exp.2 (by nlinarith [log_two_gt_d9, r.cast_nonneg (α := ℝ)])
      _ = 2 ^ r := by rw [exp_nat_mul, exp_log two_pos]
  classical
  obtain ⟨c, hc⟩ := exists_eq_sum_of_orthogonal _ (fun i x => (Y i x : ZMod p)) orth
  exact ⟨ι, inferInstance, Y, c, few', networks, hc⟩

/-! ### 4. The case `F_q[t]` -/

section Polynomial

variable (Fq : Type) [Field Fq] [Fintype Fq] (p : ℕ) [Fact p.Prime] [CharP Fq p]

open Classical in
theorem abv_polynomial (a : Fq[X]) (ha : a ≠ 0) : abv Fq[X] a = 1 := by
  show (1 : Valuation Fq[X] NNReal) a = 1
  exact Valuation.one_apply_of_ne_zero ha

omit [Fact p.Prime] in
theorem norm_castHom_le_one (z : ZMod p) : ‖ZMod.castHom (dvd_refl p) Fq[X] z‖ ≤ 1 := by
  have : ZMod.castHom (dvd_refl p) Fq[X] z = C (ZMod.castHom (dvd_refl p) Fq z) := by
    rw [← Polynomial.algebraMap_eq (R := Fq)]
    exact (RingHom.congr_fun (Subsingleton.elim ((algebraMap Fq Fq[X]).comp
      (ZMod.castHom (dvd_refl p) Fq)) _) z).symm
  rw [this, norm_eq_house]
  exact house_C_le_one Fq _

/-- **Seed over `F_q[t]`, reduced.** If crossings do not collapse modulo `p`, then some functional
over `F_q[t]` (trivial absolute value, house `q ^ deg`) breaks the four-point condition. -/
theorem hasNonTreeFunctionalOver_polynomial_of_not_crossingCollapse
    (hp : ¬CrossingCollapse p) : HasNonTreeFunctionalOver Fq[X] := by
  by_contra h
  exact hp (crossingCollapse_of_not_hasNonTreeFunctionalOver p (abv_polynomial Fq)
    (norm_castHom_le_one Fq p) h)

end Polynomial

end FFSeed
