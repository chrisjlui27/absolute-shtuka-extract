import Mathlib

/-!
# Step 9, duality part 11: cones of functionals and their multiplicative points

Status: **ours** (Mathlib only). Memo `research/own-existence/step9-math.md` §10.

Abstract setting: a commutative "monoid up to the functionals" `M` (`Mul`, `One`), and a set `C` of real
functionals that is closed (pointwise topology), a convex cone, stable under translation `f ↦ f(S·_)`, sees `M` as
commutative and unital, and is bounded: `0 ≤ f U ≤ c U · f 1`.

* `FCone.compact`: normalised members (`f 1 = 1`) form a compact set (Tychonoff).
* `FCone.limit`: constraints that hold up to `ε · e r · f 1` for every `ε > 0` hold exactly for some normalised
  member (ultrafilter limit).
* `FCone.dich`: for any `S` and `l > 0` some normalised member satisfies `l·g ≤ g(S·_)` everywhere or
  `g(S·_) ≤ l·g` everywhere (Cesàro sums of the iterates `l^{-n} f(S^n·_)`).
* `FCone.mult`: some normalised member is multiplicative (finite intersection property over all pairs `(S, l)`).
-/

noncomputable section

namespace OwnAbc.Step9.Dual
open Finset Filter Topology

variable {M : Type*} [Mul M] [One M]

/-- A cone of bounded, translation-stable functionals. -/
structure FCone (c : M → ℝ) (C : Set (M → ℝ)) : Prop where
  closed : IsClosed C
  add : ∀ f ∈ C, ∀ g ∈ C, f + g ∈ C
  smul : ∀ f ∈ C, ∀ a : ℝ, 0 ≤ a → a • f ∈ C
  tr : ∀ f ∈ C, ∀ S, (fun U => f (S * U)) ∈ C
  comm : ∀ f ∈ C, ∀ S T U, f (S * (T * U)) = f (T * (S * U))
  one : ∀ f ∈ C, ∀ S, f (S * 1) = f S
  bdd : ∀ f ∈ C, ∀ U, 0 ≤ f U ∧ f U ≤ c U * f 1

variable {c : M → ℝ} {C : Set (M → ℝ)}

theorem FCone.compact (h : FCone c C) : IsCompact {f ∈ C | f 1 = 1} := by
  refine (isCompact_univ_pi fun U => isCompact_Icc (a := (0 : ℝ)) (b := c U)).of_isClosed_subset
    (h.closed.inter (isClosed_eq (continuous_apply 1) continuous_const)) ?_
  rintro f ⟨hf, h1⟩ U -
  have := h.bdd f hf U
  rw [h1, mul_one] at this
  exact this

/-- Adding translation-invariant relations keeps a cone. -/
theorem FCone.restrict (h : FCone c C) (R : Set (ℝ × M × ℝ × M)) :
    FCone c {f ∈ C | ∀ r ∈ R, ∀ U, r.1 * f (r.2.1 * U) ≤ r.2.2.1 * f (r.2.2.2 * U)} where
  closed := by
    refine h.closed.inter ?_
    have : {f : M → ℝ | ∀ r ∈ R, ∀ U, r.1 * f (r.2.1 * U) ≤ r.2.2.1 * f (r.2.2.2 * U)} =
        ⋂ r ∈ R, ⋂ U, {f | r.1 * f (r.2.1 * U) ≤ r.2.2.1 * f (r.2.2.2 * U)} := by
      ext f; simp
    show IsClosed {f : M → ℝ | ∀ r ∈ R, ∀ U, r.1 * f (r.2.1 * U) ≤ r.2.2.1 * f (r.2.2.2 * U)}
    rw [this]
    exact isClosed_biInter fun r _ => isClosed_iInter fun U =>
      isClosed_le ((continuous_apply _).const_mul _) ((continuous_apply _).const_mul _)
  add f hf g hg := ⟨h.add f hf.1 g hg.1, fun r hr U => by
    have := hf.2 r hr U; have := hg.2 r hr U; simp only [Pi.add_apply]; linarith⟩
  smul f hf a ha := ⟨h.smul f hf.1 a ha, fun r hr U => by
    have := mul_le_mul_of_nonneg_left (hf.2 r hr U) ha
    simp only [Pi.smul_apply, smul_eq_mul]; linarith⟩
  tr f hf S := ⟨h.tr f hf.1 S, fun r hr U => by
    show _ * f _ ≤ _ * f _
    rw [h.comm f hf.1 S, h.comm f hf.1 S]; exact hf.2 r hr _⟩
  comm f hf := h.comm f hf.1
  one f hf := h.one f hf.1
  bdd f hf := h.bdd f hf.1

theorem FCone.sum_mem (h : FCone c C) (p : ℕ → M → ℝ) (hp : ∀ n, p n ∈ C) (N : ℕ) :
    ∑ n ∈ range N, p n ∈ C := by
  induction N with
  | zero => simpa using h.smul _ (hp 0) 0 le_rfl
  | succ N ih => rw [sum_range_succ]; exact h.add _ ih _ (hp N)

/-- **Approximate constraints have exact solutions.** -/
theorem FCone.limit (h : FCone c C) (R : Set (ℝ × M × ℝ × M)) (e : ℝ × M × ℝ × M → ℝ)
    (H : ∀ ε > 0, ∃ f ∈ C, 0 < f 1 ∧ ∀ r ∈ R, r.1 * f r.2.1 ≤ r.2.2.1 * f r.2.2.2 + ε * e r * f 1) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ r ∈ R, r.1 * f r.2.1 ≤ r.2.2.1 * f r.2.2.2 := by
  choose p hp h1 hR using fun n : ℕ => H (1 / ((n : ℝ) + 1)) (by positivity)
  set q : ℕ → M → ℝ := fun n => (p n 1)⁻¹ • p n
  have hq : ∀ n, q n ∈ {f ∈ C | f 1 = 1} := fun n =>
    ⟨h.smul _ (hp n) _ (inv_pos.2 (h1 n)).le, by simp [q, (h1 n).ne']⟩
  set F : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨f, hf, hl⟩ := h.compact.ultrafilter_le_nhds (F.map q) (by
    simp only [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
    exact univ_mem' hq)
  refine ⟨f, hf.1, hf.2, fun r hr => ?_⟩
  have ht : ∀ U, Tendsto (fun n => q n U) F (𝓝 (f U)) := fun U =>
    ((continuous_apply U).tendsto f).comp hl
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) F (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have := le_of_tendsto_of_tendsto' ((ht r.2.1).const_mul r.1)
    (((ht r.2.2.2).const_mul r.2.2.1).add (h0.mul_const (e r))) fun n => by
      have := mul_le_mul_of_nonneg_left (hR n r hr) (inv_pos.2 (h1 n)).le
      have e1 : (p n 1)⁻¹ * p n 1 = 1 := inv_mul_cancel₀ (h1 n).ne'
      simp only [q, Pi.smul_apply, smul_eq_mul]
      linear_combination this + (1 / ((n : ℝ) + 1) * e r) * e1
  simpa using this


/-- **Dichotomy** for one translation `S` and one level `l`. -/
theorem FCone.dich (h : FCone c C) (S : M) {l : ℝ} (hl : 0 < l) {f : M → ℝ} (hf : f ∈ C) (h1 : f 1 = 1) :
    ∃ g ∈ C, g 1 = 1 ∧ ((∀ U, l * g U ≤ g (S * U)) ∨ ∀ U, g (S * U) ≤ l * g U) := by
  -- iterates `p n = l^{-n} f(S^n ·)`
  set p : ℕ → M → ℝ := fun n => Nat.rec f (fun _ g => l⁻¹ • fun U => g (S * U)) n with hpdef
  have hp : ∀ n, p n ∈ C := fun n => by
    induction n with
    | zero => exact hf
    | succ n ih => exact h.smul _ (h.tr _ ih S) _ (inv_pos.2 hl).le
  have hstep : ∀ n U, l * p (n + 1) U = p n (S * U) := fun n U => by
    show l * (l⁻¹ * p n (S * U)) = _
    field_simp
  set P : ℕ → M → ℝ := fun N => ∑ n ∈ range N, p n
  have hPC : ∀ N, P N ∈ C := fun N => h.sum_mem p hp N
  have hPapp : ∀ N U, P N U = ∑ n ∈ range N, p n U := fun N U => by simp [P, Finset.sum_apply]
  have key : ∀ N U, P N (S * U) = l * P N U + l * p N U - l * f U := fun N U => by
    induction N with
    | zero => simp [hPapp, p]
    | succ N ih =>
      rw [hPapp, sum_range_succ, ← hPapp, ih, hPapp (N + 1), sum_range_succ, ← hPapp, ← hstep N U]
      ring
  have hc : ∀ U, 0 ≤ c U := fun U => by have := h.bdd f hf U; rw [h1] at this; linarith
  have hfU : ∀ U, f U ≤ c U := fun U => by have := (h.bdd f hf U).2; rwa [h1, mul_one] at this
  have hP1 : ∀ N, 1 ≤ P (N + 1) 1 := fun N => by
    rw [hPapp, sum_range_succ']
    have : 0 ≤ ∑ n ∈ range N, p (n + 1) 1 := sum_nonneg fun n _ => (h.bdd (p (n + 1)) (hp (n + 1)) 1).1
    have e : p 0 1 = 1 := h1
    linarith
  by_cases hsmall : ∀ ε > 0, ∃ N, p (N + 1) 1 ≤ ε
  · obtain ⟨g, hg, g1, hR⟩ := h.limit {r | ∃ U, r = (1, S * U, l, U)} (fun r => l * c r.2.2.2)
      fun ε hε => by
        obtain ⟨N, hN⟩ := hsmall ε hε
        refine ⟨P (N + 1), hPC _, by linarith [hP1 N], ?_⟩
        rintro _ ⟨U, rfl⟩
        simp only [key, one_mul]
        have a1 : l * p (N + 1) U ≤ l * (c U * ε) := mul_le_mul_of_nonneg_left
          ((h.bdd (p (N + 1)) (hp (N + 1)) U).2.trans (mul_le_mul_of_nonneg_left hN (hc U))) hl.le
        have a2 : 0 ≤ l * f U := mul_nonneg hl.le (h.bdd f hf U).1
        have a3 : ε * (l * c U) * 1 ≤ ε * (l * c U) * P (N + 1) 1 :=
          mul_le_mul_of_nonneg_left (hP1 N) (mul_nonneg hε.le (mul_nonneg hl.le (hc U)))
        nlinarith
    exact ⟨g, hg, g1, Or.inr fun U => by simpa using hR _ ⟨U, rfl⟩⟩
  · push Not at hsmall
    obtain ⟨η, hη, hb⟩ := hsmall
    have hlin : ∀ N : ℕ, N * η ≤ P (N + 1) 1 := fun N => by
      induction N with
      | zero => simpa using zero_le_one.trans (hP1 0)
      | succ N ih =>
        rw [hPapp, sum_range_succ, ← hPapp]
        push_cast; linarith [hb N]
    obtain ⟨g, hg, g1, hR⟩ := h.limit {r | ∃ U, r = (l, U, 1, S * U)} (fun r => l * c r.2.1)
      fun ε hε => by
        obtain ⟨N, hN⟩ := exists_nat_ge (1 / (ε * η))
        rw [div_le_iff₀ (by positivity)] at hN
        refine ⟨P (N + 1), hPC _, by linarith [hP1 N], ?_⟩
        rintro _ ⟨U, rfl⟩
        simp only [key, one_mul]
        have a1 : 0 ≤ l * p (N + 1) U := mul_nonneg hl.le (h.bdd (p (N + 1)) (hp (N + 1)) U).1
        have a2 : l * f U ≤ l * c U := mul_le_mul_of_nonneg_left (hfU U) hl.le
        have a3 : l * c U * 1 ≤ l * c U * (ε * (N * η)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hl.le (hc U))
        have a4 : ε * (l * c U) * (N * η) ≤ ε * (l * c U) * P (N + 1) 1 :=
          mul_le_mul_of_nonneg_left (hlin N) (mul_nonneg hε.le (mul_nonneg hl.le (hc U)))
        nlinarith
    exact ⟨g, hg, g1, Or.inl fun U => by simpa using hR _ ⟨U, rfl⟩⟩


theorem FCone.one_mul (h : FCone c C) {g : M → ℝ} (hg : g ∈ C) (U : M) : g (1 * U) = g U := by
  have e1 := h.one _ (h.tr g hg 1) U
  have e2 := h.comm g hg 1 U 1
  have e3 := h.one _ (h.tr g hg U) 1
  have e4 := h.one g hg U
  rw [← e1, e2, e3, e4]

/-- **A multiplicative normalised member.** -/
theorem FCone.mult (h : FCone c C) {f : M → ℝ} (hf : f ∈ C) (h1 : f 1 = 1) :
    ∃ g ∈ C, g 1 = 1 ∧ ∀ S U, g (S * U) = g S * g U := by
  classical
  set t : M × {l : ℝ // 0 < l} → Set (M → ℝ) := fun i =>
    {g | ∀ U, i.2.1 * g U ≤ g (i.1 * U)} ∪ {g | ∀ U, g (i.1 * U) ≤ i.2.1 * g U}
  have fip : ∀ (u : Finset (M × {l : ℝ // 0 < l})) (C' : Set (M → ℝ)), FCone c C' →
      ∀ f ∈ C', f 1 = 1 → ∃ g ∈ C', g 1 = 1 ∧ ∀ i ∈ u, g ∈ t i := by
    intro u
    induction u using Finset.induction_on with
    | empty => exact fun C' _ f hf h1 => ⟨f, hf, h1, by simp⟩
    | insert i u _ ih =>
      intro C' h' f hf h1
      obtain ⟨g, hg, g1, H | H⟩ := h'.dich i.1 i.2.2 hf h1
      · obtain ⟨g', hg', g1', H'⟩ := ih _ (h'.restrict {(i.2.1, 1, 1, i.1)}) g
          ⟨hg, by simpa [h'.one_mul hg] using H⟩ g1
        refine ⟨g', hg'.1, g1', forall_mem_insert _ _ _ |>.2 ⟨Or.inl fun U => ?_, H'⟩⟩
        simpa [h'.one_mul hg'.1] using hg'.2 _ rfl U
      · obtain ⟨g', hg', g1', H'⟩ := ih _ (h'.restrict {(1, i.1, i.2.1, 1)}) g
          ⟨hg, by simpa [h'.one_mul hg] using H⟩ g1
        refine ⟨g', hg'.1, g1', forall_mem_insert _ _ _ |>.2 ⟨Or.inr fun U => ?_, H'⟩⟩
        simpa [h'.one_mul hg'.1] using hg'.2 _ rfl U
  have tclosed : ∀ i, IsClosed (t i) := fun i => by
    have e1 : {g : M → ℝ | ∀ U, i.2.1 * g U ≤ g (i.1 * U)} = ⋂ U, {g | i.2.1 * g U ≤ g (i.1 * U)} := by
      ext; simp
    have e2 : {g : M → ℝ | ∀ U, g (i.1 * U) ≤ i.2.1 * g U} = ⋂ U, {g | g (i.1 * U) ≤ i.2.1 * g U} := by
      ext; simp
    simp only [t, e1, e2]
    exact (isClosed_iInter fun U => isClosed_le (by fun_prop) (by fun_prop)).union
      (isClosed_iInter fun U => isClosed_le (by fun_prop) (by fun_prop))
  obtain ⟨g, ⟨hg, g1⟩, H⟩ := h.compact.inter_iInter_nonempty t tclosed fun u => by
    obtain ⟨g, hg, g1, H⟩ := fip u C h f hf h1
    exact ⟨g, ⟨hg, g1⟩, by simpa using H⟩
  rw [Set.mem_iInter] at H
  refine ⟨g, hg, g1, fun S U => ?_⟩
  have hU := (h.bdd g hg U).1
  have hSU := (h.bdd g hg (S * U)).1
  have hS1 : g (S * 1) = g S := h.one g hg S
  -- upper bound
  have up : ∀ δ > 0, g (S * U) ≤ (g S + δ) * g U := fun δ hδ => by
    have hl : 0 < g S + δ := by linarith [(h.bdd g hg S).1]
    rcases H (S, ⟨g S + δ, hl⟩) with H' | H'
    · have := H' 1; simp only [g1, hS1] at this; linarith
    · exact H' U
  have lo : ∀ δ > 0, (g S - δ) * g U ≤ g (S * U) := fun δ hδ => by
    by_cases hl : 0 < g S - δ
    · rcases H (S, ⟨g S - δ, hl⟩) with H' | H'
      · exact H' U
      · have := H' 1; simp only [g1, hS1] at this; linarith
    · nlinarith
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have := up (ε / (g U + 1)) (by positivity)
    have : ε / (g U + 1) * g U ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    nlinarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have := lo (ε / (g U + 1)) (by positivity)
    have : ε / (g U + 1) * g U ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    nlinarith


/-- **Averaging**: a sequence with `l·p_{m+1}(T·W) ≤ p_m(S·W)` and `p_{m+1}(1) ≥ 1` has a normalised limit point
with `l·f(T·W) ≤ f(S·W)`. -/
theorem FCone.average (h : FCone c C) (S T : M) {l : ℝ} (hl : 0 ≤ l) (p : ℕ → M → ℝ) (hp : ∀ m, p m ∈ C)
    (h1 : ∀ m, 1 ≤ p (m + 1) 1) (step : ∀ m W, l * p (m + 1) (T * W) ≤ p m (S * W)) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ W, l * f (T * W) ≤ f (S * W) := by
  have nn : ∀ m W, 0 ≤ p m W := fun m W => (h.bdd _ (hp m) W).1
  set B : ℕ → M → ℝ := fun N => ∑ m ∈ range (N + 1), p m
  have hBapp : ∀ N W, B N W = ∑ m ∈ range (N + 1), p m W := fun N W => by simp [B, Finset.sum_apply]
  obtain ⟨f, hf, f1, hR⟩ := h.limit {r | ∃ W, r = (l, T * W, 1, S * W)} (fun r => l * p 0 r.2.1)
    fun ε hε => by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hB : (N : ℝ) ≤ B N 1 := by
        rw [hBapp, sum_range_succ']
        have := sum_le_sum fun m (_ : m ∈ range N) => h1 m
        simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
        linarith [nn 0 1]
      refine ⟨B N, h.sum_mem p hp (N + 1), lt_of_lt_of_le (lt_trans (by positivity) hN) hB, ?_⟩
      rintro _ ⟨W, rfl⟩
      have hs := sum_le_sum fun m (_ : m ∈ range N) => step m W
      have hεB : 1 ≤ ε * B N 1 := by
        rw [div_lt_iff₀ hε] at hN; nlinarith
      have h2 := mul_le_mul_of_nonneg_left hεB (mul_nonneg hl (nn 0 (T * W)))
      simp only [hBapp]
      rw [hBapp] at h2
      rw [sum_range_succ', sum_range_succ, mul_add, mul_sum]
      have := nn N (S * W)
      linarith
  exact ⟨f, hf, f1, fun W => by simpa using hR _ ⟨W, rfl⟩⟩

end OwnAbc.Step9.Dual
