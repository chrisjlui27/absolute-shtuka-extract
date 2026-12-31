import OwnAbc.S09RerTrunc
import OwnAbc.S09RerShift

/-!
# Step 9, rerouting part 12: the good terms are restrictions of the wire network

Status: **ours** (Mathlib + release *definitions*). Memo §11 ("Wiring").

Coarse points sit at integer positions `ypos` in the plane. The wire on a coarse edge `e` gets
`Lw e = ⌈u / |e|⌉` bits, so that it costs about `u` in a flat and carries `r` bits read across `e` with
`r |e| / u` copies.

`good_restr`: a grid contraction of key networks (one key per cell) is an integer restriction of `n β` copies of the
wire network, once the total side bits, divided by `u h`, plus `8 g k` for the wire ends, plus the number of edges,
is at most `n β`. The shift is chosen by `sum_split_le`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace OwnAbc.Step9.Rer
open Finset ArithmeticProofFramework OwnAbc.Step9.Dual

variable {κ : ℕ}

/-- Coarse positions. -/
def ypos (κ : ℕ) (p : Lam κ) : EuclideanSpace ℝ (Fin 2) := !₂[((p.1 : ℕ) : ℝ), ((p.2 : ℕ) : ℝ)]

theorem dist_ypos (p q : Lam κ) : dist (ypos κ p) (ypos κ q) =
    Real.sqrt ((((p.1 : ℕ) : ℝ) - (q.1 : ℕ)) ^ 2 + (((p.2 : ℕ) : ℝ) - (q.2 : ℕ)) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [ypos, Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem dist_ypos_le (p q : Lam κ) : dist (ypos κ p) (ypos κ q) ≤
    |((p.1 : ℕ) : ℝ) - ((q.1 : ℕ) : ℝ)| + |((p.2 : ℕ) : ℝ) - ((q.2 : ℕ) : ℝ)| := by
  rw [dist_ypos, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  set a : ℝ := ((p.1 : ℕ) : ℝ) - (q.1 : ℕ)
  set b : ℝ := ((p.2 : ℕ) : ℝ) - (q.2 : ℕ)
  nlinarith [abs_nonneg a, abs_nonneg b, sq_abs a, sq_abs b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]

theorem one_le_dist {p q : Lam κ} (h : p ≠ q) : 1 ≤ dist (ypos κ p) (ypos κ q) := by
  rw [dist_ypos, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
  apply Real.sqrt_le_sqrt
  have key : ∀ (x y : ℕ), x ≠ y → (1 : ℝ) ≤ ((x : ℝ) - y) ^ 2 := by
    intro x y hxy
    have h1 : (1 : ℤ) ≤ |(x : ℤ) - y| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hxy))
    have h2 : (1 : ℝ) ≤ |((x : ℤ) - y : ℝ)| := by exact_mod_cast h1
    push_cast at h2
    nlinarith [sq_abs ((x : ℝ) - y), abs_nonneg ((x : ℝ) - y)]
  by_cases h1 : (p.1 : ℕ) = q.1
  · have h2 : (p.2 : ℕ) ≠ q.2 := fun h2 => h (Prod.ext (Fin.ext h1) (Fin.ext h2))
    nlinarith [key _ _ h2, sq_nonneg (((p.1 : ℕ) : ℝ) - (q.1 : ℕ))]
  · nlinarith [key _ _ h1, sq_nonneg (((p.2 : ℕ) : ℝ) - (q.2 : ℕ))]

/-- Bits of the wire on a coarse edge. -/
def Lw (κ u : ℕ) (e : Ed (Lam κ)) : ℕ := ⌈(u : ℝ) / dist (ypos κ e.1.1) (ypos κ e.1.2)⌉₊

theorem Lw_pos {u : ℕ} (hu : 0 < u) (e : Ed (Lam κ)) : 0 < Lw κ u e :=
  Nat.ceil_pos.2 (div_pos (by exact_mod_cast hu) (lt_of_lt_of_le one_pos (one_le_dist e.2)))

theorem Lw_le (u : ℕ) (e : Ed (Lam κ)) : Lw κ u e ≤ u :=
  Nat.ceil_le.2 (div_le_self (Nat.cast_nonneg _) (one_le_dist e.2))

theorem Lw_div {u : ℕ} (hu : 0 < u) (a : ℕ) (e : Ed (Lam κ)) :
    ((a / Lw κ u e : ℕ) : ℝ) ≤ a * dist (ypos κ e.1.1) (ypos κ e.1.2) / u := by
  have hd : 0 < dist (ypos κ e.1.1) (ypos κ e.1.2) := lt_of_lt_of_le one_pos (one_le_dist e.2)
  have hL : (u : ℝ) / dist (ypos κ e.1.1) (ypos κ e.1.2) ≤ Lw κ u e := Nat.le_ceil _
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hL0 : (0 : ℝ) < u / dist (ypos κ e.1.1) (ypos κ e.1.2) := div_pos hu' hd
  calc ((a / Lw κ u e : ℕ) : ℝ) ≤ (a : ℝ) / Lw κ u e := Nat.cast_div_le
    _ ≤ (a : ℝ) / (u / dist (ypos κ e.1.1) (ypos κ e.1.2)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hL0 hL
    _ = a * dist (ypos κ e.1.1) (ypos κ e.1.2) / u := by field_simp

/-- One ordered pair, summed over the edges. -/
theorem sum_ed_single {Λ : Type} [Fintype Λ] [DecidableEq Λ] (P : Λ × Λ) (w : Ed Λ → ℝ) :
    ∑ e : Ed Λ, (if P = e.1 then w e else 0) = if h : P.1 ≠ P.2 then w ⟨P, h⟩ else 0 := by
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨P, h⟩]
    · simp
    · intro e he
      rw [if_neg]
      intro hPe; exact he (Subtype.ext hPe.symm)
  · refine Finset.sum_eq_zero fun e _ => if_neg fun hPe : P = e.1 => h (by rw [hPe]; exact e.2)

section Good
variable {h k u n : ℕ}

/-- Sides: the split sides, weighted by length. -/
theorem side_len_le (hh : 0 < h) (s : Fin h) (nb : Fin (κ * h) × Fin (κ * h) → Fin 4 → ℕ) :
    ∑ e : Ed (Lam κ), (sideCnt (rnd κ h s) nb e : ℝ) * dist (ypos κ e.1.1) (ypos κ e.1.2) ≤
      ∑ c, ∑ i : Fin 4, ((if rnd κ h s (legs c i) ≠ rnd κ h s (legs c (i + 1)) then nb c i else 0 : ℕ) : ℝ) := by
  unfold sideCnt
  simp only [Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_le_sum fun c _ => ?_
  rw [Finset.sum_comm]
  refine sum_le_sum fun i _ => ?_
  have : ∀ e : Ed (Lam κ), ((if (rnd κ h s (legs c i), rnd κ h s (legs c (i + 1))) = e.1 then nb c i else 0 : ℕ) : ℝ) *
      dist (ypos κ e.1.1) (ypos κ e.1.2) = if (rnd κ h s (legs c i), rnd κ h s (legs c (i + 1))) = e.1 then
        (nb c i : ℝ) * dist (ypos κ e.1.1) (ypos κ e.1.2) else 0 := fun e => by split_ifs <;> simp
  simp only [this]
  rw [sum_ed_single]
  dsimp only
  by_cases hP : rnd κ h s (legs c i) ≠ rnd κ h s (legs c (i + 1))
  · rw [dif_pos hP, if_pos hP]
    have hd := dist_ypos_le (κ := κ) (rnd κ h s (legs c i)) (rnd κ h s (legs c (i + 1)))
    have hsc := split_coord (κ := κ) hh s (side_step c i)
    have hsc' : |(((rnd κ h s (legs c i)).1 : ℕ) : ℝ) - (((rnd κ h s (legs c (i + 1))).1 : ℕ) : ℝ)| +
        |(((rnd κ h s (legs c i)).2 : ℕ) : ℝ) - (((rnd κ h s (legs c (i + 1))).2 : ℕ) : ℝ)| ≤ 1 := by
      exact_mod_cast hsc
    calc (nb c i : ℝ) * dist (ypos κ (rnd κ h s (legs c i))) (ypos κ (rnd κ h s (legs c (i + 1))))
        ≤ (nb c i : ℝ) * 1 := mul_le_mul_of_nonneg_left (hd.trans hsc') (Nat.cast_nonneg _)
      _ = nb c i := mul_one _
  · rw [dif_neg hP, if_neg hP]; simp

/-- Wire ends, weighted by length. -/
theorem end_len_le (hh : 0 < h) (s : Fin h) :
    ∑ e : Ed (Lam κ), (endCnt (rnd κ h s) (cpl hh) k u e : ℝ) * dist (ypos κ e.1.1) (ypos κ e.1.2) ≤
      8 * ((κ * h : ℕ) : ℝ) * k * u := by
  unfold endCnt
  simp only [Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ qb : (Bool × Fin (κ * h)) × Bool, ∑ e : Ed (Lam κ),
        ((if (rnd κ h s (endPt qb.1 qb.2), cpl hh qb.2 qb.1) = e.1 then k * u else 0 : ℕ) : ℝ) *
          dist (ypos κ e.1.1) (ypos κ e.1.2)
      ≤ ∑ _qb : (Bool × Fin (κ * h)) × Bool, (k * u * 2 : ℝ) := by
        refine sum_le_sum fun qb _ => ?_
        have : ∀ e : Ed (Lam κ), ((if (rnd κ h s (endPt qb.1 qb.2), cpl hh qb.2 qb.1) = e.1 then k * u else 0 : ℕ) : ℝ) *
            dist (ypos κ e.1.1) (ypos κ e.1.2) = if (rnd κ h s (endPt qb.1 qb.2), cpl hh qb.2 qb.1) = e.1 then
              ((k * u : ℕ) : ℝ) * dist (ypos κ e.1.1) (ypos κ e.1.2) else 0 := fun e => by split_ifs <;> simp
        simp only [this]
        rw [sum_ed_single]
        split_ifs
        · have hd := dist_ypos_le (κ := κ) (rnd κ h s (endPt qb.1 qb.2)) (cpl hh qb.2 qb.1)
          obtain ⟨h1, h2⟩ := end_coord (κ := κ) hh s qb.1 qb.2
          have h1' : |(((rnd κ h s (endPt qb.1 qb.2)).1 : ℕ) : ℝ) - (((cpl hh qb.2 qb.1).1 : ℕ) : ℝ)| ≤ 1 := by
            exact_mod_cast h1
          have h2' : |(((rnd κ h s (endPt qb.1 qb.2)).2 : ℕ) : ℝ) - (((cpl hh qb.2 qb.1).2 : ℕ) : ℝ)| ≤ 1 := by
            exact_mod_cast h2
          push_cast
          have : dist (ypos κ (rnd κ h s (endPt qb.1 qb.2))) (ypos κ (cpl hh qb.2 qb.1)) ≤ 2 := by linarith
          have hku : (0 : ℝ) ≤ k * u := by positivity
          nlinarith
        · positivity
    _ = 8 * ((κ * h : ℕ) : ℝ) * k * u := by
        simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- **Good terms are restrictions of the wire network.** -/
theorem good_restr (hκ : 1 ≤ κ) (d : RData u) (hu : 0 < u) (hh : 0 < h) {lam : ℕ}
    (hlam : (d.J + 2) ^ k ≤ 2 ^ lam) (H : ℝ) (hH1 : 1 ≤ H) (h2 : ∀ x, |(d.nL2 x : ℝ)| ≤ H)
    (h1' : ∀ x, |(d.nL1 x : ℝ)| ≤ H) (hco : ∀ j, (d.co j : ℝ) ≤ H)
    (Kv : Fin (κ * h) × Fin (κ * h) → ℕ × ℕ × (Fin 4 → ℕ)) (β : ℕ)
    (hcost : (∑ c, ∑ i : Fin 4, (((Kv c).2.2 i + lam : ℕ) : ℝ)) / (u * h) + 8 * ((κ * h : ℕ) : ℝ) * k +
      Fintype.card (Ed (Lam κ)) ≤ n * β) :
    ∃ A : ∀ _ : Lam κ, (Fin n → CW κ → (Fin u → Bool)) → (Fin n × Fin β → Ed (Lam κ) × (Fin u → Bool)) → ℤ,
      (∀ p a z, (|A p a z| : ℝ) ≤ 2 ^ Fintype.card (PVar (κ * h) k u fun c i => (Kv c).2.2 i + lam) *
        (H ^ k) ^ ((κ * h) * (κ * h) * 4)) ∧
      ∀ x, ((GC (fun c => d.cellSum (k := k) (Kv c)) (bdE (k := k) hh x false) (bdE (k := k) hh x true) : ℤ) : ℝ) =
        appR A (powN (Cp := Fin n × Fin β) (Lw κ u)) x := by
  classical
  set nb : Fin (κ * h) × Fin (κ * h) → Fin 4 → ℕ := fun c i => (Kv c).2.2 i + lam with hnb
  have enc : ∀ c, {ω : Fin k → Fin (d.J + 2) // d.key ω = Kv c} ↪ (Fin lam → Bool) :=
    fun c => (d.exists_enc (Kv c) hlam).some
  let net : ∀ c, CycM (Fin k → Fin (2 ^ u)) (nb c) := fun c => d.cellC (Kv c) (enc c)
  have hval : (fun c => d.cellSum (Kv c)) = fun c => (net c).val := by
    funext c w; exact (d.val_cellC (Kv c) (enc c) w).symm
  let bdV : Bool → Bool × Fin (κ * h) → (Fin n → CW κ → (Fin u → Bool)) → (Fin k → Fin (2 ^ u)) :=
    fun b q a t => if hm : (q.2 : ℕ) % h * k + t < n then bitsE u (a ⟨_, hm⟩ (cwOf hh q)) else ⟨0, by positivity⟩
  obtain ⟨s, hs⟩ := sum_split_le (κ := κ) hh nb
  have hplace : ∀ x, GC (fun c => d.cellSum (k := k) (Kv c)) (bdE (k := k) hh x false) (bdE (k := k) hh x true) =
      contr (pplace (rnd κ h s) (cpl hh)) (pf net bdV) x := by
    intro x; rw [hval]; exact GC_place net bdV (rnd κ h s) (cpl hh) x
  have : Nonempty (Lam κ) := ⟨(0, 0)⟩
  have : Nonempty (Ed (Lam κ)) :=
    ⟨⟨((0, 0), (⟨1, by omega⟩, 0)), fun h0 => by
      have := congrArg (fun p : Lam κ => (p.1 : ℕ)) h0; simp at this⟩⟩
  -- the factor bounds
  let Mf : PFac (κ * h) → ℝ := Sum.elim (fun _ => 1) (fun _ => H ^ k)
  have hHk : 1 ≤ H ^ k := one_le_pow₀ hH1
  have hMf1 : ∀ j, 1 ≤ Mf j := by
    rintro (_ | _)
    · exact le_rfl
    · exact hHk
  have hbd : ∀ c, (net c).Bd (H ^ k) := fun c => d.cellC_bd (Kv c) (enc c) H hH1 h2 h1' hco
  have hMf : ∀ j a v, |(pf net bdV j a v : ℝ)| ≤ Mf j := by
    rintro (⟨q, b⟩ | ⟨c, l⟩) a v
    · show |((if ptv v (endPt q b) = bdV b q a then 1 else 0 : ℤ) : ℝ)| ≤ 1
      split_ifs <;> simp
    · show |((legval (net c) (ptv v (legs c l)) (sdv v c) l : ℤ) : ℝ)| ≤ H ^ k
      obtain ⟨b0, b1, b2, b3⟩ := hbd c
      fin_cases l
      · exact b0 _ _ _
      · exact b1 _ _ _
      · exact b2 _ _ _
      · exact b3 _ _ _
  -- the copies
  have hcp : ∑ e, (Fintype.card {b : Step9.Rer.Bd (phome (k := k) (u := u) (nb := nb) (rnd κ h s))
      (pplace (rnd κ h s) (cpl hh)) preads // bEdge b = e} / Lw κ u e + 1) ≤ Fintype.card (Fin n × Fin β) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hle : ∀ e, Fintype.card {b : Step9.Rer.Bd (phome (k := k) (u := u) (nb := nb) (rnd κ h s))
        (pplace (rnd κ h s) (cpl hh)) preads // bEdge b = e} / Lw κ u e ≤
        (sideCnt (rnd κ h s) nb e + endCnt (rnd κ h s) (cpl hh) k u e) / Lw κ u e :=
      fun e => Nat.div_le_div_right (card_bonds_le _ _ e)
    have hR : ((∑ e, ((sideCnt (rnd κ h s) nb e + endCnt (rnd κ h s) (cpl hh) k u e) / Lw κ u e + 1) : ℕ) : ℝ) ≤
        n * β := by
      push_cast
      have hu' : (0 : ℝ) < u := by exact_mod_cast hu
      have hh' : (0 : ℝ) < h := by exact_mod_cast hh
      calc ∑ e : Ed (Lam κ), ((((sideCnt (rnd κ h s) nb e + endCnt (rnd κ h s) (cpl hh) k u e) / Lw κ u e : ℕ) : ℝ) + 1)
          ≤ ∑ e : Ed (Lam κ), ((((sideCnt (rnd κ h s) nb e + endCnt (rnd κ h s) (cpl hh) k u e : ℕ) : ℝ) *
              dist (ypos κ e.1.1) (ypos κ e.1.2) / u) + 1) :=
            sum_le_sum fun e _ => by gcongr; exact Lw_div hu _ e
        _ = (∑ e : Ed (Lam κ), (sideCnt (rnd κ h s) nb e : ℝ) * dist (ypos κ e.1.1) (ypos κ e.1.2) +
              ∑ e : Ed (Lam κ), (endCnt (rnd κ h s) (cpl hh) k u e : ℝ) * dist (ypos κ e.1.1) (ypos κ e.1.2)) / u +
              Fintype.card (Ed (Lam κ)) := by
            rw [sum_add_distrib]
            conv_rhs => rw [← sum_add_distrib, sum_div]
            simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
            congr 1
            refine sum_congr rfl fun e _ => ?_
            push_cast; ring
        _ ≤ ((∑ c, ∑ i : Fin 4, (nb c i : ℝ)) / h + 8 * ((κ * h : ℕ) : ℝ) * k * u) / u +
              Fintype.card (Ed (Lam κ)) := by
            gcongr
            · refine (side_len_le hh s nb).trans ?_
              rw [le_div_iff₀ hh']
              have : ((h * ∑ c, ∑ i : Fin 4, (if rnd κ h s (legs c i) ≠ rnd κ h s (legs c (i + 1)) then nb c i else 0)
                  : ℕ) : ℝ) ≤ ((∑ c, ∑ i, nb c i : ℕ) : ℝ) := by exact_mod_cast hs
              push_cast at this
              simp only [Nat.cast_ite, Nat.cast_zero]
              linarith [mul_comm (h : ℝ) (∑ c, ∑ i : Fin 4,
                (if rnd κ h s (legs c i) ≠ rnd κ h s (legs c (i + 1)) then (nb c i : ℝ) else 0))]
            · exact end_len_le hh s
        _ = (∑ c, ∑ i : Fin 4, (nb c i : ℝ)) / (u * h) + 8 * ((κ * h : ℕ) : ℝ) * k +
              Fintype.card (Ed (Lam κ)) := by
            field_simp
        _ ≤ n * β := by simpa [nb] using hcost
    have h3 : ∑ e, (Fintype.card {b : Step9.Rer.Bd (phome (k := k) (u := u) (nb := nb) (rnd κ h s))
        (pplace (rnd κ h s) (cpl hh)) preads // bEdge b = e} / Lw κ u e + 1) ≤
        ∑ e, ((sideCnt (rnd κ h s) nb e + endCnt (rnd κ h s) (cpl hh) k u e) / Lw κ u e + 1) :=
      sum_le_sum fun e _ => Nat.add_le_add_right (hle e) 1
    have h4 : (∑ e, ((sideCnt (rnd κ h s) nb e + endCnt (rnd κ h s) (cpl hh) k u e) / Lw κ u e + 1) : ℕ) ≤ n * β := by
      exact_mod_cast hR
    exact h3.trans h4
  obtain ⟨A, hA, hAx⟩ := wire_restr' (Λ := Lam κ) (M := u) (Cp := Fin n × Fin β)
    (home := phome (k := k) (u := u) (nb := nb) (rnd κ h s)) (place := pplace (rnd κ h s) (cpl hh))
    (reads := preads) (pf net bdV) (pf_loc net bdV) Mf hMf1 hMf (Lw κ u) (Lw_pos hu) (Lw_le u) hcp
  refine ⟨A, fun p a z => (hA p a z).trans (le_of_eq ?_), fun x => by rw [hplace]; exact hAx x⟩
  congr 1
  rw [Fintype.prod_sum_type]
  simp only [Mf, Sum.elim_inl, Sum.elim_inr, prod_const_one, one_mul, prod_const, card_univ, Fintype.card_prod,
    Fintype.card_fin]

end Good

end OwnAbc.Step9.Rer
