import OwnAbc.S04Null

/-!
# Step 4: the null-space map

Status: **ours** (Mathlib + release *definitions*). §4.4–4.5 of `step4-math.md`.

* `comb_stage`: a product-rule element `x ∈ (span{U} ⊔ S ⊔ null j) · W_{1,k}` maps under `H_E ∘ Φ` into
  `(span{U'} ⊔ S' ⊔ null' j) · W'`, given the claim for `null j` (inner terms), the relation part (`H_ideal`) and the
  factor rule (`H_factor`).
-/

noncomputable section

namespace OwnAbc.Step4
open MvPolynomial WittVector Finset OwnAbc.WittTaylor OwnAbc.WittWeight OwnAbc.Encoding OwnAbc.Stage1
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic (submoduleInProof_15 null)

variable {p : ℕ} [hp : Fact p.Prime]

section
variable (K : Type) [Field K] [CharP K p]
  {ι ι' κ κ' φ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype φ]
  (n : ℕ) (hn : 0 < n) (emb : ι → ι') (tv : ι') (d : ι → ℕ) (w' : ι' → ℕ)

/-- **A product-rule element under `H_E ∘ Φ`.** -/
theorem comb_stage (k k' Dmax : ℕ) (ρ : κ → MvPolynomial ι ℤ) (D : κ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (Du : ℕ → φ → ℕ)
    (r' : κ' → WittVector p (idealMvPowerSeries K (fun _ : ι' => n))) (τ' : ι' → ℝ) (γ' : ℕ → ℝ)
    (x0 x1 : ℕ → φ → ι') (E : ℕ) (j : ℕ) {dmax δ' BN Bc : ℝ}
    (hwe : ∀ l, w' (emb l) = d l) (hwt : w' tv = 1) (hemb : ∀ l, emb l ≠ tv)
    (hd : ∀ l, (d l : ℝ) ≤ dmax) (hdmax : 0 ≤ dmax)
    (hD : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight d a ≤ D i) (hDmax : ∀ i, D i ≤ Dmax)
    (hDu : ∀ j f, ∀ a ∈ (u j f).support, Finsupp.weight d a ≤ Du j f)
    (hS : ∀ w : ℝ, 1 ≤ w → w ≤ k → ∀ G ∈ RM (p := p) K n (rHom (p := p) K n emb tv d D ρ) w,
      G ∈ submoduleInProof_15 p K n k' r')
    (hRg : ∀ f, grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K)
      (homogenize emb tv d (Du j f) (u j f) - X (x0 j f) * X (x1 j f))) ∈ submoduleInProof_15 p K n k' r')
    (hδ : ∀ f, ((homogenize emb tv d (Du j f) (u j f) - X (x0 j f) * X (x1 j f)).totalDegree : ℝ) ≤ δ')
    (hδ2 : 2 ≤ δ')
    (hF1 : ∀ f, (dmax + ((n - 1 : ℕ) : ℝ)) * k + g j f * Du j f ≤ E * ((p : ℝ) / (p : ℝ) ^ n))
    (hI1 : ((n - 1 : ℕ) : ℝ) * k + (dmax + ((n - 1 : ℕ) : ℝ)) * k + Dmax * k ≤ E * ((p : ℝ) / (p : ℝ) ^ n))
    (hBc1 : ∀ f, (g j f : ℝ) + n * k + E * ((p : ℝ) / (p : ℝ) ^ n) ≤ Bc)
    (hBc2 : ∀ f, (g j f : ℝ) * δ' + n * k + E * ((p : ℝ) / (p : ℝ) ^ n) ≤ Bc)
    (hBc3 : ((n - 1 : ℕ) : ℝ) * k + n * k + E * ((p : ℝ) / (p : ℝ) ^ n) ≤ Bc)
    (hBN : BN ≤ Bc) (f : φ)
    (IH : ∀ ν ∈ null p K n k (rOrig (p := p) K n ρ) τ γ
        (fun j f => grpOver p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) (u j f)) ^ g j f) j,
      ∀ c ∈ submoduleDep p (fun _ : ι => n) K 1 k,
      H (dw (p := p) n w') (t0 n hn tv) E (Φ (p := p) K n emb tv d (ν * c)) ∈
        null p K n k' r' τ' γ'
          (fun j f => grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K) (X (x0 j f))) ^ g j f) j *
        submoduleDep p (fun _ : ι' => n) K 1 BN)
    {x : idealMvPowerSeries K (fun _ : ι => n)}
    (hx : x ∈ (Submodule.span K {grpOver p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) (u j f)) ^ g j f}
      ⊔ submoduleInProof_15 p K n k (rOrig (p := p) K n ρ) ⊔
      null p K n k (rOrig (p := p) K n ρ) τ γ
        (fun j f => grpOver p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) (u j f)) ^ g j f) j) *
      submoduleDep p (fun _ : ι => n) K 1 k) :
    H (dw (p := p) n w') (t0 n hn tv) E (Φ (p := p) K n emb tv d x) ∈
      (Submodule.span K {grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K) (X (x0 j f))) ^ g j f}
        ⊔ submoduleInProof_15 p K n k' r' ⊔
        null p K n k' r' τ' γ'
          (fun j f => grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K) (X (x0 j f))) ^ g j f) j) *
        submoduleDep p (fun _ : ι' => n) K 1 Bc := by
  have hlam : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have hn1 : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  refine Submodule.mul_induction_on (C := fun x => H (dw (p := p) n w') (t0 n hn tv) E (Φ (p := p) K n emb tv d x) ∈ _)
    hx (fun m hm c hc => ?_) (fun x y hx hy => by rw [map_add, H_add]; exact add_mem hx hy)
  · have hc0 := hc
    rw [mem_submoduleDep_iff] at hc
    have hZ := Φ_dwc K n emb tv d w' hwe hwt hd hc (by positivity)
    have hZ1 := Φ_W1 K n hn emb tv d hc
    obtain ⟨y, hy, ν, hν, rfl⟩ := Submodule.mem_sup.1 hm
    obtain ⟨y1, hy1, s, hs, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy1
    rw [add_mul, add_mul, map_add, map_add, H_add, H_add]
    refine add_mem (add_mem ?_ ?_) ?_
    · -- the factor rule
      rw [smul_mul_assoc, map_smul, H_smul]
      refine Submodule.smul_mem _ a ?_
      rw [map_mul, map_pow]
      have hl1 : (p : ℝ) / (p : ℝ) ^ n * (p : ℝ) ^ (n - 1) = 1 := by
        have : (p : ℝ) ^ n = (p : ℝ) * (p : ℝ) ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
        rw [this]; have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
        field_simp
      have hWE : g j f * (Du j f * p ^ (n - 1)) ≤ E := by
        have h1 := hF1 f
        have h2 : (g j f : ℝ) * Du j f ≤ E * ((p : ℝ) / (p : ℝ) ^ n) := by nlinarith [mul_nonneg hdmax (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
        have h3 : ((g j f * (Du j f * p ^ (n - 1)) : ℕ) : ℝ) ≤ E := by
          push_cast
          have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ (n - 1))
          rw [mul_assoc (E : ℝ), hl1, mul_one] at this; linarith
        exact_mod_cast h3
      have hcast : (((E - g j f * (Du j f * p ^ (n - 1)) : ℕ) : ℝ)) * ((p : ℝ) / (p : ℝ) ^ n) =
          E * ((p : ℝ) / (p : ℝ) ^ n) - g j f * Du j f := by
        rw [Nat.cast_sub hWE]; push_cast
        rw [sub_mul, show (g j f : ℝ) * (Du j f * (p : ℝ) ^ (n - 1)) * ((p : ℝ) / (p : ℝ) ^ n) =
          g j f * Du j f * ((p : ℝ) / (p : ℝ) ^ n * (p : ℝ) ^ (n - 1)) by ring, hl1, mul_one]
      have hY := dw_le_of_mem K n w' ((polyFil _ K _).mono (by rw [hcast]; linarith [hF1 f]) hZ)
      have hfac := H_factor K n hn emb tv d w' hwe hwt (u j f) (Du j f) (hDu j f) hemb (x0 j f) (x1 j f) (g j f) hWE
        (Φ (p := p) K n emb tv d c) hY
      simp only at hfac
      rw [hfac]
      set H' := H (dw (p := p) n w') (t0 n hn tv) (E - g j f * (Du j f * p ^ (n - 1))) (Φ (p := p) K n emb tv d c)
      have hH' : H' ∈ polyF (wW p (fun _ : ι' => n) (fun _ => 1)) (n * k + E * ((p : ℝ) / (p : ℝ) ^ n) - g j f * Du j f) := by
        have := H_mem K n hn tv w' (fun _ => 1) (fun _ => zero_le_one) (E - g j f * (Du j f * p ^ (n - 1))) hZ1
        refine (polyFil _ K _).mono (le_of_eq ?_) this
        rw [one_mul, hcast]; ring
      have hgu : (0 : ℝ) ≤ g j f * Du j f := by positivity
      have hX0 := gr_X_mem K n hn (x0 j f)
      have hX1 := gr_X_mem K n hn (x1 j f)
      rw [← map_X (Int.castRingHom K)] at hX0 hX1
      refine add_mem ?_ ?_
      · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))) ?_
        rw [mem_submoduleDep_iff]
        refine (polyFil _ K _).mono ?_ ((polyFil _ K _).mul_mem ((polyFil _ K _).pow_mem hX1 (g j f)) hH')
        linarith [hBc1 f]
      · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_right (hRg f))) ?_
        rw [mem_submoduleDep_iff]
        set R := grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K)
          (homogenize emb tv d (Du j f) (u j f) - X (x0 j f) * X (x1 j f)))
        set A := grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K) (X (x0 j f))) *
          grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K) (X (x1 j f)))
        have hR : R ∈ polyF (wW p (fun _ : ι' => n) (fun _ => 1)) δ' :=
          (polyFil _ K _).mono (hδ f) (gr_mem_deg K n hn _)
        have hA : A ∈ polyF (wW p (fun _ : ι' => n) (fun _ => 1)) δ' :=
          (polyFil _ K _).mono (by linarith) ((polyFil _ K _).mul_mem hX0 hX1)
        have hRA : R + A ∈ polyF (wW p (fun _ : ι' => n) (fun _ => 1)) δ' := AddSubgroup.add_mem _ hR hA
        have hQ : ∑ i ∈ range (g j f), (R + A) ^ i * A ^ (g j f - 1 - i) ∈
            polyF (wW p (fun _ : ι' => n) (fun _ => 1)) (g j f * δ') := by
          refine (polyFil _ K _).sum_mem _ _ _ fun i hi => ?_
          rw [mem_range] at hi
          refine (polyFil _ K _).mono ?_ ((polyFil _ K _).mul_mem ((polyFil _ K _).pow_mem hRA i)
            ((polyFil _ K _).pow_mem hA (g j f - 1 - i)))
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          exact_mod_cast (show i + (g j f - 1 - i) ≤ g j f by omega)
        refine (polyFil _ K _).mono ?_ ((polyFil _ K _).mul_mem hQ hH')
        linarith [hBc2 f]
    · -- the relation part
      rw [map_mul]
      refine mem_mul_mono (le_sup_right.trans le_sup_left) le_rfl ?_
      refine H_ideal K n hn emb tv d D ρ w' (fun _ => 1) k Dmax hwe hwt (fun _ => zero_le_one) rfl hD hDmax hemb
        (submoduleInProof_15 p K n k' r') (submoduleDep p (fun _ : ι' => n) K 1 Bc) hS
        (fun N hN X hX hX1 => ?_) (by positivity) hI1 hs hZ hZ1
      rw [mem_submoduleDep_iff]
      refine (polyFil _ K _).mono ?_ (H_mem K n hn tv w' (fun _ => 1) (fun _ => zero_le_one) N hX1)
      have : (N : ℝ) ≤ E := by exact_mod_cast hN
      nlinarith [hBc3]
    · -- the inner null terms
      exact mem_mul_mono le_sup_right (W_mono hBN) (IH ν hν c hc0)

/-- **Dividing out the `t₀` padding with the Bezout gadget.** -/
theorem bezout_div (S' L : Submodule K (idealMvPowerSeries K (fun _ : ι' => n))) (x0 x2 x3 : ι') (g aE : ℕ)
    {Bc WT k' : ℝ} (hRb : grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K)
      (X x2 * X tv + X x3 * X x0 - 1)) ∈ S')
    {T : idealMvPowerSeries K (fun _ : ι' => n)}
    (hTE : X (t0 n hn tv) ^ (aE * p ^ (n - 1)) * T ∈
      (Submodule.span K {grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K) (X x0)) ^ g} ⊔ S' ⊔ L) *
        submoduleDep p (fun _ : ι' => n) K 1 Bc)
    (hT : T ∈ polyF (wW p (fun _ : ι' => n) (fun _ => 1)) WT)
    (hk1 : Bc + ((aE + g : ℕ) : ℝ) * 2 + aE ≤ k') (hk2 : (g : ℝ) + ((aE + g : ℕ) : ℝ) * 2 + WT ≤ k') :
    T ∈ (Submodule.span K {grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K) (X x0)) ^ g} ⊔ S' ⊔ L) *
        submoduleDep p (fun _ : ι' => n) K 1 k' := by
  set gr := fun P : MvPolynomial ι' ℤ => grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K) P)
    with hgr
  have hX : ∀ l, gr (X l) ∈ polyF (wW p (fun _ : ι' => n) (fun _ => 1)) 1 := fun l => by
    have := gr_X_mem K n hn l; rw [← map_X (Int.castRingHom K)] at this; exact this
  set A := gr (X x2) * gr (X tv)
  set B := gr (X x3) * gr (X x0)
  set R := gr (X x2 * X tv + X x3 * X x0 - 1)
  have hA : A ∈ polyF (wW p (fun _ : ι' => n) (fun _ => 1)) 2 := by
    have := (polyFil _ K _).mul_mem (hX x2) (hX tv); norm_num at this; exact this
  have hB : B ∈ polyF (wW p (fun _ : ι' => n) (fun _ => 1)) 2 := by
    have := (polyFil _ K _).mul_mem (hX x3) (hX x0); norm_num at this; exact this
  have hAB : A + B = 1 + R := by
    simp only [A, B, R, hgr, map_sub, map_add, map_mul, map_one]; ring
  have hR : R ∈ polyF (wW p (fun _ : ι' => n) (fun _ => 1)) 2 := by
    rw [show R = A + B - 1 by rw [hAB]; ring]
    exact AddSubgroup.sub_mem _ (AddSubgroup.add_mem _ hA hB) ((polyFil _ K _).mono (by norm_num) (polyFil _ K _).one_mem)
  obtain ⟨α, β, Q, hα, hβ, hQ, h1⟩ := bezout_split_mem (polyFil _ K (wW p (fun _ : ι' => n) (fun _ => 1)))
    (by norm_num) hA hB hR hAB aE g
  have hT' : T = (α * gr (X x2) ^ aE) * (X (t0 n hn tv) ^ (aE * p ^ (n - 1)) * T) +
      gr (X x0) ^ g * (gr (X x3) ^ g * β * T) - R * (Q * T) := by
    have htv : gr (X tv) = X (t0 n hn tv) ^ p ^ (n - 1) := by
      simp only [hgr, map_X]; exact gr_X K n hn tv
    conv_lhs => rw [← one_mul T, h1]
    simp only [A, B, mul_pow, htv, ← pow_mul]
    ring
  rw [hT']
  have hW : ∀ {a b : ℝ} {x : idealMvPowerSeries K (fun _ : ι' => n)}, x ∈ polyF (wW p (fun _ : ι' => n) (fun _ => 1)) a →
      a ≤ b → x ∈ submoduleDep p (fun _ : ι' => n) K 1 b := fun hx hab => by
    rw [mem_submoduleDep_iff]; exact (polyFil _ K _).mono hab hx
  have hpow : ∀ l (e : ℕ), gr (X l) ^ e ∈ polyF (wW p (fun _ : ι' => n) (fun _ => 1)) e := fun l e => by
    have := (polyFil _ K _).pow_mem (hX l) e; rwa [mul_one] at this
  refine sub_mem (add_mem ?_ ?_) ?_
  · have hz : α * gr (X x2) ^ aE ∈ submoduleDep p (fun _ : ι' => n) K 1 (((aE + g : ℕ) : ℝ) * 2 + aE) :=
      hW ((polyFil _ K _).mul_mem hα (hpow x2 aE)) le_rfl
    refine mem_mul_mono le_rfl (W_mono (show Bc + (((aE + g : ℕ) : ℝ) * 2 + aE) ≤ k' by linarith)) ?_
    rw [mul_comm (α * gr (X x2) ^ aE)]
    exact mul_mem_mul_W _ hTE hz
  · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _))) (hW ((polyFil _ K _).mul_mem ((polyFil _ K _).mul_mem (hpow x3 g) hβ) hT) ?_)
    linarith
  · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_right hRb))
      (hW ((polyFil _ K _).mul_mem hQ hT) ?_)
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg _
    linarith

/-- **A top-level piece of stage `j + 1` maps into the extended stage `j + 1` piece.** -/
theorem top_stage (k k' Dmax : ℕ) (ρ : κ → MvPolynomial ι ℤ) (D : κ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (Du : ℕ → φ → ℕ)
    (r' : κ' → WittVector p (idealMvPowerSeries K (fun _ : ι' => n))) (τ' : ι' → ℝ) (γ' : ℕ → ℝ)
    (x0 x1 : ℕ → φ → ι') (E : ℕ) (j : ℕ) {dmax δ' BN Bc : ℝ}
    (hwe : ∀ l, w' (emb l) = d l) (hwt : w' tv = 1) (hemb : ∀ l, emb l ≠ tv)
    (hd : ∀ l, (d l : ℝ) ≤ dmax) (hdmax : 0 ≤ dmax)
    (hD : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight d a ≤ D i) (hDmax : ∀ i, D i ≤ Dmax)
    (hDu : ∀ j f, ∀ a ∈ (u j f).support, Finsupp.weight d a ≤ Du j f)
    (hS : ∀ w : ℝ, 1 ≤ w → w ≤ k → ∀ G ∈ RM (p := p) K n (rHom (p := p) K n emb tv d D ρ) w,
      G ∈ submoduleInProof_15 p K n k' r')
    (hRg : ∀ f, grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K)
      (homogenize emb tv d (Du j f) (u j f) - X (x0 j f) * X (x1 j f))) ∈ submoduleInProof_15 p K n k' r')
    (hδ : ∀ f, ((homogenize emb tv d (Du j f) (u j f) - X (x0 j f) * X (x1 j f)).totalDegree : ℝ) ≤ δ')
    (hδ2 : 2 ≤ δ')
    (hF1 : ∀ f, (dmax + ((n - 1 : ℕ) : ℝ)) * k + g j f * Du j f ≤ E * ((p : ℝ) / (p : ℝ) ^ n))
    (hI1 : ((n - 1 : ℕ) : ℝ) * k + (dmax + ((n - 1 : ℕ) : ℝ)) * k + Dmax * k ≤ E * ((p : ℝ) / (p : ℝ) ^ n))
    (hBc1 : ∀ f, (g j f : ℝ) + n * k + E * ((p : ℝ) / (p : ℝ) ^ n) ≤ Bc)
    (hBc2 : ∀ f, (g j f : ℝ) * δ' + n * k + E * ((p : ℝ) / (p : ℝ) ^ n) ≤ Bc)
    (hBc3 : ((n - 1 : ℕ) : ℝ) * k + n * k + E * ((p : ℝ) / (p : ℝ) ^ n) ≤ Bc)
    (hBN : BN ≤ Bc)
    (IH : ∀ ν ∈ null p K n k (rOrig (p := p) K n ρ) τ γ
        (fun j f => grpOver p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) (u j f)) ^ g j f) j,
      ∀ c ∈ submoduleDep p (fun _ : ι => n) K 1 k,
      H (dw (p := p) n w') (t0 n hn tv) E (Φ (p := p) K n emb tv d (ν * c)) ∈
        null p K n k' r' τ' γ'
          (fun j f => grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K) (X (x0 j f))) ^ g j f) j *
        submoduleDep p (fun _ : ι' => n) K 1 BN)
    (x2 x3 : ℕ → φ → ι')
    (hRb : ∀ f, grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K)
      (X (x2 j f) * X tv + X (x3 j f) * X (x0 j f) - 1)) ∈ submoduleInProof_15 p K n k' r')
    {c β : ℝ} (hc : 0 ≤ c) (hdc : ∀ l, (d l : ℝ) ≤ c * τ l + 1) (hβ : 0 ≤ β)
    (hτe : ∀ l, τ' (emb l) = β * d l) (hτt : τ' tv = β) (N a : ℕ) (hE : E = N + a * p ^ (n - 1))
    (hNb : c * γ j + n * k ≤ N * ((p : ℝ) / (p : ℝ) ^ n))
    (hγ' : β * (N * ((p : ℝ) / (p : ℝ) ^ n)) ≤ γ' j)
    (hk0 : (n : ℝ) * k + N * ((p : ℝ) / (p : ℝ) ^ n) ≤ k')
    (hk1 : ∀ f, Bc + ((a + g j f : ℕ) : ℝ) * 2 + a ≤ k')
    (hk2 : ∀ f, (g j f : ℝ) + ((a + g j f : ℕ) : ℝ) * 2 + ((n : ℝ) * k + N * ((p : ℝ) / (p : ℝ) ^ n)) ≤ k')
    {π : idealMvPowerSeries K (fun _ : ι => n)}
    (hπ : π ∈ submoduleDep p (fun _ : ι => n) K 1 k ⊓ submoduleDep p (fun _ : ι => n) K τ (γ j) ⊓
      ⨅ f, (Submodule.span K {grpOver p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) (u j f)) ^ g j f}
        ⊔ submoduleInProof_15 p K n k (rOrig (p := p) K n ρ) ⊔
        null p K n k (rOrig (p := p) K n ρ) τ γ
          (fun j f => grpOver p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) (u j f)) ^ g j f) j) *
        submoduleDep p (fun _ : ι => n) K 1 k) :
    H (dw (p := p) n w') (t0 n hn tv) N (Φ (p := p) K n emb tv d π) ∈
      submoduleDep p (fun _ : ι' => n) K 1 k' ⊓ submoduleDep p (fun _ : ι' => n) K τ' (γ' j) ⊓
      ⨅ f, (Submodule.span K {grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K) (X (x0 j f))) ^ g j f}
        ⊔ submoduleInProof_15 p K n k' r' ⊔
        null p K n k' r' τ' γ'
          (fun j f => grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K) (X (x0 j f))) ^ g j f) j) *
        submoduleDep p (fun _ : ι' => n) K 1 k' := by
  obtain ⟨⟨hπ1, hπτ⟩, hπf⟩ := hπ
  have hπ1' := hπ1
  rw [SetLike.mem_coe, mem_submoduleDep_iff] at hπ1 hπτ
  have hdw : Φ (p := p) K n emb tv d π ∈ polyF (wEc (p := p) n w') (N * ((p : ℝ) / (p : ℝ) ^ n)) :=
    (polyFil _ K _).mono hNb (Φ_dw_tau K n hn emb tv d w' hwe hwt τ hc hdc hπ1 hπτ)
  have hW1 := Φ_W1 K n hn emb tv d hπ1
  have hT : H (dw (p := p) n w') (t0 n hn tv) N (Φ (p := p) K n emb tv d π) ∈
      polyF (wW p (fun _ : ι' => n) (fun _ => 1)) (n * k + N * ((p : ℝ) / (p : ℝ) ^ n)) := by
    have := H_mem K n hn tv w' (fun _ => 1) (fun _ => zero_le_one) N hW1
    rwa [one_mul] at this
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [SetLike.mem_coe, mem_submoduleDep_iff]; exact (polyFil _ K _).mono hk0 hT
  · rw [SetLike.mem_coe, mem_submoduleDep_iff]
    refine (polyFil _ K _).mono hγ' (H_tau K n hn tv w' τ' hβ hτt N (fun a ha => ?_) hdw)
    set ω₂ : ι' → ℝ := fun v => |τ' v - β * w' v|
    have hz := Φ_zero_on K n emb tv d ω₂ (fun _ => abs_nonneg _)
      (fun l => by simp [ω₂, hτe, hwe]) (by simp [ω₂, hτt, hwt]) π
    have h0 := (mem_polyF _ _ _).1 hz a ha
    have hpt : ∀ v, wW p (fun _ : ι' => n) τ' v ≤
        β * wW p (fun _ : ι' => n) (fun l => (w' l : ℝ)) v + 1 * wW p (fun _ : ι' => n) ω₂ v :=
      wW_comb (fun _ : ι' => n) (fun l => by
        simp only [ω₂, one_mul]; linarith [le_abs_self (τ' l - β * w' l)])
    have hle := wt_mono hpt a
    rw [Stage1.wt_lin] at hle
    linarith
  · refine (Submodule.mem_iInf _).2 fun f => ?_
    have hcomb := comb_stage K n hn emb tv d w' k k' Dmax ρ D τ γ u g Du r' τ' γ' x0 x1 E j hwe hwt hemb hd hdmax hD
      hDmax hDu hS hRg hδ hδ2 hF1 hI1 hBc1 hBc2 hBc3 hBN f IH ((Submodule.mem_iInf _).1 hπf f)
    have hshift := H_shift (dw (p := p) n w') (t0 n hn tv) (Φ (p := p) K n emb tv d π) (dw_le_of_mem K n w' hdw)
      (a * p ^ (n - 1))
    rw [← hE] at hshift
    rw [hshift] at hcomb
    exact bezout_div K n hn tv _ _ (x0 j f) (x2 j f) (x3 j f) (g j f) a (hRb f) hcomb hT (hk1 f) (hk2 f)

/-- **The null-space map.** Every `ν` in the original stage-`j` null space, times a cofactor of weight `≤ k`, maps under
`H_E ∘ Φ` into (extended stage-`j` null space) · `W'`. -/
theorem null_map (k k' Dmax : ℕ) (ρ : κ → MvPolynomial ι ℤ) (D : κ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (Du : ℕ → φ → ℕ)
    (r' : κ' → WittVector p (idealMvPowerSeries K (fun _ : ι' => n))) (τ' : ι' → ℝ) (γ' : ℕ → ℝ)
    (x0 x1 : ℕ → φ → ι') (E : ℕ) (s : ℕ) {dmax δ' BN Bc : ℝ}
    (hwe : ∀ l, w' (emb l) = d l) (hwt : w' tv = 1) (hemb : ∀ l, emb l ≠ tv)
    (hd : ∀ l, (d l : ℝ) ≤ dmax) (hdmax : 0 ≤ dmax)
    (hD : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight d a ≤ D i) (hDmax : ∀ i, D i ≤ Dmax)
    (hDu : ∀ j f, ∀ a ∈ (u j f).support, Finsupp.weight d a ≤ Du j f)
    (hS : ∀ w : ℝ, 1 ≤ w → w ≤ k → ∀ G ∈ RM (p := p) K n (rHom (p := p) K n emb tv d D ρ) w,
      G ∈ submoduleInProof_15 p K n k' r')
    (hRg : ∀ j < s, ∀ f, grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K)
      (homogenize emb tv d (Du j f) (u j f) - X (x0 j f) * X (x1 j f))) ∈ submoduleInProof_15 p K n k' r')
    (hδ : ∀ j < s, ∀ f, ((homogenize emb tv d (Du j f) (u j f) - X (x0 j f) * X (x1 j f)).totalDegree : ℝ) ≤ δ')
    (hδ2 : 2 ≤ δ')
    (hF1 : ∀ j < s, ∀ f, (dmax + ((n - 1 : ℕ) : ℝ)) * k + g j f * Du j f ≤ E * ((p : ℝ) / (p : ℝ) ^ n))
    (hI1 : ((n - 1 : ℕ) : ℝ) * k + (dmax + ((n - 1 : ℕ) : ℝ)) * k + Dmax * k ≤ E * ((p : ℝ) / (p : ℝ) ^ n))
    (hBc1 : ∀ j < s, ∀ f, (g j f : ℝ) + n * k + E * ((p : ℝ) / (p : ℝ) ^ n) ≤ Bc)
    (hBc2 : ∀ j < s, ∀ f, (g j f : ℝ) * δ' + n * k + E * ((p : ℝ) / (p : ℝ) ^ n) ≤ Bc)
    (hBc3 : ((n - 1 : ℕ) : ℝ) * k + n * k + E * ((p : ℝ) / (p : ℝ) ^ n) ≤ Bc)
    (hBN : (n : ℝ) * k + E * ((p : ℝ) / (p : ℝ) ^ n) ≤ Bc)
    (x2 x3 : ℕ → φ → ι')
    (hRb : ∀ j < s, ∀ f, grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K)
      (X (x2 j f) * X tv + X (x3 j f) * X (x0 j f) - 1)) ∈ submoduleInProof_15 p K n k' r')
    {c β : ℝ} (hc : 0 ≤ c) (hdc : ∀ l, (d l : ℝ) ≤ c * τ l + 1) (hβ : 0 ≤ β)
    (hτe : ∀ l, τ' (emb l) = β * d l) (hτt : τ' tv = β) (N a : ℕ → ℕ)
    (hE : ∀ j < s, E = N j + a j * p ^ (n - 1))
    (hca : ∀ j < s, (dmax + ((n - 1 : ℕ) : ℝ)) * k ≤ a j)
    (hNb : ∀ j < s, c * γ j + n * k ≤ N j * ((p : ℝ) / (p : ℝ) ^ n))
    (hγ' : ∀ j < s, β * (N j * ((p : ℝ) / (p : ℝ) ^ n)) ≤ γ' j)
    (hk0 : ∀ j < s, (n : ℝ) * k + N j * ((p : ℝ) / (p : ℝ) ^ n) ≤ k')
    (hk1 : ∀ j < s, ∀ f, Bc + ((a j + g j f : ℕ) : ℝ) * 2 + a j ≤ k')
    (hk2 : ∀ j < s, ∀ f,
      (g j f : ℝ) + ((a j + g j f : ℕ) : ℝ) * 2 + ((n : ℝ) * k + N j * ((p : ℝ) / (p : ℝ) ^ n)) ≤ k') :
    ∀ j ≤ s, ∀ ν ∈ null p K n k (rOrig (p := p) K n ρ) τ γ
        (fun j f => grpOver p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) (u j f)) ^ g j f) j,
      ∀ c ∈ submoduleDep p (fun _ : ι => n) K 1 k,
      H (dw (p := p) n w') (t0 n hn tv) E (Φ (p := p) K n emb tv d (ν * c)) ∈
        null p K n k' r' τ' γ'
          (fun j f => grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K) (X (x0 j f))) ^ g j f) j *
        submoduleDep p (fun _ : ι' => n) K 1 ((n : ℝ) * k + E * ((p : ℝ) / (p : ℝ) ^ n)) := by
  have hlam : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  intro j
  induction j with
  | zero =>
    intro _ ν hν c' _
    have : ν = 0 := (Submodule.mem_bot K).1 hν
    subst this
    rw [zero_mul, map_zero, H_zero]; exact zero_mem _
  | succ j ih =>
    intro hj ν hν c' hc'
    have hjs : j < s := hj
    have IH := ih (Nat.le_of_succ_le hj)
    obtain ⟨ν0, h0, π, hπ, rfl⟩ := Submodule.mem_sup.1 hν
    rw [add_mul, map_add, H_add]
    refine add_mem (mem_mul_mono le_sup_left le_rfl (IH ν0 h0 c' hc')) ?_
    have hc1 := hc'
    rw [mem_submoduleDep_iff] at hc1
    have hπ1 : π ∈ submoduleDep p (fun _ : ι => n) K 1 k := hπ.1.1
    rw [mem_submoduleDep_iff] at hπ1
    have hdwπ := (polyFil _ K _).mono (hNb j hjs)
      (Φ_dw_tau K n hn emb tv d w' hwe hwt τ hc hdc hπ1 (by rw [← mem_submoduleDep_iff]; exact hπ.1.2))
    have hZ := Φ_dwc K n emb tv d w' hwe hwt hd hc1 (by positivity)
    have hl1 : (p : ℝ) / (p : ℝ) ^ n * (p : ℝ) ^ (n - 1) = 1 := by
      have : (p : ℝ) ^ n = (p : ℝ) * (p : ℝ) ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
      rw [this]; have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      field_simp
    have hcast : ((a j * p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = a j := by
      push_cast; rw [mul_assoc, mul_comm ((p : ℝ) ^ (n - 1)), hl1, mul_one]
    have hdwc := dw_le_of_mem K n w' ((polyFil _ K _).mono (by rw [hcast]; exact hca j hjs) hZ)
    rw [map_mul, hE j hjs, H_mul _ _ _ _ (dw_le_of_mem K n w' hdwπ) hdwc]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right ?_) ?_
    · exact top_stage K n hn emb tv d w' k k' Dmax ρ D τ γ u g Du r' τ' γ' x0 x1 E j hwe hwt hemb hd hdmax hD hDmax
        hDu hS (hRg j hjs) (hδ j hjs) hδ2 (hF1 j hjs) hI1 (hBc1 j hjs) (hBc2 j hjs) hBc3 hBN IH x2 x3 (hRb j hjs) hc hdc hβ hτe hτt (N j) (a j) (hE j hjs)
        (hNb j hjs) (hγ' j hjs) (hk0 j hjs) (hk1 j hjs) (hk2 j hjs) hπ
    · rw [mem_submoduleDep_iff]
      refine (polyFil _ K _).mono ?_ (H_mem K n hn tv w' (fun _ => 1) (fun _ => zero_le_one) (a j * p ^ (n - 1))
        (Φ_W1 K n hn emb tv d hc1))
      rw [one_mul, hcast]
      push_cast
      have : (0 : ℝ) ≤ N j * ((p : ℝ) / (p : ℝ) ^ n) := by positivity
      have h2 : ((a j : ℝ) * (p : ℝ) ^ (n - 1)) * ((p : ℝ) / (p : ℝ) ^ n) = a j := by
        rw [mul_assoc, mul_comm ((p : ℝ) ^ (n - 1)), hl1, mul_one]
      nlinarith

end

end OwnAbc.Step4
