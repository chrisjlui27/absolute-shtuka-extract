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
    (x0 x1 : ℕ → φ → ι') (E : ℕ) {dmax δ' BN Bc : ℝ}
    (hwe : ∀ l, w' (emb l) = d l) (hwt : w' tv = 1) (hemb : ∀ l, emb l ≠ tv)
    (hd : ∀ l, (d l : ℝ) ≤ dmax) (hdmax : 0 ≤ dmax)
    (hD : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight d a ≤ D i) (hDmax : ∀ i, D i ≤ Dmax)
    (hDu : ∀ j f, ∀ a ∈ (u j f).support, Finsupp.weight d a ≤ Du j f)
    (hS : ∀ w : ℝ, 1 ≤ w → w ≤ k → ∀ G ∈ RM (p := p) K n (rHom (p := p) K n emb tv d D ρ) w,
      G ∈ submoduleInProof_15 p K n k' r')
    (hRg : ∀ j f, grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K)
      (homogenize emb tv d (Du j f) (u j f) - X (x0 j f) * X (x1 j f))) ∈ submoduleInProof_15 p K n k' r')
    (hδ : ∀ j f, ((homogenize emb tv d (Du j f) (u j f) - X (x0 j f) * X (x1 j f)).totalDegree : ℝ) ≤ δ')
    (hδ2 : 2 ≤ δ')
    (hF1 : ∀ j f, (dmax + ((n - 1 : ℕ) : ℝ)) * k + g j f * Du j f ≤ E * ((p : ℝ) / (p : ℝ) ^ n))
    (hI1 : ((n - 1 : ℕ) : ℝ) * k + (dmax + ((n - 1 : ℕ) : ℝ)) * k + Dmax * k ≤ E * ((p : ℝ) / (p : ℝ) ^ n))
    (hBc1 : ∀ j f, (g j f : ℝ) + n * k + E * ((p : ℝ) / (p : ℝ) ^ n) ≤ Bc)
    (hBc2 : ∀ j f, (g j f : ℝ) * δ' + n * k + E * ((p : ℝ) / (p : ℝ) ^ n) ≤ Bc)
    (hBc3 : ((n - 1 : ℕ) : ℝ) * k + n * k + E * ((p : ℝ) / (p : ℝ) ^ n) ≤ Bc)
    (hBN : BN ≤ Bc) (j : ℕ) (f : φ)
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
        have h1 := hF1 j f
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
      have hY := dw_le_of_mem K n w' ((polyFil _ K _).mono (by rw [hcast]; linarith [hF1 j f]) hZ)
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
        linarith [hBc1 j f]
      · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_right (hRg j f))) ?_
        rw [mem_submoduleDep_iff]
        set R := grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K)
          (homogenize emb tv d (Du j f) (u j f) - X (x0 j f) * X (x1 j f)))
        set A := grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K) (X (x0 j f))) *
          grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K) (X (x1 j f)))
        have hR : R ∈ polyF (wW p (fun _ : ι' => n) (fun _ => 1)) δ' :=
          (polyFil _ K _).mono (hδ j f) (gr_mem_deg K n hn _)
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
        linarith [hBc2 j f]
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

end

end OwnAbc.Step4
