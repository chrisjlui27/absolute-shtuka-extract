import OwnAbc.S04NullMap

/-!
# Step 4: the relation pieces of the extended system lie in its relation ideal

Status: **ours** (Mathlib + release *definitions*). The hypotheses `hS`, `hRg`, `hRb` of `null_map`:
* a monomial in the relation digits of relation weight in `[1, k']` lies in `S'` (by definition of `S'`);
* `grpOver` of an extended relation is its first digit to the power `p^(n−1)`, a monomial of relation weight `1`;
* monomials in the digits of the homogenized relations `ρ̃_i` are monomials in the digits of the extended relations.
-/

noncomputable section

namespace OwnAbc.Step4
open MvPolynomial WittVector Finset OwnAbc.WittTaylor OwnAbc.WittWeight
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic (submoduleInProof_15)

variable {p : ℕ} [hp : Fact p.Prime]

section
variable (K : Type) [Field K] {σ κ κ' : Type} (n : ℕ) (k' : ℕ)
  (r' : κ' → WittVector p (idealMvPowerSeries K (fun _ : σ => n)))

/-- A monomial in the relation digits of relation weight in `[1, k']` lies in `S'`. -/
theorem monomial_mem_S (M : elimInr (fun _ : κ' => n) →₀ ℕ) (c : K) (h1 : 1 ≤ relWt (p := p) n M)
    (h2 : relWt (p := p) n M ≤ k') :
    ev K (fun _ : κ' => n) r' (monomial M c) ∈ submoduleInProof_15 p K n k' r' := by
  classical
  refine ⟨monomial M c, ⟨?_, ?_⟩, rfl⟩
  · rw [SetLike.mem_coe, submoduleDep_3_def, mem_restrictSupport_iff (R := K)]
    intro a ha
    have := support_monomial_subset ha
    rw [Finset.mem_singleton] at this
    subst this
    show (1 : ℝ) ≤ asIdealEqP p 1 a
    rw [asIdealEqP_eq]; exact h1
  · rw [SetLike.mem_coe, mem_submoduleDep_iff, mem_polyF]
    intro a ha
    have := support_monomial_subset ha
    rw [Finset.mem_singleton] at this
    subst this
    exact h2

/-- Renaming the relation digits. -/
def renR (f : κ → κ') (v : elimInr (fun _ : κ => n)) : elimInr (fun _ : κ' => n) := ⟨(f v.1.1, v.1.2), v.2⟩

omit hp in
/-- The relation weight is unchanged by renaming the relations. -/
theorem relWt_rename (f : κ → κ') (M : elimInr (fun _ : κ => n) →₀ ℕ) :
    relWt (p := p) n (Finsupp.mapDomain (renR n f) M) = relWt (p := p) n M := by
  unfold relWt wt
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring)]
  rfl

/-- Monomials in the digits of `rt = r' ∘ f`, of relation weight in `[1, k']`, lie in `S'`. -/
theorem RM_mem_S (rt : κ → WittVector p (idealMvPowerSeries K (fun _ : σ => n))) (f : κ → κ')
    (hf : ∀ i, r' (f i) = rt i) {w : ℝ} (h1 : 1 ≤ w) (h2 : w ≤ k') {G : idealMvPowerSeries K (fun _ : σ => n)}
    (hG : G ∈ RM (p := p) K n rt w) : G ∈ submoduleInProof_15 p K n k' r' := by
  obtain ⟨M, c, hM, rfl⟩ := hG
  have he : ev K (fun _ : κ => n) rt (monomial M c) =
      ev K (fun _ : κ' => n) r' (monomial (Finsupp.mapDomain (renR n f) M) c) := by
    simp only [ev_def, aeval_monomial]
    rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp only [renR, hf]
  rw [he]
  refine monomial_mem_S K n k' r' _ c ?_ ?_ <;> rw [relWt_rename] <;> linarith

variable [CharP K p] [Fintype σ] [DecidableEq σ]

/-- `grpOver` of a relation is its first digit to the power `p^(n−1)`, a monomial of relation weight `1`. -/
theorem grpOver_mem_S (hn : 0 < n) (hk' : 1 ≤ k') (ρ' : κ' → MvPolynomial σ ℤ)
    (hr : ∀ i, r' i = aeval (aevalIdentity p (fun _ : σ => n) K) (ρ' i)) (i : κ') :
    grpOver p (fun _ : σ => n) K (MvPolynomial.map (Int.castRingHom K) (ρ' i)) ∈ submoduleInProof_15 p K n k' r' := by
  rw [grpOver_int, ← hr]
  set v : elimInr (fun _ : κ' => n) := ⟨(i, 0), hn⟩
  have he : ((r' i).coeff 0) ^ (p ^ (n - 1)) = ev K (fun _ : κ' => n) r' (monomial (Finsupp.single v (p ^ (n - 1))) 1) := by
    simp only [ev_def, aeval_monomial, map_one, one_mul]
    exact (Finsupp.prod_single_index (h := fun (x : elimInr (fun _ : κ' => n)) (k : ℕ) =>
      ((r' x.1.1).coeff x.1.2) ^ k) (a := v) (b := p ^ (n - 1)) (pow_zero _)).symm
  have hw : relWt (p := p) n (Finsupp.single v (p ^ (n - 1))) = 1 := by
    unfold relWt
    rw [wt_single]
    simp only [wW, v, one_mul]
    erw [natDegreeBound_eq]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have : (p : ℝ) ^ n = (p : ℝ) * (p : ℝ) ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    simp only [pow_zero, mul_one]
    push_cast
    rw [this]; field_simp
  rw [he]
  exact monomial_mem_S K n k' r' _ 1 hw.ge (by rw [hw]; exact_mod_cast hk')

end

end OwnAbc.Step4
