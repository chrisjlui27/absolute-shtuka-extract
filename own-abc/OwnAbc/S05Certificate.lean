import OwnAbc.S05Stage1
import OwnAbc.S05Binary

/-!
# Step 5b, part 4: the certificate lies in the stage-2 null space

Status: **ours** (Mathlib + release *definitions*).

Stage 1 (`Stage1.stage1`) puts every factor evaluation `P(a, b)`, `P` in the auxiliary space, into the stage-1 null
space. The auxiliary form `h` of degree `δ ≤ κ` therefore gives `h(a,b) ∈ null₁ · W_δ`. By the binary-form split,
`(b(a+b))^(2κ+1) = h · A + ℓ^(3κ+2) · B` for `ℓ = b` and `ℓ = a + b`; Frobenius-lifting (`grpOver`) turns this into
membership in each stage-2 rule, and the weights are immediate.
-/

noncomputable section

namespace OwnAbc.Certificate
open MvPolynomial OwnAbc.WittWeight OwnAbc.WittTaylor OwnAbc.Encoding OwnAbc.Stage1 OwnAbc.Binary
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
open Arithmetic.RationalAbc
open Arithmetic (submoduleInProof_15 null)

variable {p : ℕ} [hp : Fact p.Prime]

section Lift
variable (K : Type) [Field K] (r m : ℕ)

/-- Renaming commutes with Frobenius-lifting. -/
theorem rename_grpOver (f : MvPolynomial (Fin 2) K) :
    mvPolynomialInProof_118 p K r m (grpOver p (depInProof 2 (m + 1)) K f) =
      grpOver p (fun _ : EncodingVar r => m + 1) K (rename Sum.inl f) := by
  have : (mvPolynomialInProof_118 p K r m).comp (grpOver p (depInProof 2 (m + 1)) K) =
      (grpOver p (fun _ : EncodingVar r => m + 1) K).comp (rename Sum.inl) := by
    apply algHom_ext; intro i
    simp only [AlgHom.comp_apply, rename_X]
    rw [grpOver_X K m (ι := Fin 2) i, grpOver_X K m (ι := EncodingVar r), map_pow]
    congr 1
    simp only [mvPolynomialInProof_118, ev, aeval_X, aevalIdentity, WittVector.coeff_mk]
    exact (aeval_X (R := K) _ _).trans (by simp)
  exact congrArg (fun φ => φ f) this

/-- Frobenius-lifting turns degree into weight. -/
theorem grpOver_mem (w : Fin 2 → ℝ) {D : ℝ} {f : MvPolynomial (Fin 2) K} (hf : f ∈ polyF w D) :
    grpOver p (depInProof 2 (m + 1)) K f ∈ submoduleDep p _ K w D := by
  rw [mem_submoduleDep_iff]
  have hg : grpOver p (depInProof 2 (m + 1)) K = aeval fun i : Fin 2 =>
      (X ⟨(i, 0), Nat.succ_pos m⟩ : idealMvPowerSeries K (depInProof 2 (m + 1))) ^ p ^ m := by
    apply algHom_ext; intro i; rw [grpOver_X K m (ι := Fin 2) i, aeval_X]
  rw [hg]
  have := aeval_mem (polyFil _ K (wW p (depInProof 2 (m + 1)) w)) (fun c => C_mem_polyF _ c) w D 1 zero_le_one f hf _
    fun i => by
      have hx := (polyFil _ K (wW p (depInProof 2 (m + 1)) w)).pow_mem
        (X_mem_polyF (R := K) (wW p (depInProof 2 (m + 1)) w) ⟨(i, 0), Nat.succ_pos m⟩) (p ^ m)
      refine (polyFil _ K _).mono (le_of_eq ?_) hx
      have hp0 : (p : ℝ) ≠ 0 := by have := hp.out.pos; positivity
      simp only [wW, natDegreeBound, zero_add, pow_one]
      push_cast
      field_simp
      ring
  rwa [one_mul] at this

theorem polyF_of_hom {n : ℕ} {f : MvPolynomial (Fin 2) K} (hf : f.IsHomogeneous n) :
    f ∈ polyF (fun _ : Fin 2 => (1 : ℝ)) n := by
  refine (mem_polyF _ _ f).2 fun s hs => le_of_eq ?_
  have := sum_eq_of_mem hf hs
  unfold wt
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  push_cast [← this]; ring

end Lift

section Main
variable (K : Type) [Field K] (r m : ℕ)

theorem rename_mul_mem (D N κ k δ : ℕ) (τ : EncodingVar r → ℝ) (hm : 1 ≤ m) (hDN : 2 * D ≤ N)
    (hk : minSize r N κ ≤ k) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) {x : idealMvPowerSeries K (depInProof 2 (m + 1))}
    (hx : x ∈ submoduleInProof_171 p K r m D N * submoduleDep p _ K 1 δ) :
    mvPolynomialInProof_118 p K r m x ∈ submoduleInProof_89 p K r m D N κ k τ 1 * submoduleDep p _ K 1 δ := by
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x y hx hy => ?_)
  · rw [map_mul]; exact Submodule.mul_mem_mul (stage1 K r m D N κ k τ hm hDN hk hτ a ha) (rename_mem_one K r m hb)
  · rw [map_add]; exact add_mem hx hy

end Main

section Cert
variable (K : Type) [Field K] (r m : ℕ)

theorem rename_cert (κ : ℕ) : rename Sum.inl (cert (K := K) κ) =
    ((X (.inl 1) * (X (.inl 0) + X (.inl 1)) : MvPolynomial (EncodingVar r) K)) ^ (2 * κ + 1) := by
  simp [cert]

theorem cert_tau (κ : ℕ) (τ : EncodingVar r → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) :
    cert (K := K) κ ∈ polyF (fun i : Fin 2 => τ (.inl i)) ((2 * κ + 1 : ℕ) * (1 / 2 : ℝ)) := by
  set Φ := polyFil (Fin 2) K fun i : Fin 2 => τ (.inl i)
  have hX : ∀ i : Fin 2, (X i : MvPolynomial (Fin 2) K) ∈ Φ.F (1 / 4) := fun i =>
    Φ.mono (hτ _).2 (X_mem_polyF _ i)
  have := Φ.pow_mem (Φ.mul_mem (hX 1) (add_mem (hX 0) (hX 1))) (2 * κ + 1)
  refine Φ.mono (le_of_eq ?_) this
  ring

theorem stageFactor_inr (i : Fin 2) :
    MvPolynomial.map (Int.castRingHom K) (stageFactor r 1 (.inr i)) =
      rename Sum.inl ((![X 1, X 0 + X 1] : Fin 2 → MvPolynomial (Fin 2) K) i) := by
  fin_cases i <;> simp [stageFactor, abcForm]

/-- **Certificate in the stage-2 null space** (our proof of step 5b). -/
theorem certificate : PrimePlaceCarrierCondition_3 := by
  intro p _ r m D N κ k τ hSP hm hDN hk hkp hτ
  set K := PrimeFieldClosure p
  have hr3 : r + 2 ≤ (r + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hr3' : (r + 2) ^ 3 ≤ (r + 2) ^ 3 * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
  have hmin : minSize r N κ = (r + 2) ^ 3 * (N + 1) + 4 * κ + 2 := rfl
  obtain ⟨h, δ, h0, hhom, hδ, hmem⟩ := hSP p (by omega) (by omega)
  have hk4 : 4 * κ + 2 ≤ k := by omega
  -- the target is the renamed Frobenius lift of `cert κ`
  rw [← rename_cert K r κ, ← rename_grpOver (p := p) K r m]
  set T := mvPolynomialInProof_118 p K r m (grpOver p (depInProof 2 (m + 1)) K (cert κ))
  have hTk : T ∈ submoduleDep p _ K 1 k :=
    W_mono (by exact_mod_cast hk4) (rename_mem_one K r m (grpOver_mem (p := p) K m 1 (polyF_of_hom K (cert_hom κ))))
  have hTτ : T ∈ submoduleDep p _ K τ (stageDegreeBound D N κ τ 1) := by
    refine rename_mem K r m τ (grpOver_mem (p := p) K m _ ?_)
    have := cert_tau K r κ τ hτ
    simp only [stageDegreeBound]
    refine (polyFil (Fin 2) K _).mono (le_of_eq ?_) this
    push_cast; ring
  unfold submoduleInProof_89
  rw [null]
  refine Submodule.mem_sup_right ⟨⟨hTk, hTτ⟩, ?_⟩
  rw [SetLike.mem_coe, Submodule.mem_iInf]
  intro f
  rcases f with x | i
  · simp only [stageFactor, stageMultiplicity, pow_zero]
    exact mem_mul_mono le_sup_left le_rfl (mem_mul_mono le_sup_left le_rfl (mem_span_one_mul K hTk))
  · obtain ⟨A, B, hA, hB, hAB⟩ := cert_split κ δ hhom h0 hδ i
    simp only [stageMultiplicity]
    rw [stageFactor_inr, ← rename_grpOver (p := p) K r m, ← map_pow]
    have hT : T = mvPolynomialInProof_118 p K r m (grpOver p _ K h) * mvPolynomialInProof_118 p K r m
          (grpOver p _ K A) + mvPolynomialInProof_118 p K r m (grpOver p _ K
            ((![X 1, X 0 + X 1] : Fin 2 → MvPolynomial (Fin 2) K) i) ^ (3 * κ + 2)) *
          mvPolynomialInProof_118 p K r m (grpOver p _ K B) := by
      simp only [T, hAB, map_add, map_mul, map_pow]
    rw [hT]
    refine add_mem ?_ ?_
    · have h1 := rename_mul_mem K r m D N κ k δ τ hm hDN hk hτ hmem
      have h2 := rename_mem_one K r m (grpOver_mem (p := p) K m 1 (polyF_of_hom K hA))
      have h3 := mul_mem_mul_W _ h1 h2
      refine mem_mul_mono le_sup_right (W_mono ?_) h3
      push_cast [Nat.cast_sub (show δ ≤ 4 * κ + 2 by omega)]
      have : (4 * κ + 2 : ℝ) ≤ k := by exact_mod_cast hk4
      linarith
    · have h2 := rename_mem_one K r m (grpOver_mem (p := p) K m 1 (polyF_of_hom K hB))
      refine mem_mul_mono ?_ (W_mono ?_) (Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_singleton _)) h2)
      · exact le_sup_left.trans le_sup_left
      · have : (4 * κ + 2 - (3 * κ + 2) : ℕ) ≤ k := by omega
        exact_mod_cast this

end Cert

end OwnAbc.Certificate
