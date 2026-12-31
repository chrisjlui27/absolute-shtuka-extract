import OwnAbc.S07G1.CylOwn

/-!
# Gaussian groundwork G7c: homogeneity from scratch

* `ren K σ`: a permutation `σ` of the cube of a finite block `K` acts on the sample space as a renaming.
* `transport`: two variables on `K` with the same law differ by such a renaming (equal fibre counts, by `cyl`,
  give a fibrewise bijection of the cube).
* `homog_own`: the release leaf `Homog` (`residualByPowEqDecayLog`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace OwnAbc.S07G1.HomogOwn
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry MeasureTheory
open OwnAbc.S07G1.CylOwn OwnAbc.S07G1.LeafOwn

/-- Replace the coordinates in `K` by `σ` of them. -/
def upd (K : Finset MixedAlphabetIndex) (σ : Cube K → Cube K) (ω : MixedSampleSpace) : MixedSampleSpace :=
  fun n => if h : n ∈ K then σ (res K ω) ⟨n, h⟩ else ω n

theorem res_upd (K : Finset MixedAlphabetIndex) (σ : Cube K → Cube K) (ω : MixedSampleSpace) :
    res K (upd K σ ω) = σ (res K ω) :=
  funext fun n => by
    show (if h : (n : MixedAlphabetIndex) ∈ K then σ (res K ω) ⟨n, h⟩ else ω n) = _
    rw [dif_pos n.2]

theorem upd_out (K : Finset MixedAlphabetIndex) (σ : Cube K → Cube K) (ω : MixedSampleSpace)
    {n : MixedAlphabetIndex} (h : n ∉ K) : upd K σ ω n = ω n := dif_neg h

theorem upd_inv (K : Finset MixedAlphabetIndex) (σ : Cube K ≃ Cube K) (ω : MixedSampleSpace) :
    upd K σ.symm (upd K σ ω) = ω :=
  funext fun n => by
    by_cases h : n ∈ K
    · show (if h : n ∈ K then σ.symm (res K (upd K σ ω)) ⟨n, h⟩ else _) = ω n
      rw [dif_pos h, res_upd, σ.symm_apply_apply]
      rfl
    · exact (upd_out _ _ _ h).trans (upd_out _ _ _ h)

/-- The permutation of the sample space induced by a permutation of a block's cube. -/
def perm (K : Finset MixedAlphabetIndex) (σ : Cube K ≃ Cube K) : Equiv.Perm MixedSampleSpace where
  toFun := upd K σ
  invFun := upd K σ.symm
  left_inv := upd_inv K σ
  right_inv := upd_inv K σ.symm

/-- It is a renaming on `K`. -/
def ren (K : Finset MixedAlphabetIndex) (σ : Cube K ≃ Cube K) : mixedRenamingGroup :=
  ⟨perm K σ, (⟨K, fun ω => funext fun n => upd_out K σ ω n.2, fun ω ω' h => by
    show res K (upd K σ ω) = res K (upd K σ ω')
    rw [res_upd, res_upd]
    exact congrArg σ h⟩ : IsRenaming (perm K σ))⟩

/-- **Same law on a block ⇒ a renaming of the block's cube carries one to the other** (ours). -/
theorem transport {Θ : Type} {W V : MixedSampleSpace → Θ} {K : Finset MixedAlphabetIndex}
    (hW : DependsOn W (K : Set MixedAlphabetIndex)) (hV : DependsOn V (K : Set MixedAlphabetIndex))
    (same : ∀ c, eventProbability (fun ω => W ω = c) = eventProbability (fun ω => V ω = c)) :
    ∃ σ : Cube K ≃ Cube K, ∀ ω, V (upd K σ ω) = W ω := by
  classical
  let w : Cube K → Θ := fun a => W (extendByZero K a)
  let v : Cube K → Θ := fun a => V (extendByZero K a)
  have setW : ∀ c, {ω | W ω = c} = {ω | res K ω ∈ Finset.univ.filter fun a => w a = c} := fun c =>
    Set.ext fun ω => by
      show W ω = c ↔ res K ω ∈ Finset.univ.filter fun a => w a = c
      rw [Finset.mem_filter, ← factor hW ω]
      exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
  have setV : ∀ c, {ω | V ω = c} = {ω | res K ω ∈ Finset.univ.filter fun a => v a = c} := fun c =>
    Set.ext fun ω => by
      show V ω = c ↔ res K ω ∈ Finset.univ.filter fun a => v a = c
      rw [Finset.mem_filter, ← factor hV ω]
      exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
  have pos : (Fintype.card (Cube K) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hcard : ∀ c, (Finset.univ.filter fun a => w a = c).card = (Finset.univ.filter fun a => v a = c).card :=
    fun c => by
      have h : productUniformMeasure.real {ω | W ω = c} = productUniformMeasure.real {ω | V ω = c} := same c
      rw [setW, setV, cyl, cyl, div_left_inj' pos] at h
      exact Nat.cast_injective h
  let e : ∀ c, {a // w a = c} ≃ {a // v a = c} := fun c =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact hcard c)
  refine ⟨Equiv.ofFiberEquiv e, fun ω => ?_⟩
  rw [← factor hV, ← factor hW]
  show v (res K (upd K _ ω)) = w (res K ω)
  rw [res_upd]
  exact Equiv.ofFiberEquiv_map e _

/-- **Homogeneity** (ours; release `residualByPowEqDecayLog`). -/
theorem homog_own : OwnAbc.S07G1.SplitOwn.Homog := by
  intro Γ Δ Z Y Z' Y' ⟨I, hI⟩ ⟨J, hJ⟩ same
  have sub1 : (I : Set MixedAlphabetIndex) ⊆ ((I ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
    fun n hn => Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hn))
  have sub2 : (J : Set MixedAlphabetIndex) ⊆ ((I ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
    fun n hn => Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hn))
  obtain ⟨σ, hσ⟩ := transport (hJ.mono sub2) (hI.mono sub1) fun c => (same c).symm
  refine ⟨ren (I ∪ J) σ.symm, funext fun ω => congrArg Prod.fst (hσ ω), funext fun ω => congrArg Prod.snd (hσ ω)⟩

/-! ## Homogeneity keeping the complement (`HomogIs`, release `locEqMove_2`) -/

theorem res_ext (I : Finset MixedAlphabetIndex) (a : Cube I) : res I (extendByZero I a) = a :=
  funext fun n => by
    show (if h : (n : MixedAlphabetIndex) ∈ I then a ⟨n, h⟩ else 0) = a n
    rw [dif_pos n.2]

/-- Restriction of a cube point to a sub-block. -/
def restr {K L : Finset MixedAlphabetIndex} (h : L ⊆ K) (a : Cube K) : Cube L := fun n => a ⟨n.1, h n.2⟩

theorem sd_sub (K I : Finset MixedAlphabetIndex) : K \ I ⊆ K := fun _ hn => (Finset.mem_sdiff.1 hn).1

/-- Glue a point of a sub-block's cube with a point of the rest. -/
def glue {K I : Finset MixedAlphabetIndex} (a : Cube I) (b : Cube (K \ I)) : Cube K := fun n =>
  if h : (n : MixedAlphabetIndex) ∈ I then a ⟨n, h⟩ else b ⟨n, Finset.mem_sdiff.2 ⟨n.2, h⟩⟩

theorem restr_glue1 {K I : Finset MixedAlphabetIndex} (hIK : I ⊆ K) (a : Cube I) (b : Cube (K \ I)) :
    restr hIK (glue a b) = a :=
  funext fun n => by
    show (if h : (n : MixedAlphabetIndex) ∈ I then a ⟨n, h⟩ else b ⟨n, Finset.mem_sdiff.2 ⟨hIK n.2, h⟩⟩ :
      Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))) = _
    rw [dif_pos n.2]

theorem restr_glue2 {K I : Finset MixedAlphabetIndex} (a : Cube I) (b : Cube (K \ I)) :
    restr (sd_sub K I) (glue a b) = b :=
  funext fun n => by
    show (if h : (n : MixedAlphabetIndex) ∈ I then a ⟨n, h⟩ else b ⟨n, Finset.mem_sdiff.2 ⟨(sd_sub K I) n.2, h⟩⟩ :
      Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))) = _
    rw [dif_neg (Finset.mem_sdiff.1 n.2).2]

theorem glue_restr {K I : Finset MixedAlphabetIndex} (hIK : I ⊆ K) (a : Cube K) :
    glue (restr hIK a) (restr (sd_sub K I) a) = a :=
  funext fun n => by
    by_cases h : (n : MixedAlphabetIndex) ∈ I
    · show (if h : (n : MixedAlphabetIndex) ∈ I then restr hIK a ⟨n, h⟩ else _) = a n
      rw [dif_pos h]
      rfl
    · show (if h : (n : MixedAlphabetIndex) ∈ I then _ else restr (sd_sub K I) a ⟨n, Finset.mem_sdiff.2 ⟨n.2, h⟩⟩) = a n
      rw [dif_neg h]
      rfl

/-- A block's cube splits as a bijective variable on a sub-block times the rest. -/
def split {Γ : Type} (K I : Finset MixedAlphabetIndex) (hIK : I ⊆ K) (x : Cube I ≃ Γ) : Cube K ≃ Γ × Cube (K \ I) where
  toFun a := (x (restr hIK a), restr (sd_sub K I) a)
  invFun p := glue (x.symm p.1) p.2
  left_inv a := by
    show glue (x.symm (x (restr hIK a))) (restr (sd_sub K I) a) = a
    rw [x.symm_apply_apply, glue_restr]
  right_inv p := by
    show (x (restr hIK (glue (x.symm p.1) p.2)), restr (sd_sub K I) (glue (x.symm p.1) p.2)) = p
    rw [restr_glue1, restr_glue2, x.apply_symm_apply]

/-- The outside partition of a sub-block, read inside a larger block. -/
theorem outIff {I K : Finset MixedAlphabetIndex} (hIK : I ⊆ K) (u v : MixedSampleSpace) :
    outsidePartition I u v ↔ (∀ n, n ∉ K → u n = v n) ∧ restr (sd_sub K I) (res K u) = restr (sd_sub K I) (res K v) := by
  show (fun n : {n // n ∉ I} => u n) = (fun n : {n // n ∉ I} => v n) ↔ _
  refine ⟨fun h => ⟨fun n hn => congrFun h ⟨n, fun hI => hn (hIK hI)⟩,
    funext fun m => congrFun h ⟨m.1, (Finset.mem_sdiff.1 m.2).2⟩⟩, fun h => funext fun n => ?_⟩
  by_cases hK : (n : MixedAlphabetIndex) ∈ K
  · exact congrFun h.2 ⟨n.1, Finset.mem_sdiff.2 ⟨hK, n.2⟩⟩
  · exact h.1 n hK

/-- A represented variable, read through its renaming, is a function of its block. -/
theorem isKey {Γ : Type} {B : FamElimInrDepNilData} {X : MixedSampleSpace → Γ} (h : B.Is X) (ω ω' : MixedSampleSpace) :
    X (B.g.1 ω) = X (B.g.1 ω') ↔ res B.I ω = res B.I ω' :=
  (Setoid.ext_iff.1 (h : Setoid.ker X = B.existsArithmeticAbelianHeights) (B.g.1 ω) (B.g.1 ω')).trans (by
    show res B.I (B.g.1.symm (B.g.1 ω)) = res B.I (B.g.1.symm (B.g.1 ω')) ↔ _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])

/-- A uniform variable takes every value. -/
theorem uniform_surj {Γ : Type} [Fintype Γ] {X : MixedSampleSpace → Γ} (u : IsUniformLocal X) (c : Γ) : ∃ ω, X ω = c := by
  by_contra hne
  have e : {ω | X ω = c} = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hne ⟨ω, hω⟩
  have h : productUniformMeasure.real {ω | X ω = c} = 1 / Fintype.card Γ := u.2 c
  rw [e, measureReal_empty] at h
  exact (one_div_pos.2 (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨c⟩))).ne' h.symm

/-- A represented uniform variable is a bijection of its block's cube. -/
def cubeEquiv {Γ : Type} [Fintype Γ] {B : FamElimInrDepNilData} {X : MixedSampleSpace → Γ} (h : B.Is X)
    (u : IsUniformLocal X) : Cube B.I ≃ Γ :=
  Equiv.ofBijective (fun a => X (B.g.1 (extendByZero B.I a)))
    ⟨fun a b e => by rw [← res_ext B.I a, ← res_ext B.I b]; exact (isKey h _ _).1 e, fun c => by
      obtain ⟨ω, hω⟩ := uniform_surj u c
      refine ⟨res B.I (B.g.1.symm ω), ?_⟩
      show X (B.g.1 (extendByZero B.I (res B.I (B.g.1.symm ω)))) = c
      rw [(isKey h _ (B.g.1.symm ω)).2 (res_ext _ _), Equiv.apply_symm_apply, hω]⟩

theorem cubeEquiv_spec {Γ : Type} [Fintype Γ] {B : FamElimInrDepNilData} {X : MixedSampleSpace → Γ} (h : B.Is X)
    (u : IsUniformLocal X) (ω : MixedSampleSpace) : X (B.g.1 ω) = cubeEquiv h u (res B.I ω) :=
  ((isKey h _ _).2 (res_ext _ _)).symm

/-- **Homogeneity keeping the complement** (ours; release `locEqMove_2`). -/
theorem homogIs_own : OwnAbc.S07G1.SplitOwn.HomogIs := by
  intro Γ _ B B' X Y hX hY uX uY
  classical
  have hI : B.I ⊆ B.I ∪ B'.I := fun _ hn => Finset.mem_union_left _ hn
  have hI' : B'.I ⊆ B.I ∪ B'.I := fun _ hn => Finset.mem_union_right _ hn
  let E := split (B.I ∪ B'.I) B.I hI (cubeEquiv hX uX)
  let E' := split (B.I ∪ B'.I) B'.I hI' (cubeEquiv hY uY)
  have pos : 0 < Fintype.card Γ := Fintype.card_pos_iff.2 ⟨X 0⟩
  have hcard : Fintype.card (Cube ((B.I ∪ B'.I) \ B'.I)) = Fintype.card (Cube ((B.I ∪ B'.I) \ B.I)) := by
    have c1 := Fintype.card_congr E
    have c2 := Fintype.card_congr E'
    rw [Fintype.card_prod] at c1 c2
    exact Nat.eq_of_mul_eq_mul_left pos (c2.symm.trans c1)
  let ψ := Fintype.equivOfCardEq hcard
  let σ : Cube (B.I ∪ B'.I) ≃ Cube (B.I ∪ B'.I) := (E'.trans ((Equiv.refl Γ).prodCongr ψ)).trans E.symm
  have hσ : ∀ a, E (σ a) = ((E' a).1, ψ (E' a).2) := fun a => E.apply_symm_apply _
  have key1 : ∀ ω, X (B.g.1 (upd (B.I ∪ B'.I) σ ω)) = Y (B'.g.1 ω) := fun ω => by
    rw [cubeEquiv_spec hX uX, cubeEquiv_spec hY uY]
    show (E (res (B.I ∪ B'.I) (upd (B.I ∪ B'.I) σ ω))).1 = (E' (res (B.I ∪ B'.I) ω)).1
    rw [res_upd, hσ]
  have key2 : ∀ ω ω', outsidePartition B.I (upd (B.I ∪ B'.I) σ ω) (upd (B.I ∪ B'.I) σ ω') ↔
      outsidePartition B'.I ω ω' := fun ω ω' => by
    rw [outIff hI, outIff hI', res_upd, res_upd]
    show _ ∧ (E (σ (res (B.I ∪ B'.I) ω))).2 = (E (σ (res (B.I ∪ B'.I) ω'))).2 ↔
      _ ∧ (E' (res (B.I ∪ B'.I) ω)).2 = (E' (res (B.I ∪ B'.I) ω')).2
    rw [hσ, hσ]
    exact and_congr (forall₂_congr fun n hn => by rw [upd_out _ _ _ hn, upd_out _ _ _ hn]) ψ.injective.eq_iff
  refine ⟨B.g * ren (B.I ∪ B'.I) σ * B'.g⁻¹, funext fun u => ?_, Setoid.ext fun u v => ?_⟩
  · show Y (B'.g.1 ((perm (B.I ∪ B'.I) σ).symm (B.g.1.symm u))) = X u
    rw [← key1]
    show X (B.g.1 (perm (B.I ∪ B'.I) σ ((perm (B.I ∪ B'.I) σ).symm (B.g.1.symm u)))) = X u
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · show outsidePartition B'.I (B'.g.1.symm (B'.g.1 ((perm (B.I ∪ B'.I) σ).symm (B.g.1.symm u))))
        (B'.g.1.symm (B'.g.1 ((perm (B.I ∪ B'.I) σ).symm (B.g.1.symm v)))) ↔
        outsidePartition B.I (B.g.1.symm u) (B.g.1.symm v)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← key2]
    show outsidePartition B.I (perm (B.I ∪ B'.I) σ ((perm (B.I ∪ B'.I) σ).symm (B.g.1.symm u)))
        (perm (B.I ∪ B'.I) σ ((perm (B.I ∪ B'.I) σ).symm (B.g.1.symm v))) ↔ _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end OwnAbc.S07G1.HomogOwn

section Audit
open OwnAbc.S07G1.HomogOwn
#g1_direct ren transport homog_own homogIs_own
#g1_proof ren transport homog_own homogIs_own
end Audit
