import OwnAbc.S07G1.PathOwn

/-!
# Gaussian groundwork G7h: homogeneity for local variables, and uniformity of linear forms (from scratch)

* `conj_own`: two local variables with the same law differ by a renaming (release `conj'`).
* `uniform_map`: a function with equal fibres keeps a variable uniform.
* `coordVec_uniform`: the vector of coordinate digits over a finite set of columns is uniform.
* `linearForms_own`: linearly independent linear forms in the coordinate digits are jointly uniform
  (release `signIdentityEquivFinGt`, which goes through a stable `GL` action instead): their matrix has full row rank,
  so it is onto, so its fibres are cosets of the kernel.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace OwnAbc.S07G1.DigitOwn
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry MeasureTheory
open OwnAbc.S07G1.CylOwn OwnAbc.S07G1.LeafOwn OwnAbc.S07G1.HomogOwn OwnAbc.S07G1.UnifOwn OwnAbc.S07G1.ProbOwn

/-- **Same law ⇒ renaming** (ours; release `conj'`). -/
theorem conj_own {Γ : Type} {Z Z' : MixedSampleSpace → Γ} (h : Loc Z) (h' : Loc Z') (hl : SameLaw Z Z') :
    ∃ g : mixedRenamingGroup, moveVar g Z = Z' := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨I', hI'⟩ := h'
  have s1 : (I : Set MixedAlphabetIndex) ⊆ ((I ∪ I' : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
    fun n hn => Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hn))
  have s2 : (I' : Set MixedAlphabetIndex) ⊆ ((I ∪ I' : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
    fun n hn => Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hn))
  obtain ⟨σ, hσ⟩ := transport (hI'.mono s2) (hI.mono s1) fun c => (hl c).symm
  exact ⟨ren (I ∪ I') σ.symm, funext fun ω => hσ ω⟩

/-- **Equal fibres keep a variable uniform** (ours; release `IsUniformLocal.comp`). -/
theorem uniform_map {V Δ : Type} [Fintype V] [Fintype Δ] [DecidableEq Δ] {Y : MixedSampleSpace → V}
    (hY : IsUniformLocal Y) (f : V → Δ)
    (hf : ∀ c, (Finset.univ.filter fun v => f v = c).card * Fintype.card Δ = Fintype.card V) :
    IsUniformLocal (fun ω => f (Y ω)) := by
  classical
  obtain ⟨⟨K, hK⟩, hu⟩ := hY
  refine ⟨⟨K, fun x y hxy => congrArg f (hK hxy)⟩, fun c => ?_⟩
  have e : {ω | f (Y ω) = c} = ⋃ v ∈ (Finset.univ.filter fun v => f v = c), {ω | Y ω = v} :=
    Set.ext fun ω => by
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨Y ω, h, rfl⟩, fun ⟨v, hv, e⟩ => e ▸ hv⟩
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨Y 0⟩).ne'
  have hD : (Fintype.card Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨c⟩).ne'
  show productUniformMeasure.real {ω | f (Y ω) = c} = 1 / Fintype.card Δ
  rw [e, measureReal_biUnion_finset]
  · have hu' : ∀ v, productUniformMeasure.real {ω | Y ω = v} = 1 / Fintype.card V := hu
    rw [Finset.sum_congr rfl fun v _ => hu' v, Finset.sum_const, nsmul_eq_mul]
    have h' : ((Finset.univ.filter fun v => f v = c).card : ℝ) = Fintype.card V / Fintype.card Δ := by
      rw [eq_div_iff hD]; exact_mod_cast hf c
    rw [h']
    field_simp
  · exact fun v _ v' _ hne => Set.disjoint_left.2 fun ω h1 h2 =>
      hne ((show Y ω = v from h1).symm.trans (show Y ω = v' from h2))
  · exact fun v _ => measurable_of_dep hK {v}

/-- A surjective linear map between finite modules has equal fibres. -/
theorem linear_fibres {K V W : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
    [AddCommGroup W] [Module K W] [Fintype W] [DecidableEq W] (f : V →ₗ[K] W) (hf : Function.Surjective f) (c : W) :
    (Finset.univ.filter fun v => f v = c).card * Fintype.card W = Fintype.card V := by
  have same : ∀ c, (Finset.univ.filter fun v => f v = c).card = (Finset.univ.filter fun v => f v = 0).card := by
    intro c
    obtain ⟨x₀, hx₀⟩ := hf c
    refine Finset.card_bij (fun v _ => v - x₀) (fun v hv => ?_) (fun v _ v' _ h => sub_left_inj.1 h) fun w hw => ?_
    · rw [Finset.mem_filter] at hv ⊢
      exact ⟨Finset.mem_univ _, by rw [map_sub, hv.2, hx₀, sub_self]⟩
    · rw [Finset.mem_filter] at hw
      refine ⟨w + x₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [map_add, hw.2, hx₀, zero_add]⟩, add_sub_cancel_right _ _⟩
  have tot := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ) fun v _ => Finset.mem_univ _
  rw [Finset.card_univ, Finset.sum_congr rfl fun c _ => same c] at tot
  rw [same c, tot, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- A matrix with linearly independent rows is onto. -/
theorem mulVec_surj {K σ S : Type} [Field K] [Fintype σ] [Fintype S] [DecidableEq S] (A : Matrix σ S K)
    (h : LinearIndependent K A) : Function.Surjective A.mulVec := by
  have r : A.rank = Fintype.card σ := by
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
    exact finrank_span_eq_card h
  have top : LinearMap.range A.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fintype_fun_eq_card]; exact r)
  intro y
  obtain ⟨x, hx⟩ := LinearMap.range_eq_top.1 top y
  exact ⟨x, hx⟩

/-- **The coordinate digits over finitely many columns are jointly uniform** (ours). -/
theorem coordVec_uniform {p : ℕ} [hp : Fact p.Prime] (ι : ℕ ↪ ℕ) (S : Finset ℕ) :
    IsUniformLocal (fun ω (l : S) => coordVar p (ι l) ω) := by
  classical
  let c : ℕ → MixedAlphabetIndex := fun l => coordIndex p (ι l)
  have cinj : Function.Injective c := fun a b h => ι.injective (congrArg Prod.snd h :)
  let J := S.image c
  have size : ∀ l, CoordinateAlphabet.size (c l) = p := fun l => by
    show p - 2 + 2 = p
    have := hp.out.two_le
    omega
  let f : Cube J → (S → ZMod p) := fun b l => ((b ⟨c l, Finset.mem_image_of_mem c l.2⟩ : ℕ) : ZMod p)
  have inj : Function.Injective f := fun b b' e => funext fun m => by
    obtain ⟨l, hl, hm⟩ := Finset.mem_image.1 m.2
    have h2 := (ZMod.natCast_eq_natCast_iff' _ _ p).1 (congrFun e ⟨l, hl⟩)
    rw [Nat.mod_eq_of_lt ((b _).isLt.trans_eq (size l)), Nat.mod_eq_of_lt ((b' _).isLt.trans_eq (size l))] at h2
    have k : ∀ y : J, y = m → ((b y : Fin _) : ℕ) = ((b' y : Fin _) : ℕ) → ((b m : Fin _) : ℕ) = ((b' m : Fin _) : ℕ) := by
      rintro y rfl h
      exact h
    exact Fin.ext (k _ (Subtype.ext hm) h2)
  have card : Fintype.card (Cube J) = Fintype.card (S → ZMod p) := by
    rw [Fintype.card_pi, Finset.prod_coe_sort J fun n => Fintype.card (Fin (CoordinateAlphabet.size n)),
      Finset.prod_image fun a _ b _ h => cinj h, Finset.prod_congr rfl fun l _ => by rw [Fintype.card_fin, size l],
      Finset.prod_const, Fintype.card_fun, ZMod.card, Fintype.card_coe]
  exact uniform_of_cube (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨inj, card⟩))
    fun ω => rfl

/-- **Linearly independent linear forms in the coordinate digits are jointly uniform** (ours; release
`signIdentityEquivFinGt`). -/
theorem linearForms_own {p : ℕ} [Fact p.Prime] (ι : ℕ ↪ ℕ) {σ : Type} [Fintype σ] [DecidableEq σ]
    (a : σ → ℕ →₀ ZMod p) (h : LinearIndependent (ZMod p) a) :
    IsUniformLocal fun ω α => linearForm p ι (a α) ω := by
  classical
  let S : Finset ℕ := Finset.univ.biUnion fun α => (a α).support
  let A : Matrix σ S (ZMod p) := fun α l => a α l
  let R : (ℕ →₀ ZMod p) →ₗ[ZMod p] (S → ZMod p) :=
    { toFun := fun f l => f l, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hA : LinearIndependent (ZMod p) A := by
    refine h.map (f := R) (Submodule.disjoint_def.2 fun x hx hR => ?_)
    have sup : x ∈ Finsupp.supported (ZMod p) (ZMod p) (S : Set ℕ) :=
      (Submodule.span_le.2 (by
        rintro _ ⟨α, rfl⟩
        exact (Finsupp.mem_supported _ _).2 fun l hl =>
          Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨α, Finset.mem_univ _, hl⟩))) hx
    ext l
    by_cases hl : l ∈ S
    · exact congrFun (LinearMap.mem_ker.1 hR) ⟨l, hl⟩
    · exact Finsupp.notMem_support_iff.1 fun h' => hl ((Finsupp.mem_supported _ _).1 sup h')
  have e : (fun ω α => linearForm p ι (a α) ω) = fun ω => A.mulVec (fun l : S => coordVar p (ι l) ω) :=
    funext fun ω => funext fun α => by
      show (a α).sum (fun l c => c * coordVar p (ι l) ω) = ∑ l : S, a α l * coordVar p (ι l) ω
      rw [Finsupp.sum_of_support_subset (a α) (s := S)
        (fun l hl => Finset.mem_biUnion.2 ⟨α, Finset.mem_univ _, hl⟩) (fun l c => c * coordVar p (ι l) ω)
        (fun l _ => zero_mul _)]
      exact (Finset.sum_coe_sort S (fun l => a α l * coordVar p (ι l) ω)).symm
  rw [e]
  exact uniform_map (coordVec_uniform ι S) A.mulVec fun c => linear_fibres A.mulVecLin (mulVec_surj A hA) c

end OwnAbc.S07G1.DigitOwn

section Audit
open OwnAbc.S07G1.DigitOwn
#g1_direct conj_own uniform_map linear_fibres coordVec_uniform linearForms_own
#g1_proof conj_own uniform_map linear_fibres coordVec_uniform linearForms_own
end Audit
