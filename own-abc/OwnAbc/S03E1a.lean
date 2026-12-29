import OwnAbc.S03E1aWt
import OwnAbc.S03E1aDen
import OwnAbc.S03E1aProj

/-!
# Step 3, E1a: the monic equation (assembly)

Status: **ours** (Mathlib + release *statements*). `step3-math.md`, §4' (E1a) and §7.

Base change to `L = Frac K[S]` (`S03E1aDen`): the removed digits become `x_φ`, `U' = ι(U)` generates the unit ideal
(it holds the image of the kept-digit relation `R`), and `τ` becomes `τ' : L[x] → L[x][T]`, `τ'(x_v) = T_v + lower`.
The generic projection (`S03E1aProj`) gives `f₀, h_v ∈ U'` and the reduction
`SP^(s+1) ≤ span(X f₀, x^a + X h)·SP^s + Σ_{j ≤ s} SP^j`.

**Transport.** `Ψ : L[x][X] → B = L[x][X][T]` sends a coefficient `q` to `τ'(q)` and `X` to `X`. It maps `SP` into
`Fil(g)`, the generators `X f₀`, `x^a + X h` into `I + Fil(g − 1)` (as `τ'(x_v)^(a_v) − T_v^(a_v)` has weight
`< a_v u_v = g`), hence `SP^(s+1)` into `I + Fil((s+1)g − 1)`. The box powers `T_v^(a_v)` and `Z = O·X τ'(U')` lie in
`Ψ(SP) + Fil(g − 1)`, so `(span(T^a) + Z)^(s+1) ≤ I + Fil((s+1)g − 1)`. Since `U'` generates the unit ideal,
`X ∈ Fil(y)` for some `y`. The weight count (`monic_mem`) gives a monic `p ∈ I`, and clearing denominators
(`clear_den`) gives `M`.
-/

set_option maxSynthPendingDepth 3

noncomputable section

namespace OwnAbc.E1a
open MvPolynomial
open scoped Pointwise

section FilMore
variable {φ O : Type} [CommRing O] (u : φ → ℕ) (g : ℕ) (Z : Submodule O (MvPolynomial φ (Polynomial O)))

theorem pow_mem_fil {t : MvPolynomial φ (Polynomial O)} {y : ℕ} (ht : t ∈ Fil u g Z y) (n : ℕ) :
    t ^ n ∈ Fil u g Z (n * y) := by
  induction n with
  | zero => simpa using one_mem u g Z
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul]
    exact fil_mul u g Z _ _ (Submodule.mul_mem_mul ih ht)

theorem pow_sub_pow_mem {t r : MvPolynomial φ (Polynomial O)} {y : ℕ} (ht : t ∈ Fil u g Z y)
    (hr : r ∈ Fil u g Z (y - 1)) (n : ℕ) : (t + r) ^ n - t ^ n ∈ Fil u g Z (n * y - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (t + r) ^ (n + 1) - t ^ (n + 1) = ((t + r) ^ n - t ^ n) * (t + r) + t ^ n * r := by ring
    rw [e]
    refine Submodule.add_mem _ ?_ ?_
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · refine fil_mono u g Z ?_ (fil_mul u g Z _ _ (Submodule.mul_mem_mul ih
          (Submodule.add_mem _ ht (fil_mono u g Z (Nat.sub_le _ _) hr))))
        have : y ≤ n * y := Nat.le_mul_of_pos_left y hn
        rw [Nat.succ_mul]; omega
    · refine fil_mono u g Z ?_ (fil_mul u g Z _ _ (Submodule.mul_mem_mul (pow_mem_fil u g Z ht n) hr))
      rcases Nat.eq_zero_or_pos y with rfl | hy0
      · simp
      · rw [Nat.succ_mul]; omega

theorem pow_sup_le (hg : 0 < g) (T : Submodule O (MvPolynomial φ (Polynomial O)))
    (hT : ∀ k, T ^ k ≤ Fil u g Z (k * g)) (n : ℕ) :
    (T ⊔ Fil u g Z (g - 1)) ^ (n + 1) ≤ T ^ (n + 1) ⊔ Fil u g Z ((n + 1) * g - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hT1 : T ≤ Fil u g Z g := by simpa using hT 1
    have hm : g ≤ (n + 1) * g := Nat.le_mul_of_pos_left g (Nat.succ_pos n)
    have e : (n + 1 + 1) * g = (n + 1) * g + g := Nat.succ_mul _ _
    rw [pow_succ, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.sup_mul, Submodule.mul_sup, Submodule.mul_sup]
    refine sup_le (sup_le le_sup_left ?_) (sup_le ?_ ?_) <;> refine le_sup_of_le_right ?_
    · exact (mul_le_mul' (hT _) le_rfl).trans ((fil_mul u g Z _ _).trans (fil_mono u g Z (by omega)))
    · exact (mul_le_mul' le_rfl hT1).trans ((fil_mul u g Z _ _).trans (fil_mono u g Z (by omega)))
    · exact (fil_mul u g Z _ _).trans (fil_mono u g Z (by omega))

theorem exists_map_C_mem (q : MvPolynomial φ O) : ∃ y, MvPolynomial.map Polynomial.C q ∈ Fil u g Z y :=
  ⟨q.support.sup (Finsupp.weight u), map_C_mem u g Z fun _ hβ => Finset.le_sup hβ⟩

theorem X_mem_fil (v : φ) : (X v : MvPolynomial φ (Polynomial O)) ∈ Fil u g Z (u v) :=
  monomial_mem u g Z (β := Finsupp.single v 1) (by simp [Finsupp.weight_apply, Finsupp.sum_single_index])

end FilMore

section Transport
variable {K L φ : Type} [Field K] [Field L] [Algebra K L] [Fintype φ]
  (τ' : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L))

/-- Coefficients through `τ'`, into `B = L[x][X][T]`. -/
def Φ : MvPolynomial φ L →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (MvPolynomial.mapAlgHom (Polynomial.CAlgHom (R := L) (A := MvPolynomial φ L))).comp τ'

theorem Φ_apply (q : MvPolynomial φ L) : Φ τ' q = MvPolynomial.map Polynomial.C (τ' q) := rfl

/-- `Ψ : L[x][X] → B`, coefficients by `τ'`, `X ↦ X`. -/
def Ψ : Polynomial (MvPolynomial φ L) →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  Polynomial.eval₂AlgHom (Φ τ') (C Polynomial.X) fun _ => Commute.all _ _

theorem Ψ_C (q : MvPolynomial φ L) : Ψ τ' (Polynomial.C q) = Φ τ' q := by simp [Ψ]

theorem Ψ_monomial_one (q : MvPolynomial φ L) : Ψ τ' (Polynomial.monomial 1 q) = C Polynomial.X * Φ τ' q := by
  simp [Ψ, mul_comm]

/-- `q ↦ X τ'(q)`, `K`-linearly. -/
def Lq : MvPolynomial φ L →ₗ[K] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (LinearMap.mulLeft K (C Polynomial.X)).comp ((Φ τ').restrictScalars K).toLinearMap

/-- `Z = O·X τ'(U')`. -/
def Zs (U' : Submodule K (MvPolynomial φ L)) :
    Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) :=
  Submodule.span _ (U'.map (Lq (K := K) τ') : Set _)

theorem Zs_fg {U' : Submodule K (MvPolynomial φ L)} (hU : U'.FG) : (Zs τ' U').FG := by
  obtain ⟨S, hS⟩ := hU.map (Lq (K := K) τ')
  exact ⟨S, by rw [Zs, ← hS, Submodule.span_span_of_tower K]⟩

theorem mem_Zs {U' : Submodule K (MvPolynomial φ L)} {q : MvPolynomial φ L} (hq : q ∈ U') :
    C Polynomial.X * Φ τ' q ∈ Zs τ' U' :=
  Submodule.subset_span ⟨q, hq, rfl⟩

variable (u : φ → ℕ) (g : ℕ) (U' : Submodule K (MvPolynomial φ L)) (a : φ → ℕ)
  (hlead : ∀ v, ∀ β ∈ (τ' (X v) - X v).support, Finsupp.weight u β ≤ u v - 1)
include hlead

theorem Φ_X_sub_mem (v : φ) : Φ τ' (X v) - X v ∈ Fil u g (Zs τ' U') (u v - 1) := by
  have e : Φ τ' (X v) - X v = MvPolynomial.map Polynomial.C (τ' (X v) - X v) := by
    rw [Φ_apply, map_sub, MvPolynomial.map_X]
  rw [e]
  exact map_C_mem u g _ (hlead v)

theorem box_sub_mem (ha : ∀ v, a v * u v = g) (v : φ) :
    Φ τ' (X v) ^ a v - X v ^ a v ∈ Fil u g (Zs τ' U') (g - 1) := by
  have h := pow_sub_pow_mem u g _ (X_mem_fil u g _ v) (Φ_X_sub_mem τ' u g U' hlead v) (a v)
  rwa [add_sub_cancel, ha v] at h

theorem box_mem (ha : ∀ v, a v * u v = g) (v : φ) : Φ τ' (X v) ^ a v ∈ Fil u g (Zs τ' U') g := by
  have h1 := pow_mem_fil u g (Zs τ' U') (X_mem_fil u g _ v) (a v)
  rw [ha v] at h1
  have e : Φ τ' (X v) ^ a v = X v ^ a v + (Φ τ' (X v) ^ a v - X v ^ a v) := by ring
  rw [e]
  exact Submodule.add_mem _ h1 (fil_mono u g _ (Nat.sub_le _ _) (box_sub_mem τ' u g U' a hlead ha v))

theorem Ψ_SP (ha : ∀ v, a v * u v = g) {y : Polynomial (MvPolynomial φ L)} (hy : y ∈ SP U' a) :
    Ψ τ' y ∈ Fil u g (Zs τ' U') g := by
  obtain ⟨hy0, q, hq, e⟩ := SP_split hy
  rw [e, map_add, Ψ_C, Ψ_monomial_one]
  refine Submodule.add_mem _ ?_ (Z_le u g _ (mem_Zs τ' hq))
  have : Submodule.span K (Set.range fun v => (X v ^ a v : MvPolynomial φ L)) ≤
      ((Fil u g (Zs τ' U') g).restrictScalars K).comap ((Φ τ').restrictScalars K).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    show Φ τ' (X v ^ a v) ∈ Fil u g (Zs τ' U') g
    rw [map_pow]
    exact box_mem τ' u g U' a hlead ha v
  exact this hy0

theorem Ψ_SP_pow (ha : ∀ v, a v * u v = g) (n : ℕ) :
    Submodule.span L (SP U' a : Set (Polynomial (MvPolynomial φ L))) ^ n ≤
      ((Fil u g (Zs τ' U') (n * g)).restrictScalars L).comap (Ψ τ').toLinearMap := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    show Ψ τ' 1 ∈ Fil u g (Zs τ' U') (0 * g)
    rw [map_one, zero_mul]
    exact one_mem u g _
  | succ n ih =>
    have h1 : Submodule.span L (SP U' a : Set (Polynomial (MvPolynomial φ L))) ≤
        ((Fil u g (Zs τ' U') g).restrictScalars L).comap (Ψ τ').toLinearMap :=
      Submodule.span_le.2 fun y hy => Ψ_SP τ' u g U' a hlead ha hy
    rw [pow_succ, Submodule.mul_le]
    intro x hx y hy
    simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply]
    rw [map_mul, add_mul, one_mul]
    exact fil_mul u g _ _ _ (Submodule.mul_mem_mul (ih hx) (h1 hy))

variable (I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L))))

theorem Ψ_gens_le (ha : ∀ v, a v * u v = g) (f₀ : MvPolynomial φ L) (h : φ → MvPolynomial φ L)
    (hI0 : C Polynomial.X * Φ τ' f₀ ∈ I) (hIh : ∀ v, X v ^ a v + C Polynomial.X * Φ τ' (h v) ∈ I) :
    Submodule.span L (insert (Polynomial.monomial 1 f₀)
        (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ Fil u g (Zs τ' U') (g - 1)).restrictScalars L).comap
        (Ψ τ').toLinearMap := by
  rw [Submodule.span_le]
  rintro _ (rfl | ⟨v, rfl⟩)
  · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply]
    rw [Ψ_monomial_one]
    exact Submodule.mem_sup_left hI0
  · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply]
    rw [map_add, Ψ_C, Ψ_monomial_one, map_pow]
    have e : Φ τ' (X v) ^ a v + C Polynomial.X * Φ τ' (h v) =
        (X v ^ a v + C Polynomial.X * Φ τ' (h v)) + (Φ τ' (X v) ^ a v - X v ^ a v) := by ring
    rw [e]
    exact Submodule.add_mem_sup (hIh v) (box_sub_mem τ' u g U' a hlead ha v)

theorem Ψ_main (hg : 0 < g) (ha : ∀ v, a v * u v = g) (f₀ : MvPolynomial φ L) (h : φ → MvPolynomial φ L) (s : ℕ)
    (hI0 : C Polynomial.X * Φ τ' f₀ ∈ I) (hIh : ∀ v, X v ^ a v + C Polynomial.X * Φ τ' (h v) ∈ I)
    (hs : Submodule.span L (SP U' a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
        Submodule.span L (SP U' a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
      ⨆ j ≤ s, Submodule.span L (SP U' a : Set (Polynomial (MvPolynomial φ L))) ^ j) :
    Submodule.span L (SP U' a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ Fil u g (Zs τ' U') ((s + 1) * g - 1)).restrictScalars L).comap
        (Ψ τ').toLinearMap := by
  refine hs.trans (sup_le ?_ (iSup₂_le fun j hj => ?_))
  · rw [Submodule.mul_le]
    intro x hx y hy
    have hx' := Ψ_gens_le τ' u g U' a hlead I ha f₀ h hI0 hIh hx
    have hy' := Ψ_SP_pow τ' u g U' a hlead ha s hy
    simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply]
    rw [map_mul]
    have hm := sup_fil_mul u g (Zs τ' U') I (g - 1) (s * g) (Submodule.mul_mem_mul hx' hy')
    have hle : g - 1 + s * g ≤ (s + 1) * g - 1 := by rw [Nat.succ_mul]; omega
    exact (sup_le_sup_left (fil_mono u g (Zs τ' U') hle) (I.restrictScalars (MvPolynomial φ L))) hm
  · intro x hx
    have := Ψ_SP_pow τ' u g U' a hlead ha j hx
    refine Submodule.mem_sup_right (fil_mono u g _ ?_ this)
    have := Nat.mul_le_mul_right g hj
    rw [Nat.succ_mul]; omega

/-- **Transport**: the hypothesis of the weight count. -/
theorem transport (hg : 0 < g) (ha : ∀ v, a v * u v = g) (f₀ : MvPolynomial φ L) (h : φ → MvPolynomial φ L)
    (s : ℕ) (hI0 : C Polynomial.X * Φ τ' f₀ ∈ I) (hIh : ∀ v, X v ^ a v + C Polynomial.X * Φ τ' (h v) ∈ I)
    (hs : Submodule.span L (SP U' a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
        Submodule.span L (SP U' a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
      ⨆ j ≤ s, Submodule.span L (SP U' a : Set (Polynomial (MvPolynomial φ L))) ^ j) :
    Wb (Zs τ' U') a ^ (s + 1) ≤ I.restrictScalars (MvPolynomial φ L) ⊔ Fil u g (Zs τ' U') ((s + 1) * g - 1) := by
  set SPL := Submodule.span L (SP U' a : Set (Polynomial (MvPolynomial φ L)))
  set T : Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) :=
    Submodule.span _ (SPL.map (Ψ τ').toLinearMap : Set _)
  have hTpow : ∀ (M : Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L)))) (n : ℕ),
      SPL ^ n ≤ (M.restrictScalars L).comap (Ψ τ').toLinearMap → T ^ n ≤ M := by
    intro M n hM
    refine (Submodule.span_pow _ _).le.trans ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact hM hy
  have hT : ∀ y ∈ SPL, Ψ τ' y ∈ T := fun y hy => Submodule.subset_span (Submodule.mem_map_of_mem hy)
  have hWb : Wb (Zs τ' U') a ≤ T ⊔ Fil u g (Zs τ' U') (g - 1) := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨v, rfl⟩
      have e : (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L))) =
          Ψ τ' (Polynomial.C (X v ^ a v)) - (Φ τ' (X v) ^ a v - X v ^ a v) := by
        rw [Ψ_C, map_pow]; ring
      show (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L))) ∈ (T ⊔ Fil u g (Zs τ' U') (g - 1) : Submodule _ _)
      rw [e]
      exact Submodule.sub_mem_sup (hT _ (Submodule.subset_span (Submodule.mem_sup_left
        (Submodule.subset_span ⟨v, rfl⟩)))) (box_sub_mem τ' u g U' a hlead ha v)
    · rintro _ ⟨q, hq, rfl⟩
      refine Submodule.mem_sup_left ?_
      have e : Lq (K := K) τ' q = Ψ τ' (Polynomial.monomial 1 q) := by rw [Ψ_monomial_one]; rfl
      rw [e]
      exact hT _ (Submodule.subset_span (Submodule.mem_sup_right
        (Submodule.mem_map_of_mem (f := (Polynomial.monomial 1).restrictScalars K) hq)))
  calc Wb (Zs τ' U') a ^ (s + 1) ≤ (T ⊔ Fil u g (Zs τ' U') (g - 1)) ^ (s + 1) := pow_le_pow_left' hWb _
    _ ≤ T ^ (s + 1) ⊔ Fil u g (Zs τ' U') ((s + 1) * g - 1) :=
      pow_sup_le u g _ hg T (fun k => hTpow _ k (Ψ_SP_pow τ' u g U' a hlead ha k)) s
    _ ≤ _ := sup_le (hTpow _ _ (Ψ_main τ' u g U' a hlead I hg ha f₀ h s hI0 hIh hs)) le_sup_right

omit hlead in
/-- `X ∈ Fil(y)` once `U'` generates the unit ideal. -/
theorem X_mem (hU : Ideal.span (U' : Set (MvPolynomial φ L)) = ⊤) :
    ∃ y, (C Polynomial.X : MvPolynomial φ (Polynomial (MvPolynomial φ L))) ∈ Fil u g (Zs τ' U') y := by
  let J : Ideal (MvPolynomial φ L) :=
    { carrier := {q | ∃ y, C Polynomial.X * Φ τ' q ∈ Fil u g (Zs τ' U') y}
      add_mem' := by
        rintro q q' ⟨y, hy⟩ ⟨y', hy'⟩
        refine ⟨y + y', ?_⟩
        rw [map_add, mul_add]
        exact Submodule.add_mem _ (fil_mono u g _ (Nat.le_add_right _ _) hy)
          (fil_mono u g _ (Nat.le_add_left _ _) hy')
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c q ⟨y, hy⟩
        obtain ⟨y', hy'⟩ := exists_map_C_mem u g (Zs τ' U') (τ' c)
        refine ⟨y' + y, ?_⟩
        have e : C Polynomial.X * Φ τ' (c • q) = Φ τ' c * (C Polynomial.X * Φ τ' q) := by
          rw [smul_eq_mul, map_mul]; ring
        rw [e]
        exact fil_mul u g _ _ _ (Submodule.mul_mem_mul hy' hy) }
  have hle : Ideal.span (U' : Set (MvPolynomial φ L)) ≤ J :=
    Ideal.span_le.2 fun q hq => ⟨g, Z_le u g _ (mem_Zs τ' hq)⟩
  obtain ⟨y, hy⟩ : (1 : MvPolynomial φ L) ∈ J := hle (hU ▸ Submodule.mem_top)
  exact ⟨y, by simpa using hy⟩

end Transport

section Main
variable {σ φ K : Type} [Field K] (f : φ ↪ σ)

/-- `τ` over `L`: `τ'(x_v) = ι(τ(x_{f v}))`. -/
def τL (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) :
    MvPolynomial φ (Lf f K) →ₐ[Lf f K] MvPolynomial φ (MvPolynomial φ (Lf f K)) :=
  aeval fun v => MvPolynomial.map (ι f).toRingHom (τ (X (f v)))

theorem τL_ι (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (hbase : ∀ v ∉ Set.range f, τ (X v) = C (X v)) (Q : MvPolynomial σ K) :
    τL f τ (ι f Q) = MvPolynomial.map (ι f).toRingHom (τ Q) := by
  have key : ((τL f τ).toRingHom.comp (ι f).toRingHom) = (MvPolynomial.map (ι f).toRingHom).comp τ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      show τL f τ (ι f (algebraMap K _ r)) = MvPolynomial.map (ι f).toRingHom (τ (algebraMap K _ r))
      rw [AlgHom.commutes, AlgHom.commutes, IsScalarTower.algebraMap_apply K (Lf f K), AlgHom.commutes]
      rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply (R := K) (σ := φ), MvPolynomial.map_C]
      show _ = C (ι f (algebraMap K _ r))
      rw [AlgHom.commutes, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply]
    · intro s
      show τL f τ (ι f (X s)) = MvPolynomial.map (ι f).toRingHom (τ (X s))
      by_cases hs : s ∈ Set.range f
      · obtain ⟨v, rfl⟩ := hs
        rw [ι_X_f]
        exact aeval_X _ _
      · rw [ι_X_kept f hs, hbase s hs, MvPolynomial.map_C]
        show aeval _ (C _) = _
        rw [aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
        show C (C _) = C (ι f (X s))
        rw [ι_X_kept f hs]
  exact DFunLike.congr_fun key Q

open Arithmetic.WittCoordinateVanishing

/-- **E1a, ours.** -/
theorem e1a_own : ArithmeticCondition_50 := by
  intro hdep hnorm σ φ K _ _ _ _ w f τ U a γ g hF
  classical
  obtain ⟨⟨hbase, hlead, -⟩, hfg, -, hlt, hbox, R, hR, hR0, hRs⟩ := hF
  have hg : 0 < g := lt_of_le_of_lt (Nat.zero_le _) hlt
  have ha : ∀ v, a v ≠ 0 := fun v h => by have := hbox v; rw [h, zero_mul] at this; omega
  set U' : Submodule K (MvPolynomial φ (Lf f K)) := U.map (ι f).toLinearMap
  obtain ⟨f₁, hf₁, h₁, s, hh₁, hs⟩ := proj_SP (K := K) (L := Lf f K) hdep hnorm U' (hfg.map _) a ha
  obtain ⟨f₀, hf₀, rfl⟩ := Submodule.mem_map.1 hf₁
  choose h hh hhe using fun v => Submodule.mem_map.1 (hh₁ v)
  have hh₁' : h₁ = fun v => ι f (h v) := funext fun v => (hhe v).symm
  subst hh₁'
  set τ' := τL f τ
  have hlift : ∀ Q, ιT f (mvPolynomialPolynomial_4 τ Q) = C Polynomial.X * Φ τ' (ι f Q) := by
    intro Q
    show MvPolynomial.map _ (C Polynomial.X * MvPolynomial.map Polynomial.C (τ Q)) = _
    rw [Φ_apply, τL_ι f τ hbase, map_mul, MvPolynomial.map_C, MvPolynomial.map_map, MvPolynomial.map_map]
    congr 2
    · exact Polynomial.map_X _
    · rw [show (Polynomial.mapRingHom (ι f).toRingHom).comp Polynomial.C = Polynomial.C.comp (ι f).toRingHom from
        RingHom.ext fun x => Polynomial.map_C _]
  have hlead' : ∀ v, ∀ β ∈ (τ' (X v) - X v).support, Finsupp.weight (w ∘ f) β ≤ (w ∘ f) v - 1 := by
    intro v β hβ
    have e : τ' (X v) - X v = MvPolynomial.map (ι f).toRingHom (τ (X (f v)) - X v) := by
      rw [map_sub, MvPolynomial.map_X]
      exact congrArg (· - X v) (aeval_X _ _)
    rw [e] at hβ
    have := hlead v β (MvPolynomial.support_map_subset _ _ hβ)
    simp only [Function.comp_apply]
    omega
  have hU : Ideal.span (U' : Set (MvPolynomial φ (Lf f K))) = ⊤ := by
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (isUnit_ι f hR0 hRs)
    rw [Submodule.map_coe, AlgHom.coe_toLinearMap, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ hR
  let G : Set (MvPolynomial φ (Polynomial (MvPolynomial σ K))) :=
    insert (mvPolynomialPolynomial_4 τ f₀) (Set.range fun v => X v ^ a v + mvPolynomialPolynomial_4 τ (h v))
  set I := Ideal.span (ιT f '' G)
  have hI0 : C Polynomial.X * Φ τ' (ι f f₀) ∈ I := by
    rw [← hlift]
    exact Ideal.subset_span ⟨_, Set.mem_insert _ _, rfl⟩
  have hIh : ∀ v, X v ^ a v + C Polynomial.X * Φ τ' (ι f (h v)) ∈ I := by
    intro v
    have e : ιT f (X v ^ a v + mvPolynomialPolynomial_4 τ (h v)) = X v ^ a v + C Polynomial.X * Φ τ' (ι f (h v)) := by
      rw [map_add, hlift, map_pow]
      congr 2
      exact MvPolynomial.map_X _ _
    rw [← e]
    exact Ideal.subset_span ⟨_, Set.mem_insert_of_mem _ ⟨v, rfl⟩, rfl⟩
  obtain ⟨p, hp, hpI⟩ := monic_mem (w ∘ f) g (Zs τ' U') a s I hg hbox (Zs_fg τ' (hfg.map _))
    (transport τ' (w ∘ f) g U' a hlead' I hg hbox _ _ s hI0 hIh hs) (X_mem τ' (w ∘ f) g U' hU)
  obtain ⟨M, hM0, hMs, hMI⟩ := clear_den f G p hp hpI
  exact ⟨f₀, hf₀, h, M, hh, hM0, hMs, hMI⟩

end Main

end OwnAbc.E1a
