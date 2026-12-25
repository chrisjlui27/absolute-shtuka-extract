import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# The group-ring case of the ℓ-adic Bini lemma at ℓ = 2

Machine check of §4 of `research/bini-literature/bini-literature-memo.md`.

**Claim.** If `2^k·⟨N⟩ ≤ B^{⊗n} ⊗ ⟨2^k⟩` over `ℤ₂`, where `B` is the structure tensor of
`ℤ₂[C₂]`, then `N ≤ 3·2^k·#{a ∈ {0,1}^n : |a| ≤ (n+k)/3}`.

The proof has three parts.

* `card_le_of_sliceDecomp_diag`: over a ring in which any two elements are comparable for
  divisibility, `π·⟨N⟩` with `π ≠ 0` is not a sum of fewer than `N` slices.
* `Bn_support`: modulo `2^(k+1)`, in the basis `y^a` (`y = x − 1`, `y² = −2y`), an entry
  `(a, b, c)` of `B^{⊗n}` is nonzero only if `|a|`, `|b|` or `n − |c|` is at most `(n+k)/3`.
* Slices pass to restrictions (`SliceDecomp.of_restricts`), and a tensor whose support is
  covered by three families of coordinate slabs is a sum of that many slices
  (`sliceDecomp_of_cover`).

Main results: `bini_zmod` (modulo `2^(k+1)`), `bini_padic` (over `ℤ₂`), `bini_int` (over `ℤ`).
-/

open Finset

namespace BiniGroupRing

section General

variable {R : Type*} [CommRing R]
variable {X Y Z X' Y' Z' : Type*}

/-- `T'` is a restriction of `T`: `T' = (α ⊗ β ⊗ γ) T`. -/
def Restricts [Fintype X] [Fintype Y] [Fintype Z]
    (T' : X' → Y' → Z' → R) (T : X → Y → Z → R) : Prop :=
  ∃ (α : X' → X → R) (β : Y' → Y → R) (γ : Z' → Z → R),
    ∀ x' y' z', T' x' y' z' = ∑ x, ∑ y, ∑ z, α x' x * β y' y * γ z' z * T x y z

/-- `T` is a sum of slices: `|I|` slices along the first leg, `|J|` along the second,
`|L|` along the third. Its slice rank is at most `|I| + |J| + |L|`. -/
def SliceDecomp (T : X → Y → Z → R) (I J L : Type*) [Fintype I] [Fintype J] [Fintype L] :
    Prop :=
  ∃ (u : I → X → R) (M : I → Y → Z → R) (v : J → Y → R) (M' : J → X → Z → R)
    (w : L → Z → R) (M'' : L → X → Y → R),
    ∀ x y z, T x y z =
      ∑ i, u i x * M i y z + ∑ j, v j y * M' j x z + ∑ l, w l z * M'' l x y

/-- The tensor `T ⊗ ⟨r⟩` (direct sum of `r` copies of `T`). -/
def tensorUnit (T : X → Y → Z → R) (r : ℕ) :
    X × Fin r → Y × Fin r → Z × Fin r → R :=
  fun p q s => if p.2 = q.2 ∧ q.2 = s.2 then T p.1 q.1 s.1 else 0

/-- The scaled unit tensor `π·⟨X⟩`. -/
def diag (X : Type*) [DecidableEq X] (π : R) : X → X → X → R :=
  fun x y z => if x = y ∧ y = z then π else 0

/-! ### Slices pass to restrictions -/

private lemma sum3_slice {I : Type*} [Fintype I] [Fintype X] [Fintype Y] [Fintype Z]
    (a : X → R) (b : Y → R) (c : Z → R) (u : I → X → R) (M : I → Y → Z → R) :
    ∑ x, ∑ y, ∑ z, a x * b y * c z * ∑ i, u i x * M i y z =
      ∑ i, (∑ x, a x * u i x) * ∑ y, ∑ z, b y * c z * M i y z := by
  have h1 : ∀ i, (∑ x, a x * u i x) * ∑ y, ∑ z, b y * c z * M i y z =
      ∑ x, ∑ y, ∑ z, a x * b y * c z * (u i x * M i y z) := by
    intro i
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset I))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset I))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset I))]

theorem SliceDecomp.of_restricts [Fintype X] [Fintype Y] [Fintype Z]
    {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
    {T : X → Y → Z → R} {T' : X' → Y' → Z' → R}
    (hT : SliceDecomp T I J L) (h : Restricts T' T) : SliceDecomp T' I J L := by
  obtain ⟨u, M, v, M', w, M'', hT⟩ := hT
  obtain ⟨α, β, γ, h⟩ := h
  refine ⟨fun i x' => ∑ x, α x' x * u i x,
    fun i y' z' => ∑ y, ∑ z, β y' y * γ z' z * M i y z,
    fun j y' => ∑ y, β y' y * v j y,
    fun j x' z' => ∑ x, ∑ z, α x' x * γ z' z * M' j x z,
    fun l z' => ∑ z, γ z' z * w l z,
    fun l x' y' => ∑ x, ∑ y, α x' x * β y' y * M'' l x y, ?_⟩
  intro x' y' z'
  rw [h x' y' z']
  simp_rw [hT, mul_add, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · exact sum3_slice (α x') (β y') (γ z') u M
    · -- second leg: bring `y` to the front
      have := sum3_slice (β y') (α x') (γ z') v M'
      rw [← this, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun z _ => ?_
      ring
  · -- third leg: bring `z` to the front
    have := sum3_slice (γ z') (α x') (β y') w M''
    rw [← this]
    calc ∑ x, ∑ y, ∑ z, α x' x * β y' y * γ z' z * ∑ l, w l z * M'' l x y
        = ∑ x, ∑ z, ∑ y, α x' x * β y' y * γ z' z * ∑ l, w l z * M'' l x y :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ z, ∑ x, ∑ y, α x' x * β y' y * γ z' z * ∑ l, w l z * M'' l x y :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ =>
            Finset.sum_congr rfl fun y _ => ?_
          ring

/-! ### A covered support gives slices -/

private lemma sum_subtype_indicator [DecidableEq X] (P : X → Prop) [DecidablePred P]
    [Fintype {x // P x}]
    (x : X) (f : X → R) :
    ∑ i : {x // P x}, (if x = i.1 then 1 else 0) * f i.1 = if P x then f x else 0 := by
  split_ifs with hx
  · rw [Finset.sum_eq_single (⟨x, hx⟩ : {x // P x})]
    · simp
    · intro b _ hb
      have : x ≠ b.1 := fun h => hb (Subtype.ext h.symm)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun i _ => ?_
    have : x ≠ i.1 := fun h => hx (h ▸ i.2)
    simp [this]

theorem sliceDecomp_of_cover [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (T : X → Y → Z → R) (P₁ : X → Prop) (P₂ : Y → Prop) (P₃ : Z → Prop)
    [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃]
    [Fintype {x // P₁ x}] [Fintype {y // P₂ y}] [Fintype {z // P₃ z}]
    (h : ∀ x y z, T x y z ≠ 0 → P₁ x ∨ P₂ y ∨ P₃ z) :
    SliceDecomp T {x // P₁ x} {y // P₂ y} {z // P₃ z} := by
  refine ⟨fun i x => if x = i.1 then 1 else 0, fun i y z => T i.1 y z,
    fun j y => if y = j.1 then 1 else 0, fun j x z => if P₁ x then 0 else T x j.1 z,
    fun l z => if z = l.1 then 1 else 0,
    fun l x y => if P₁ x ∨ P₂ y then 0 else T x y l.1, ?_⟩
  intro x y z
  rw [sum_subtype_indicator P₁ x (fun x => T x y z),
    sum_subtype_indicator P₂ y (fun y => if P₁ x then 0 else T x y z),
    sum_subtype_indicator P₃ z (fun z => if P₁ x ∨ P₂ y then 0 else T x y z)]
  have h0 : ¬P₁ x → ¬P₂ y → ¬P₃ z → T x y z = 0 := by
    intro h1 h2 h3
    by_contra hne
    rcases h x y z hne with h' | h' | h'
    · exact h1 h'
    · exact h2 h'
    · exact h3 h'
  by_cases h1 : P₁ x <;> by_cases h2 : P₂ y <;> by_cases h3 : P₃ z <;>
    simp [h1, h2, h3, h0]

/-! ### Elimination over a ring with comparable divisibility -/

/-- Any two elements are comparable for divisibility (a chain ring). -/
def DvdChain (R : Type*) [CommRing R] : Prop := ∀ a b : R, a ∣ b ∨ b ∣ a

private lemma exists_min_dvd (hR : DvdChain R) {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (c : ι → R) : ∃ x₀ ∈ S, ∀ x ∈ S, c x₀ ∣ c x := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp, by simp⟩
  | cons a s ha hs ih =>
    obtain ⟨x₀, hx₀, hmin⟩ := ih
    rcases hR (c a) (c x₀) with h | h
    · refine ⟨a, by simp, ?_⟩
      intro x hx
      rcases Finset.mem_cons.1 hx with rfl | hx
      · exact dvd_rfl
      · exact h.trans (hmin x hx)
    · refine ⟨x₀, by simp [hx₀], ?_⟩
      intro x hx
      rcases Finset.mem_cons.1 hx with rfl | hx
      · exact h
      · exact hmin x hx

/-- Echelon form: `s` vectors have annihilators `h x`, one for each `x` outside a pivot set
`P` of size at most `s`, with `h x` equal to `1` at `x` and `0` at the other non-pivots. -/
private lemma exists_echelon (hR : DvdChain R) [Fintype X] [DecidableEq X] :
    ∀ (s : ℕ) (u : Fin s → X → R), ∃ (P : Finset X) (h : X → X → R), P.card ≤ s ∧
      ∀ x ∉ P, (∀ i, ∑ t, h x t * u i t = 0) ∧ h x x = 1 ∧ ∀ t ∉ P, t ≠ x → h x t = 0 := by
  intro s
  induction s with
  | zero =>
    intro u
    refine ⟨∅, fun x t => if t = x then 1 else 0, by simp, ?_⟩
    intro x _
    refine ⟨fun i => i.elim0, by simp, ?_⟩
    intro t _ htx
    simp [htx]
  | succ s ih =>
    intro u
    obtain ⟨P, h, hcard, hP⟩ := ih (fun i => u i.castSucc)
    by_cases hne : (Pᶜ).Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ :=
        exists_min_dvd hR Pᶜ hne (fun x => ∑ t, h x t * u (Fin.last s) t)
      have hx₀P : x₀ ∉ P := Finset.mem_compl.1 hx₀
      choose! r hr using hmin
      refine ⟨insert x₀ P, fun x t => h x t - r x * h x₀ t, ?_, ?_⟩
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hcard)
      · intro x hx
        have hxP : x ∉ P := fun hh => hx (Finset.mem_insert_of_mem hh)
        have hxx₀ : x ≠ x₀ := fun hh => hx (hh ▸ Finset.mem_insert_self _ _)
        refine ⟨?_, ?_, ?_⟩
        · intro i
          have hsplit : ∑ t, (h x t - r x * h x₀ t) * u i t =
              ∑ t, h x t * u i t - r x * ∑ t, h x₀ t * u i t := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun t _ => ?_
            ring
          rw [hsplit]
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [hr x (Finset.mem_compl.2 hxP)]
            ring
          · rw [(hP x hxP).1 j, (hP x₀ hx₀P).1 j]
            ring
        · show h x x - r x * h x₀ x = 1
          rw [(hP x hxP).2.1, (hP x₀ hx₀P).2.2 x hxP hxx₀]
          ring
        · intro t ht htx
          have htP : t ∉ P := fun hh => ht (Finset.mem_insert_of_mem hh)
          have htx₀ : t ≠ x₀ := fun hh => ht (hh ▸ Finset.mem_insert_self _ _)
          show h x t - r x * h x₀ t = 0
          rw [(hP x hxP).2.2 t htP htx, (hP x₀ hx₀P).2.2 t htP htx₀]
          ring
    · refine ⟨P, h, hcard.trans (Nat.le_succ s), ?_⟩
      intro x hx
      exact absurd ⟨x, Finset.mem_compl.2 hx⟩ hne

/-- A family of vectors indexed by `ι` has a common annihilator `g` that equals `1` on a set
`Q` of at least `|X| − |ι|` coordinates. -/
theorem exists_annihilator (hR : DvdChain R) [Fintype X] [DecidableEq X]
    {ι : Type*} [Fintype ι] (u : ι → X → R) :
    ∃ (g : X → R) (Q : Finset X), (∀ i, ∑ t, g t * u i t = 0) ∧ (∀ x ∈ Q, g x = 1) ∧
      Fintype.card X ≤ Fintype.card ι + Q.card := by
  classical
  let e := Fintype.equivFin ι
  obtain ⟨P, h, hcard, hP⟩ := exists_echelon hR (Fintype.card ι) (fun i => u (e.symm i))
  refine ⟨fun t => ∑ x ∈ Pᶜ, h x t, Pᶜ, ?_, ?_, ?_⟩
  · intro i
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x hx => ?_
    have := (hP x (Finset.mem_compl.1 hx)).1 (e i)
    simpa using this
  · intro x hx
    have hxP : x ∉ P := Finset.mem_compl.1 hx
    show ∑ x' ∈ Pᶜ, h x' x = 1
    rw [Finset.sum_eq_single x]
    · exact (hP x hxP).2.1
    · intro b hb hbx
      exact (hP b (Finset.mem_compl.1 hb)).2.2 x hxP (Ne.symm hbx)
    · intro hh
      exact absurd hx hh
  · have := Finset.card_add_card_compl P
    omega

/-! ### Slice rank of a scaled unit tensor -/

private lemma sum_sum_diag [Fintype X] [DecidableEq X] (π : R) (g₁ g₂ : X → R) (z : X) :
    ∑ x, ∑ y, g₁ x * g₂ y * diag X π x y z = g₁ z * g₂ z * π := by
  rw [Finset.sum_eq_single z]
  · rw [Finset.sum_eq_single z]
    · simp [diag]
    · intro b _ hb
      simp [diag, hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : b = y
    · subst hy
      simp [diag, hb]
    · simp [diag, hy]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Slice rank of `π·⟨N⟩` is `N`** over a chain ring, for `π ≠ 0`. -/
theorem card_le_of_sliceDecomp_diag (hR : DvdChain R) [Fintype X] [DecidableEq X]
    {I J L : Type*} [Fintype I] [Fintype J] [Fintype L] (π : R) (hπ : π ≠ 0)
    (hT : SliceDecomp (diag X π) I J L) :
    Fintype.card X ≤ Fintype.card I + Fintype.card J + Fintype.card L := by
  classical
  obtain ⟨u, M, v, M', w, M'', hT⟩ := hT
  obtain ⟨g₁, Q₁, hg₁, hQ₁, hc₁⟩ := exists_annihilator hR u
  obtain ⟨g₂, Q₂, hg₂, hQ₂, hc₂⟩ := exists_annihilator hR
    (Sum.elim v (fun l y => ∑ x, g₁ x * M'' l x y) : J ⊕ L → X → R)
  have hzero : ∀ z, g₁ z * g₂ z * π = 0 := by
    intro z
    rw [← sum_sum_diag π g₁ g₂ z]
    simp_rw [hT, mul_add, Finset.sum_add_distrib]
    have e1 : ∑ x, ∑ y, g₁ x * g₂ y * ∑ i, u i x * M i y z = 0 := by
      have : ∀ x, ∑ y, g₁ x * g₂ y * ∑ i, u i x * M i y z =
          ∑ i, (g₁ x * u i x) * ∑ y, g₂ y * M i y z := by
        intro x
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
        ring
      simp_rw [this]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_mul, hg₁ i, zero_mul]
    have e2 : ∑ x, ∑ y, g₁ x * g₂ y * ∑ j, v j y * M' j x z = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have : ∑ y, g₁ x * g₂ y * ∑ j, v j y * M' j x z =
          ∑ j, (∑ y, g₂ y * v j y) * (g₁ x * M' j x z) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
        ring
      rw [this]
      refine Finset.sum_eq_zero fun j _ => ?_
      have := hg₂ (Sum.inl j)
      simp only [Sum.elim_inl] at this
      rw [this, zero_mul]
    have e3 : ∑ x, ∑ y, g₁ x * g₂ y * ∑ l, w l z * M'' l x y = 0 := by
      have key : ∀ l, ∑ x, ∑ y, g₁ x * g₂ y * (w l z * M'' l x y) = 0 := by
        intro l
        have hl := hg₂ (Sum.inr l)
        simp only [Sum.elim_inr] at hl
        have : w l z * ∑ y, g₂ y * ∑ x, g₁ x * M'' l x y =
            ∑ x, ∑ y, g₁ x * g₂ y * (w l z * M'' l x y) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          ring
        rw [← this, hl, mul_zero]
      simp_rw [Finset.mul_sum]
      rw [(Finset.sum_congr rfl fun x _ => Finset.sum_comm :
          ∑ x, ∑ y, ∑ l, g₁ x * g₂ y * (w l z * M'' l x y) =
            ∑ x, ∑ l, ∑ y, g₁ x * g₂ y * (w l z * M'' l x y)), Finset.sum_comm]
      exact Finset.sum_eq_zero fun l _ => key l
    rw [e1, e2, e3]
    ring
  have hdisj : Disjoint Q₁ Q₂ := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    have := hzero z
    rw [hQ₁ z h1, hQ₂ z h2] at this
    exact hπ (by simpa using this)
  have hle : Q₁.card + Q₂.card ≤ Fintype.card X := by
    have h1 := Finset.card_le_univ (Q₁ ∪ Q₂)
    have h2 := Finset.card_union_eq_card_add_card.2 hdisj
    omega
  have hsum : Fintype.card (J ⊕ L) = Fintype.card J + Fintype.card L := Fintype.card_sum
  omega

/-! ### Ring maps -/

theorem Restricts.map {S : Type*} [CommRing S] [Fintype X] [Fintype Y] [Fintype Z]
    (f : S →+* R) {T : X → Y → Z → S} {T' : X' → Y' → Z' → S} (h : Restricts T' T) :
    Restricts (fun x y z => f (T' x y z)) (fun x y z => f (T x y z)) := by
  obtain ⟨α, β, γ, h⟩ := h
  refine ⟨fun a b => f (α a b), fun a b => f (β a b), fun a b => f (γ a b), ?_⟩
  intro x' y' z'
  simp only [h, map_sum, map_mul]

end General

/-! ### The group ring `ℤ[C₂]` and its tensor powers -/

/-- Structure tensor of `R[C₂]` in the basis `1, y` with `y = x − 1`, so `y² = −2y`.
`false` is `1` and `true` is `y`. -/
def B1 (R : Type*) [CommRing R] : Bool → Bool → Bool → R
  | false, false, false => 1
  | false, true, true => 1
  | true, false, true => 1
  | true, true, true => -2
  | _, _, _ => 0

/-- Structure tensor of `R[C₂]` in the group basis `1, x`. -/
def G1 (R : Type*) [CommRing R] : Bool → Bool → Bool → R :=
  fun g h c => if xor g h = c then 1 else 0

/-- `B^{⊗n}`: the `n`-th Kronecker power of `B1`, in the basis `y^a`, `a ∈ {0,1}^n`. -/
def Bn (R : Type*) [CommRing R] (n : ℕ) :
    (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) → R :=
  fun a b c => ∏ i, B1 R (a i) (b i) (c i)

/-- Hamming weight. -/
def wt {n : ℕ} (a : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => a i = true).card

/-- Number of zeros. -/
def cowt {n : ℕ} (a : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => a i = false).card

/-- The number of `a ∈ {0,1}^n` of weight at most `m`. -/
def lowCount (n m : ℕ) : ℕ := (Finset.univ.filter fun a : Fin n → Bool => wt a ≤ m).card

/-- `B1` and `G1` are the same tensor over `ℤ` up to a unimodular change of basis
(`y = x − 1`). -/
theorem B1_restricts_G1 : Restricts (B1 ℤ) (G1 ℤ) := by
  refine ⟨fun a g => if a then (if g then 1 else -1) else (if g then 0 else 1),
    fun a g => if a then (if g then 1 else -1) else (if g then 0 else 1),
    fun c l => if c then (if l then 1 else 0) else 1, ?_⟩
  intro a b c
  cases a <;> cases b <;> cases c <;> simp [B1, G1]

theorem G1_restricts_B1 : Restricts (G1 ℤ) (B1 ℤ) := by
  refine ⟨fun g a => if g then 1 else (if a then 0 else 1),
    fun g a => if g then 1 else (if a then 0 else 1),
    fun l c => if l then (if c then 1 else 0) else (if c then -1 else 1), ?_⟩
  intro a b c
  cases a <;> cases b <;> cases c <;> simp [B1, G1]

section Support

variable {R : Type*} [CommRing R]

lemma B1_eq (x y z : Bool) :
    B1 R x y z = if z = (x || y) then (if (x && y) = true then -2 else 1) else 0 := by
  cases x <;> cases y <;> cases z <;> simp [B1]

/-- `y^a · y^b = (−2)^{|a ∧ b|} · y^{a ∨ b}`. -/
lemma Bn_eq (n : ℕ) (a b c : Fin n → Bool) :
    Bn R n a b c = if ∀ i, c i = (a i || b i) then
      (-2 : R) ^ (Finset.univ.filter fun i => (a i && b i) = true).card else 0 := by
  unfold Bn
  split_ifs with h
  · have : ∀ i, B1 R (a i) (b i) (c i) = if (a i && b i) = true then -2 else 1 := by
      intro i
      rw [B1_eq, if_pos (h i)]
    simp_rw [this]
    rw [Finset.prod_ite]
    simp
  · push Not at h
    obtain ⟨i, hi⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [B1_eq, if_neg hi]

lemma weight_identity (n : ℕ) (a b c : Fin n → Bool) (h : ∀ i, c i = (a i || b i)) :
    wt a + wt b + cowt c = n + (Finset.univ.filter fun i => (a i && b i) = true).card := by
  unfold wt cowt
  simp_rw [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  trans ∑ i : Fin n, (1 + if (a i && b i) = true then 1 else 0)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [h i]
    cases a i <;> cases b i <;> simp
  · rw [Finset.sum_add_distrib]
    simp

end Support

lemma two_pow_succ_eq_zero (k : ℕ) : (2 : ZMod (2 ^ (k + 1))) ^ (k + 1) = 0 := by
  have := ZMod.natCast_self (2 ^ (k + 1))
  push_cast at this
  exact this

lemma two_pow_ne_zero' (k : ℕ) : (2 : ZMod (2 ^ (k + 1))) ^ k ≠ 0 := by
  intro h
  have h' : ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) = 0 := by
    push_cast
    exact h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by positivity) h'
  have : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)
  omega

/-- **Step 2.** Modulo `2^(k+1)` a nonzero entry `(a, b, c)` of `B^{⊗n}` has `|a|`, `|b|` or
`n − |c|` at most `(n+k)/3`. -/
theorem Bn_support (n k : ℕ) (a b c : Fin n → Bool)
    (h : Bn (ZMod (2 ^ (k + 1))) n a b c ≠ 0) :
    wt a ≤ (n + k) / 3 ∨ wt b ≤ (n + k) / 3 ∨ cowt c ≤ (n + k) / 3 := by
  rw [Bn_eq] at h
  by_cases hc : ∀ i, c i = (a i || b i)
  · rw [if_pos hc] at h
    have hw := weight_identity n a b c hc
    set j := (Finset.univ.filter fun i => (a i && b i) = true).card with hj
    have hjk : j ≤ k := by
      by_contra hlt
      push_neg at hlt
      apply h
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
      have hd' : j = (k + 1) + d := hd
      rw [hd', neg_pow, pow_add (2 : ZMod (2 ^ (k + 1))), two_pow_succ_eq_zero]
      ring
    omega
  · rw [if_neg hc] at h
    exact absurd rfl h

/-- `ZMod (2^m)` is a chain ring. -/
theorem dvdChain_zmod_two_pow (m : ℕ) : DvdChain (ZMod (2 ^ m)) := by
  have key : ∀ a : ZMod (2 ^ m), ∃ j : ℕ, ∃ u : ZMod (2 ^ m), IsUnit u ∧ a = 2 ^ j * u := by
    intro a
    have : NeZero (2 ^ m) := ⟨by positivity⟩
    by_cases ha : a.val = 0
    · refine ⟨m, 1, isUnit_one, ?_⟩
      have h0 : a = 0 := (ZMod.val_eq_zero a).1 ha
      have : (2 : ZMod (2 ^ m)) ^ m = 0 := by
        have := ZMod.natCast_self (2 ^ m)
        push_cast at this
        exact this
      rw [h0, this, zero_mul]
    · obtain ⟨j, t, ht, hval⟩ := Nat.exists_eq_two_pow_mul_odd ha
      refine ⟨j, (t : ZMod (2 ^ m)), ?_, ?_⟩
      · rw [ZMod.isUnit_iff_coprime]
        exact Nat.Coprime.pow_right m ht.coprime_two_right
      · have := ZMod.natCast_zmod_val a
        rw [← this, hval]
        push_cast
        ring
  intro a b
  obtain ⟨i, u, hu, rfl⟩ := key a
  obtain ⟨j, v, hv, rfl⟩ := key b
  rcases le_total i j with hij | hij
  · left
    rw [hu.mul_right_dvd]
    exact Dvd.dvd.mul_right (pow_dvd_pow 2 hij) v
  · right
    rw [hv.mul_right_dvd]
    exact Dvd.dvd.mul_right (pow_dvd_pow 2 hij) u

/-! ### Counting -/

lemma card_cowt_le (n m : ℕ) :
    (Finset.univ.filter fun c : Fin n → Bool => cowt c ≤ m).card = lowCount n m := by
  unfold lowCount
  refine Finset.card_bij' (fun c _ i => !c i) (fun c _ i => !c i) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    have : wt (fun i => !c i) = cowt c := by
      unfold wt cowt
      congr 1
      ext i
      simp
    rw [this]
    exact hc
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    have : cowt (fun i => !c i) = wt c := by
      unfold wt cowt
      congr 1
      ext i
      simp
    rw [this]
    exact hc
  · intro c _
    funext i
    simp
  · intro c _
    funext i
    simp

lemma card_subtype_fst {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] (r : ℕ) :
    Fintype.card {p : X × Fin r // P p.1} = (Finset.univ.filter P).card * r := by
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter fun p : X × Fin r => P p.1) =
      (Finset.univ.filter P) ×ˢ (Finset.univ : Finset (Fin r)) := by
    ext p
    simp
  rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-! ### Main theorems -/

/-- **The claim, modulo `2^(k+1)`.** If `2^k·⟨N⟩` is a restriction of `B^{⊗n} ⊗ ⟨2^k⟩` over
`ℤ/2^(k+1)`, then `N ≤ 3·2^k·#{a : |a| ≤ (n+k)/3}`. -/
theorem bini_zmod (n k N : ℕ)
    (h : Restricts (diag (Fin N) ((2 : ZMod (2 ^ (k + 1))) ^ k))
      (tensorUnit (Bn (ZMod (2 ^ (k + 1))) n) (2 ^ k))) :
    N ≤ 3 * 2 ^ k * lowCount n ((n + k) / 3) := by
  classical
  set m := (n + k) / 3 with hm
  have hcover := sliceDecomp_of_cover
    (tensorUnit (Bn (ZMod (2 ^ (k + 1))) n) (2 ^ k))
    (fun p => wt p.1 ≤ m) (fun p => wt p.1 ≤ m) (fun p => cowt p.1 ≤ m)
    (by
      intro p q s hne
      unfold tensorUnit at hne
      by_cases hd : p.2 = q.2 ∧ q.2 = s.2
      · rw [if_pos hd] at hne
        exact Bn_support n k p.1 q.1 s.1 hne
      · rw [if_neg hd] at hne
        exact absurd rfl hne)
  have hdiag := hcover.of_restricts h
  have hN := card_le_of_sliceDecomp_diag (dvdChain_zmod_two_pow (k + 1)) _
    (two_pow_ne_zero' k) hdiag
  rw [Fintype.card_fin] at hN
  have c1 := card_subtype_fst (fun a : Fin n → Bool => wt a ≤ m) (2 ^ k)
  have c3 := card_subtype_fst (fun a : Fin n → Bool => cowt a ≤ m) (2 ^ k)
  rw [card_cowt_le] at c3
  have c1' : (Finset.univ.filter fun a : Fin n → Bool => wt a ≤ m).card = lowCount n m := rfl
  rw [c1'] at c1
  calc N ≤ _ := hN
    _ = lowCount n m * 2 ^ k + lowCount n m * 2 ^ k + lowCount n m * 2 ^ k := by
        rw [c1, c3]
    _ = 3 * 2 ^ k * lowCount n m := by ring

section Hom

variable {S : Type*} [CommRing S]

lemma map_Bn {R : Type*} [CommRing R] (f : S →+* R) (n : ℕ) (a b c : Fin n → Bool) :
    f (Bn S n a b c) = Bn R n a b c := by
  unfold Bn
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases a i <;> cases b i <;> cases c i <;> simp [B1, map_ofNat]

/-- The claim over any ring mapping to `ℤ/2^(k+1)`. -/
theorem bini_of_hom (n k N : ℕ) (f : S →+* ZMod (2 ^ (k + 1)))
    (h : Restricts (diag (Fin N) ((2 : S) ^ k)) (tensorUnit (Bn S n) (2 ^ k))) :
    N ≤ 3 * 2 ^ k * lowCount n ((n + k) / 3) := by
  refine bini_zmod n k N ?_
  have h' := h.map f
  obtain ⟨α, β, γ, h'⟩ := h'
  refine ⟨α, β, γ, ?_⟩
  intro x y z
  have := h' x y z
  simp only [diag, tensorUnit, apply_ite f, map_pow, map_ofNat, map_zero, map_Bn] at this
  simpa [diag, tensorUnit] using this

end Hom

/-- **The claim over `ℤ₂`.** -/
theorem bini_padic (n k N : ℕ)
    (h : Restricts (diag (Fin N) ((2 : ℤ_[2]) ^ k)) (tensorUnit (Bn ℤ_[2] n) (2 ^ k))) :
    N ≤ 3 * 2 ^ k * lowCount n ((n + k) / 3) :=
  bini_of_hom n k N (PadicInt.toZModPow (k + 1)) h

/-- **The claim over `ℤ`.** -/
theorem bini_int (n k N : ℕ)
    (h : Restricts (diag (Fin N) ((2 : ℤ) ^ k)) (tensorUnit (Bn ℤ n) (2 ^ k))) :
    N ≤ 3 * 2 ^ k * lowCount n ((n + k) / 3) :=
  bini_of_hom n k N (Int.castRingHom _) h

end BiniGroupRing
