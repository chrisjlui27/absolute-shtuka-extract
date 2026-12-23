import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Tactic.Abel

/-!
# The Fano obstruction for shear-equivariant frame models

Three independent fair bits `a₁, a₂, a₃` have seven nonzero `𝔽₂`-combinations, the points of the
Fano plane. In a frame model of the Gaussian layer whose bits take two values (or, more generally,
whose shears act by reflections on weight strings) each point `p` gets a subspace `V p` (the top
step of the filtration of the bit `p`), and equivariance under the shears `a_j ↦ a_i + a_j` forces:

* the three subspaces of a frame are independent;
* for a line `{p, q, p + q}` the subspace of `p + q` lies in `V p ⊔ V q` and meets `V p`, `V q`
  trivially.

`fano_bot` shows that over a ring in which `2` is invertible (in particular a field of
characteristic `≠ 2`, at every multiplicity: the `V p` may have any dimension) the subspace of the
seventh point `a₁ + a₂ + a₃` is zero. So no such configuration exists unless every `V p` is zero.

In characteristic `2` the configuration exists: the seven lines of `𝔽₂³` itself.
-/

namespace RotationsShears

open Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Decomposition of a vector of `V₁ ⊔ V₂ ⊔ V₃` is unique when the three are independent, in the
form we use: independence is stated as two disjointness conditions. -/
structure Frame (V₁ V₂ V₃ : Submodule R M) : Prop where
  disj₁₂ : V₁ ⊓ V₂ = ⊥
  disj₁₂_₃ : (V₁ ⊔ V₂) ⊓ V₃ = ⊥

/-- **Fano obstruction.** Seven submodules indexed by the points of the Fano plane:
`V₁ V₂ V₃` (a frame), `V₁₂ V₁₃ V₂₃` (the points `aᵢ + aⱼ`) and `V₁₂₃`. Assume the three submodules
of each of the six lines used below span as a line should (`Vₚ₊q ≤ Vₚ ⊔ V_q`), and that `V₁₂`,
`V₁₃` meet the frame members on their lines trivially. If `2` acts injectively on `M`, then
`V₁₂₃ = ⊥`. -/
theorem fano_bot {V₁ V₂ V₃ V₁₂ V₁₃ V₂₃ V₁₂₃ : Submodule R M}
    (two : ∀ x : M, x + x = 0 → x = 0)
    (frame : Frame V₁ V₂ V₃)
    (h₁₂ : V₁₂ ≤ V₁ ⊔ V₂) (h₁₃ : V₁₃ ≤ V₁ ⊔ V₃) (h₂₃ : V₂₃ ≤ V₂ ⊔ V₃)
    (line : V₂₃ ≤ V₁₂ ⊔ V₁₃)
    (k₁ : V₁₂₃ ≤ V₁ ⊔ V₂₃) (k₂ : V₁₂₃ ≤ V₂ ⊔ V₁₃) (k₃ : V₁₂₃ ≤ V₃ ⊔ V₁₂)
    (d₁₂_₁ : V₁₂ ⊓ V₁ = ⊥) (d₁₂_₂ : V₁₂ ⊓ V₂ = ⊥)
    (d₁₃_₁ : V₁₃ ⊓ V₁ = ⊥) (d₁₃_₃ : V₁₃ ⊓ V₃ = ⊥) :
    V₁₂₃ = ⊥ := by
  -- uniqueness of components in the frame
  have uniq : ∀ {a b c a' b' c' : M}, a ∈ V₁ → b ∈ V₂ → c ∈ V₃ → a' ∈ V₁ → b' ∈ V₂ → c' ∈ V₃ →
      a + b + c = a' + b' + c' → a = a' ∧ b = b' ∧ c = c' := by
    intro a b c a' b' c' ha hb hc ha' hb' hc' h
    have hc0 : c' - c ∈ (V₁ ⊔ V₂) ⊓ V₃ := by
      refine ⟨?_, V₃.sub_mem hc' hc⟩
      have : c' - c = (a - a') + (b - b') := by
        have h' : a + b + c - (a' + b' + c) = a' + b' + c' - (a' + b' + c) := by rw [h]
        have l : a + b + c - (a' + b' + c) = (a - a') + (b - b') := by abel
        have r : a' + b' + c' - (a' + b' + c) = c' - c := by abel
        rw [← r, ← h', l]
      rw [this]
      exact add_mem (mem_sup_left (V₁.sub_mem ha ha')) (mem_sup_right (V₂.sub_mem hb hb'))
    rw [frame.disj₁₂_₃, mem_bot] at hc0
    have hcc : c = c' := (sub_eq_zero.mp hc0).symm
    subst hcc
    have hab : a + b = a' + b' := add_right_cancel h
    have ha0 : a - a' ∈ V₁ ⊓ V₂ := by
      refine ⟨V₁.sub_mem ha ha', ?_⟩
      have : a - a' = b' - b := by
        rw [sub_eq_sub_iff_add_eq_add]; rw [add_comm b' a']; exact hab
      rw [this]; exact V₂.sub_mem hb' hb
    rw [frame.disj₁₂, mem_bot] at ha0
    have haa : a = a' := sub_eq_zero.mp ha0
    subst haa
    exact ⟨rfl, add_left_cancel hab, rfl⟩
  rw [eq_bot_iff]
  intro z hz
  rw [mem_bot]
  -- z = a + t with a ∈ V₁, t ∈ V₂₃, and t = t₂ + t₃ in V₂ ⊔ V₃
  obtain ⟨a, ha, t, ht, hat⟩ := mem_sup.mp (k₁ hz)
  obtain ⟨t₂, ht₂, t₃, ht₃, htt⟩ := mem_sup.mp (h₂₃ ht)
  -- z = b + s with b ∈ V₂, s ∈ V₁₃, s = s₁ + s₃
  obtain ⟨b, hb, s, hs, hbs⟩ := mem_sup.mp (k₂ hz)
  obtain ⟨s₁, hs₁, s₃, hs₃, hss⟩ := mem_sup.mp (h₁₃ hs)
  -- z = c + r with c ∈ V₃, r ∈ V₁₂, r = r₁ + r₂
  obtain ⟨c, hc, r, hr, hcr⟩ := mem_sup.mp (k₃ hz)
  obtain ⟨r₁, hr₁, r₂, hr₂, hrr⟩ := mem_sup.mp (h₁₂ hr)
  -- t ∈ V₁₂ ⊔ V₁₃ : t = r' + s', r' = p₁ + p₂, s' = q₁ + q₃
  obtain ⟨r', hr', s', hs', hrs⟩ := mem_sup.mp (line ht)
  obtain ⟨p₁, hp₁, p₂, hp₂, hpp⟩ := mem_sup.mp (h₁₂ hr')
  obtain ⟨q₁, hq₁, q₃, hq₃, hqq⟩ := mem_sup.mp (h₁₃ hs')
  -- compare the three decompositions of z
  have e₁ : a + t₂ + t₃ = s₁ + b + s₃ := by
    rw [add_assoc, htt, hat, ← hbs, ← hss]; abel
  have e₂ : a + t₂ + t₃ = r₁ + r₂ + c := by
    rw [add_assoc, htt, hat, ← hcr, ← hrr]; abel
  obtain ⟨as, tb, ts⟩ := uniq ha ht₂ ht₃ hs₁ hb hs₃ e₁
  obtain ⟨ar, tr, tc⟩ := uniq ha ht₂ ht₃ hr₁ hr₂ hc e₂
  -- decomposition of t: 0 + t₂ + t₃ = (p₁ + q₁) + p₂ + q₃
  have e₃ : (0 : M) + t₂ + t₃ = (p₁ + q₁) + p₂ + q₃ := by
    rw [zero_add, htt, ← hrs, ← hpp, ← hqq]; abel
  obtain ⟨pq, tp, tq⟩ := uniq V₁.zero_mem ht₂ ht₃ (V₁.add_mem hp₁ hq₁) hp₂ hq₃ e₃
  -- r = a + t₂ and r' = p₁ + t₂ lie in V₁₂, so a - p₁ ∈ V₁₂ ⊓ V₁
  have hap : a = p₁ := by
    have : a - p₁ ∈ V₁₂ ⊓ V₁ := by
      refine ⟨?_, V₁.sub_mem ha hp₁⟩
      have : a - p₁ = r - r' := by rw [← hrr, ← hpp, ← ar, ← tr, ← tp]; abel
      rw [this]; exact V₁₂.sub_mem hr hr'
    rw [d₁₂_₁, mem_bot] at this
    exact sub_eq_zero.mp this
  have haq : a = q₁ := by
    have : a - q₁ ∈ V₁₃ ⊓ V₁ := by
      refine ⟨?_, V₁.sub_mem ha hq₁⟩
      have : a - q₁ = s - s' := by rw [← hss, ← hqq, ← as, ← ts, ← tq]; abel
      rw [this]; exact V₁₃.sub_mem hs hs'
    rw [d₁₃_₁, mem_bot] at this
    exact sub_eq_zero.mp this
  -- so a + a = p₁ + q₁ = 0
  have ha0 : a = 0 := two a (by rw [← hap, ← haq] at pq; exact pq.symm)
  -- then r = t₂ ∈ V₁₂ ⊓ V₂ and s = t₃ ∈ V₁₃ ⊓ V₃
  have ht₂0 : t₂ = 0 := by
    have : t₂ ∈ V₁₂ ⊓ V₂ := by
      refine ⟨?_, ht₂⟩
      have : t₂ = r := by rw [← hrr, ← ar, ← tr, ha0, zero_add]
      rw [this]; exact hr
    rwa [d₁₂_₂, mem_bot] at this
  have ht₃0 : t₃ = 0 := by
    have : t₃ ∈ V₁₃ ⊓ V₃ := by
      refine ⟨?_, ht₃⟩
      have : t₃ = s := by rw [← hss, ← as, ← ts, ha0, zero_add]
      rw [this]; exact hs
    rwa [d₁₃_₃, mem_bot] at this
  rw [← hat, ← htt, ha0, ht₂0, ht₃0]; simp

/-- Over a field-like ring where `2` is a unit, `x + x = 0` forces `x = 0`. -/
theorem two_injective_of_invertible [Invertible (2 : R)] (x : M) (h : x + x = 0) : x = 0 := by
  have h2 : (2 : R) • x = 0 := by rw [two_smul]; exact h
  have := congrArg (fun y => (⅟(2 : R)) • y) h2
  simpa [smul_smul] using this

/-- The Fano obstruction in the form used in the memo: `2` invertible. -/
theorem fano_bot_of_invertible_two [Invertible (2 : R)]
    {V₁ V₂ V₃ V₁₂ V₁₃ V₂₃ V₁₂₃ : Submodule R M}
    (frame : Frame V₁ V₂ V₃)
    (h₁₂ : V₁₂ ≤ V₁ ⊔ V₂) (h₁₃ : V₁₃ ≤ V₁ ⊔ V₃) (h₂₃ : V₂₃ ≤ V₂ ⊔ V₃)
    (line : V₂₃ ≤ V₁₂ ⊔ V₁₃)
    (k₁ : V₁₂₃ ≤ V₁ ⊔ V₂₃) (k₂ : V₁₂₃ ≤ V₂ ⊔ V₁₃) (k₃ : V₁₂₃ ≤ V₃ ⊔ V₁₂)
    (d₁₂_₁ : V₁₂ ⊓ V₁ = ⊥) (d₁₂_₂ : V₁₂ ⊓ V₂ = ⊥)
    (d₁₃_₁ : V₁₃ ⊓ V₁ = ⊥) (d₁₃_₃ : V₁₃ ⊓ V₃ = ⊥) :
    V₁₂₃ = ⊥ :=
  fano_bot (two_injective_of_invertible (R := R)) frame h₁₂ h₁₃ h₂₃ line k₁ k₂ k₃ d₁₂_₁ d₁₂_₂ d₁₃_₁ d₁₃_₃

end RotationsShears
