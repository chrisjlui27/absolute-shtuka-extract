import OAI.NumberTheory.RankCircuits.Rectangle.LensPage

/-!
# The lens as a Frobenius-twisted gluing datum

In OpenAI's synthetic square (bsd/ extract), a *pairing* of two hot slots `s`, `t` above a prime `p`
with exponent `k` says that the band of `t` is the band of `s` multiplied by `p^k`: the pair
`(s, p^k s)` is a point of the graph of the `k`-th Frobenius on the second factor. The lens
`Lens s t p` is the common quotient of the two evaluations there (BSD paper Def. 1.6).

This file collects, from the `LensPage` laws, the four facts that make the lens look like the gluing
datum of a shtuka along a Frobenius graph:

1. **Frobenius graph**: `t = p^k · s` (both endpoints);
2. **congruence**: the two evaluations agree on the lens, `lo ∘ ey_s = hi ∘ ey_t`;
3. **transversality**: the lens has length `unit · (s.t · t.ν · log p)`, mass times comass times
   `log p`. In the function-field model this is multiplicity one of `Δ ∩ Γ_{F^k}`, which holds
   because `dF = 0` (BSD paper Example 1.5); the square takes it as a law;
4. **Frobenius twist**: local actions `A` on the low slot and `B` on the high slot that agree after
   relabelling branches by `Frob_v^k` (`asHigh`: `σ ↦ Frob_v^k · σ`) are intertwined by the lens.
   This is the Ш paper's Def. 16.8, "changing the shift relabels the branch actions".
-/

namespace Fold

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX

variable {plain : Bool}

/-- **The lens is a Frobenius-twisted gluing along a Frobenius graph.** -/
theorem lens_frobenius_gluing (z : Plates plain) [LensPage z] {s t : Slot} {p : HPrime} {k : ℕˢ}
    (h : z.Pairing s t p k) :
    (t.a = (p.num ^ k) * s.a ∧ t.b = (p.num ^ k) * s.b) ∧
    (∀ x, z.Width x → (z.lo s t p).comp (z.ey s p x) = (z.hi s t p).comp (z.ey t p x)) ∧
    (z.Lens s t p).dim = (z.unit * z.G.res (s.t * t.nu * p.log)) ∧
    (∀ A B, z.OkLocal A → z.OkLocal B → z.Coherent A → z.Coherent B →
      (∀ v σ, A v σ = B v (z.k.asHigh v k σ)) →
      (z.beam s t p A B).comp (z.lo s t p) = (z.lo s t p).comp (z.fly s p .canon .canon A) ∧
      (z.beam s t p A B).comp (z.hi s t p) = (z.hi s t p).comp (z.fly t p .canon .canon B)) :=
  ⟨⟨h.2.2.2.2.1, h.2.2.2.2.2⟩, fun _ hx => z.lo_ey h hx, z.dim_Lens_mass h,
    fun _ _ a b c d e => z.beam_comm h a b c d e⟩

end Fold
