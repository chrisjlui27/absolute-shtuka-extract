import Mathlib

/-!
# Toy sanity test: the finite curved digit model at one prime (track 40, §5.2)

Over `R = F_p[t]/(t^n)`, an `R`-submodule `N` of `R²` is in particular an `F_p`-subspace of `R² ≅ F_p^(2n)`,
and its `F_p`-dimension is its length. The digit model sends `N` to (a multiple of) the indicator filtration of
that subspace. Track 40 checked numerically that this satisfies the pairing law
`⟨ζN, ζN'⟩ = κ · length (N ⊓ N')` and the modular law `ζN ⊞₂ ζN' = ζ(N ⊔ N') ⊞₂ ζ(N ⊓ N')`.

Here we check the algebra underneath, for every `p` and `n`, inside Mathlib:
* restriction of scalars is an injective lattice map (it commutes with `⊓` and `⊔`), so `ζ` is faithful;
* dimensions satisfy the modular identity `dim (N ⊔ N') + dim (N ⊓ N') = dim N + dim N'`, which is exactly the
  modular law for the (dimension-normalised) indicator filtrations.

Caveats from the track-40 tree-model test: this is the equal-characteristic twin of the `ℤ/p^n` model (the lattice
isomorphism with `ℤ/p^n` was checked only for small `p`, `n`); a model of this kind satisfies the release's
`zMod_43` only for weights in `p^ℤ`; the `zMod_5` action axioms and the Gaussian `normal` field were not tested.
-/

noncomputable section
namespace AbsoluteShtuka.Toy

variable (p n : ℕ) [Fact p.Prime]

/-- The local ring `F_p[t]/(t^n)`. -/
abbrev R := Polynomial (ZMod p) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ n}

/-- The rank-2 free module over it. -/
abbrev M := Fin 2 → R p n

/-- `ζ` at the level of subspaces: forget the `t`-action. -/
def ζ (N : Submodule (R p n) (M p n)) : Submodule (ZMod p) (M p n) := N.restrictScalars (ZMod p)

theorem ζ_injective : Function.Injective (ζ p n) :=
  Submodule.restrictScalars_injective (ZMod p) (R p n) (M p n)

theorem ζ_inf (N N' : Submodule (R p n) (M p n)) : ζ p n (N ⊓ N') = ζ p n N ⊓ ζ p n N' := rfl

theorem ζ_sup (N N' : Submodule (R p n) (M p n)) : ζ p n (N ⊔ N') = ζ p n N ⊔ ζ p n N' := by
  simp [ζ, Submodule.restrictScalars_sup]

/-- The modular law behind `ζN ⊞₂ ζN' = ζ(N+N') ⊞₂ ζ(N∩N')`, for finite-dimensional pieces. -/
theorem modular_dim (N N' : Submodule (R p n) (M p n))
    [FiniteDimensional (ZMod p) (ζ p n N)] [FiniteDimensional (ZMod p) (ζ p n N')] :
    Module.finrank (ZMod p) ↥(ζ p n (N ⊔ N')) + Module.finrank (ZMod p) ↥(ζ p n (N ⊓ N')) =
      Module.finrank (ZMod p) ↥(ζ p n N) + Module.finrank (ZMod p) ↥(ζ p n N') := by
  rw [ζ_sup, ζ_inf]
  exact Submodule.finrank_sup_add_finrank_inf_eq _ _

end AbsoluteShtuka.Toy
end
