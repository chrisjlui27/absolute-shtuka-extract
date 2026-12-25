# Is the carry triangle flat?

*Dec 25 2026. Thread "Decide whether the carry triangle is flat". Follows `research/carry-pairing-value/carry-pairing-value-memo.md` (which this thread continues), `research/sernau-flat-triangle/`, `research/pairing-mi-lean/`. Source: `lsernau/abc-lean` @ `6b1a33c`. Labels: **(Lean)** compiled against Sernau's tree, standard axioms only; **(proof)** by hand; **(checked)** script in this folder.*

Setting as before: E uniform mod 8, Z = top two binary digits of E, Z′ = top two digits of E + 1, x = 𝓘(Z), z = 𝓘(Z′), w = 𝓘(E), s = ⟪x, z⟫. Units: bits in the text, nats (log 2 per bit) in Lean.

## 0. Bottom line

1. **Still not decided.** s stays in [2/3, 1] bit. I found no argument from the axioms either way and no second cone. What is new is a sharper form of the question, a Lean file for everything that is settled, and a structural reason why no small second cone can exist.
2. **Compiled (Lean, `definition/pairing/PairingBound/CarryTriangle.lean`, PR below).** For every entropy cone of Sernau's class:
   - `not_cancel`: for every nontrivial finite abelian group β there are a, b, c with a ∔ b = a ∔ c, ⟪b, c⟫ = 0, ‖b‖² = ‖c‖² = log |β|. With β = ℤ/q this is "no entropy cone is flat, at any prime".
   - `no_flat_embedding`: hence no map into a real inner product space turns ∔ into + and keeps inner products.
   - `carry_pairing_bounds`: (2/3) log 2 ≤ s ≤ log 2. The lower bound here is a two-line Cauchy–Schwarz of x ∔ z against 𝓘(E); the upper bound is Theorem B.
   - `carry_bottom_iff` (**new**): s = (2/3) log 2 **if and only if** x ∔ z = (4/3)·𝓘(E).
   - `carry_curvature`: s ≥ (sum of the four bit pairings ⟪𝓘(e₂ or e₁), 𝓘(X₁ or Y′)⟫) + (5/3) log 2 − (3/4) log 3, i.e. an excess of at least 0.478 bit in every cone. The entropies of the bit pairs are computed in Lean, including I(e₂; X₁) = (3/4) log 3 − log 2 (0.189 bit).
3. **New (proof): the carry fixes a whole Weyl chamber, and the bottom value is exactly "nothing else".** The rotation g: E ↦ E + 1 fixes F(ξ) for every ξ with ξ(e₀) ≥ ξ(e₁) ≥ ξ(e₂) (e₀ the lowest digit), because the profile of such a ξ is a chain of the partitions "E mod 2", "E mod 4", which g preserves. If x ∔ z lies in this chamber, then s is the bottom value. So **any value above the bottom, flat included, needs a g-fixed point that no profile names**: the carry has to create a fixed point off the 2-adic chamber of the flat.
4. **New (proof): no entropy cone lives on finitely many sites.** If the sample space were only the three bit sites of E, then 𝓘(E) would be fixed by every local permutation, so it would be "on" a constant variable, and the orthogonality axiom (a constant is independent of itself) would force 𝓘(E) = 0, against ‖𝓘(E)‖² = 3 bits. So the previous memo's open item "a cone that satisfies the axioms only on the sites of E mod 8" is impossible as posed. Any second cone needs infinitely many fresh sites (copies), which is why Sernau's needs ultralimits and why no small explicit cone has turned up.
5. **Two natural finite candidates, and where each breaks (proof).** Both are useful as warnings for whoever builds a second cone.
   - The building of GL₄(𝔽₂) ≅ A₈: bits ↔ 2-planes of 𝔽₂⁴, independent bits ↔ planes meeting in a line, three independent bits ↔ planes through one point; F(ℝ³) is then an isometric flat. It fails because 𝓘(E) becomes a point vertex, fixed only by a parabolic, not by all of S₈.
   - ℝ × the cone over the incidence graph of bits (35 balanced bipartitions) and pairings (105 perfect matchings), edges of angle π/3: the graph has girth 6, so the cone is CAT(0), and the flats and stabilisers come out right. It gives s = 2/3 (the tree value) on the carry. But it gives 1 bit on pairs of matchings that share two pairs, where Sernau's square argument forces s = I = 1.5 bits, and its ℝ factor is the forbidden constant of item 4. So a tree value cannot come from a naive incidence complex: the square pairs force flatness that a model must keep.

**Verdict.** Carry both readings. Flat (s = 1) ⟺ the triangle 𝓘(Z), 𝓘(Z′), 𝓘(e₁) is flat ⟺ the carry creates a fixed point off the 2-adic chamber at distance² ½ from 𝓘(Z). Bottom (s = 2/3) ⟺ 𝓘(Z) ∔ 𝓘(Z′) = (4/3) 𝓘(E) (Lean). Neither is forced by anything found so far.

## 1. The bottom criterion

**(Lean)** In families on ℤ/8 (so 𝓘(E) is the family 1): ‖x‖² = ‖z‖² = 2 log 2, ‖1‖² = 3 log 2, mass ⟪x ∔ z, 1⟫ = 4 log 2 (mass is additive), ‖x ∔ z‖² = 4 log 2 + 2s (a cone is flat on the sector of two rays). Cauchy–Schwarz: (4 log 2)² ≤ (4 log 2 + 2s)·3 log 2, which is s ≥ (2/3) log 2. Equality in Cauchy–Schwarz in a CAT(0) cone means the two points are on one ray, and the norms then force x ∔ z = (4/3)·1. Conversely that identity gives ‖x ∔ z‖² = 16/3 log 2, so s = (2/3) log 2.

This matches the remainder form of PR 32 (x ∔ z = r ∔ 𝓘(E), 2s = ‖r‖² + I): bottom ⟺ r = (1/3) 𝓘(E).

## 2. The 2-adic chamber

**(proof)** The profile of ξ records, at level t, the sites n with ξ(n) ≥ t. If ξ(e₀) ≥ ξ(e₁) ≥ ξ(e₂), every level records a set of the form {e₀}, {e₀, e₁}, all or none, so the profile is a chain built from "E mod 2", "E mod 4", E and the trivial partition. All of these are g-invariant, so g fixes F(ξ) (`smul_point`). Call this cone of ξ the 2-adic chamber C. Facts:

- The nearest point of F(C) to x = F(0, 1, 1) (coordinates e₀, e₁, e₂) is the isotonic regression of (0, 1, 1), which pools to (2/3)(1, 1, 1): the Theorem A point (2/3) w, at distance² 2/3.
- If x ∔ z = F(η) with η ∈ C: ‖η‖² = 4 + 2s, Σ η = 4 (mass), and η₁ + η₂ = ⟪x, F(η)⟫ ≥ ‖x‖² + s = 2 + s (superadditivity). With η₀ ≥ (4 − η₀)/2 these force η₀ = 4/3 and η = (4/3)(1, 1, 1), so s = 2/3.
- g swaps x and z, so x ∔ z and the midpoint m are g-fixed; also r (uniqueness of the remainder) and everything fixed by the dihedral group of order 16 that preserves the 8-cycle. That group sits inside the Sylow subgroup W (automorphisms of the 2-adic tree), which fixes F(C) pointwise.

So the question is whether Fix(g), or Fix(D₁₆), is bigger than F(C) in the direction of x ∔ z.

## 3. Averages over orbits (no contradiction either way)

**(checked, `matching_types.py`)** The S₈-orbit of 𝓘(Z) is the 105 perfect matchings of the 8 outcomes. Relative to Z, by the cycle type of the union graph: 1 identical, 12 of type {2,1,1} (two shared pairs; s = I = 1.5, forced by Sernau's square argument), 12 of type {2,2} (s = I = 1, forced), 32 of type {3,1} (a 6-cycle and a shared pair; I = 1.25, open), 48 of type {4} (the carry; I = 1, open).

**(proof, partial)** The barycenter b of the orbit is S₈-fixed, and the CAT(0) variance inequality gives: mean of d(x, x_π)² over the orbit ≥ 2 d(x, b)². This only constrains s from above, and only through a lower bound on d(x, Fix S₈), which the axioms do not give in general. If Fix S₈ meets the convex hull of the orbit only on the ray of w, then d(x, b)² ≥ 2/3 and the mean of s over the orbit is ≤ 4/3. Flat values give 120/105 = 1.14, so even then there is no contradiction. The same computation over the 8-element orbit of the Sylow subgroup W (two carry pairs among 8) bounds nothing new either.

## 4. Corrections

- `carry-pairing-value` memo §6 item 1: a cone "only on the sites of E mod 8" cannot exist (§0 item 4). A second cone must have infinitely many sites.
- The flat-cone impossibility and the 0.478-bit curvature of that memo are now Lean, not hand arguments, and hold with any finite abelian group in place of 𝔽₂ (so at every prime).

## 5. What would decide it

1. A second cone with infinitely many sites, for instance a building of filtrations of a module that carries the action of all local permutations (Sernau's own is the only one known, and its value is uncomputed).
2. A proof that Fix(D₁₆) meets the set of centered points only in F(C) (gives the bottom), or a construction of a g-fixed centered point off F(C) at distance² ½ from 𝓘(Z) (gives flat).
3. The 6-cycle pair (type {3,1}) is the other open type in the same orbit. Settling either one would constrain the other through the orbit inequalities of §3.

## 6. Files

- `CarryTriangle.lean` (copy of `definition/pairing/PairingBound/CarryTriangle.lean` in the extract repo), `check-output.txt` (axiom report: all five theorems use only propext, Classical.choice, Quot.sound; `lake build PairingBound CheckPairing`, 18,342 jobs).
- `matching_types.py`, `matching_types-out.txt`: the type count of §3 (standard library, under 1 s).
