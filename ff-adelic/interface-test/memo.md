# Do gln's shtuka interfaces specialise over F_q(t) to Drinfeld shtukas? (Dec 30)

PLAN-v2 §3: test at the interface level before the multi-day `CrossingCollapse p` port. Sources read at the
definition level: gln `Challenge.lean` @ 9924a353b (`Index` l. 27732, `Preworld` l. 27960, `HeightedPlaceSystem`
l. 27988, `Fibre`/`Bdd`/`Vec`/`IsLattice`/`LowLattice` l. 28100–28200), the `ShtukaOf` excerpt
(`research/catchup-dec29/gln-ShtukaOf-excerpt.lean`), the `World` excerpt, Scholze's notes summary
(`research/scholze-jugendtraum/memo.md`). Nothing of gln was built; one small Lean file was (`New/FF/WeilCircle.lean`).
Marks: [S] read in source, [L] compiled, [P] paper argument, [G] guess.

## Verdict

**No.** Over F_q(t), gln's `ShtukaOf` does not become a Drinfeld shtuka, even after the dictionary is applied. It
becomes a zero-leg, ℓ-adic, per-place Frobenius condition, a statement on the Galois side (local systems on Scholze's
local Weil circles). A Drinfeld shtuka is coherent: a vector bundle with a Frobenius modification at legs. `World`
becomes a continuous-rank version of vector bundles on P¹ with degrees, with no Frobenius. Sernau's jet layer
collapses to depth-1 Hasse–Taylor jets (Dec 26, PR 78). The word "shtuka" in gln has Scholze's shape
(Frobenius = multiply a real parameter by p), not Drinfeld's.

## 1. What is tied to ℚ [S]

`HeightedPlaceSystem` hard-codes ℚ:
- `char : Place → ℕ` and `anchor : Place → GalQ`;
- `pri ω = anchor • AlgebraicPrime.base p` and `frob ω = anchor · Frob_p · anchor⁻¹`;
- `law`: (char, anchor) pushes the volume forward to countPrimes × Haar(Gal_Q).

Number fields enter only as finite covers, through `FrobAt` (`toQ K (F i) = W.frob (ω i)`). Everything else is
field-blind: `System`, `Index`, `Fibre`, `Boxes`, `Bdd`, `Vec`, `Same`, `IsLattice`, `LowLattice`. Dictionary:

| gln over ℚ | F_q(t) |
|---|---|
| place ω = (p, anchor ∈ Gal_Q) | (place v of F_q(t), anchor ∈ Gal(F^sep/F)) |
| `char ω ^ j` in `frobenius` | `N(v) ^ j = q^(j·deg v)` (over ℚ, char = norm) |
| countPrimes × Haar | counting measure on places × Haar |
| `GoodPrime` (p > 3, unramified in K and ρ) | v unramified for ρ (and the cover) |
| `SmallTrace (ρ σ) (C N^θ)` | the same with N(v) |

So `ShtukaOf` can be stated over F_q(t) in the way `AdelicModel` was (PR 107). I did not write it in Lean,
because the gln definitions need a gln build.

## 2. What `ShtukaOf` says, read at the definition level [S]

- **The real parameter is a depth.** `frobenius` and `short` are taken at `W.fibre I ω s`, the reduction at ω of
  depth `c · s`. So `s` is the distance to the knot in Scholze's picture. The `frobenius` field compares `Z(N^j s)`
  with `Z(s)`, conjugated by `ρ(F)^j`, at that fibre. This is the local formula
  `(Spec F_v)^Weil = (Spec k̄ × ℝ_{>0}) / (F × N v)^ℤ`, place by place.
- **No legs.** Both `Bdd` bounds in `frobenius` have loss `0`: Z(N^j s) and Z(s) are isomorphic after conjugation,
  with no modification. Bad places are removed by `GoodPrime`, which is level structure, not a leg. No field allows
  a bounded-order modification at chosen points.
- **ℓ-adic coefficients.** `Z(s)` is a family of `World` flags on `Spanned ρ ⊂ End V` modulo ℓ^n. ℓ is fixed, while the
  places run to infinity along the ultrafilter (`Moderate`, `SizeLE`), so eventually ℓ ≠ char. At each place the data
  is ρ(Frob_v) acting on End V. That is an unramified Weil-group representation, i.e. a local system on the local Weil circle.
- **`scale`** gives invariance only under factors of size 0 (`HasSize m 0`), while `N(v)^j` has positive size. So the
  Frobenius relations are not consequences of `scale`.

## 3. Against Drinfeld shtukas over F_q(t) [P]

| Drinfeld shtuka (E, φ) on X × S | `ShtukaOf` over F_q(t) | Match |
|---|---|---|
| coherent: a vector bundle E on X × S | ℤ_ℓ-lattice flags in End V (ρ's Galois side) placed in a World | No |
| one **global** φ : Frob_S^* E ⇢ E | one Frobenius condition **per place**, along N(v)^ℤ | Partial (see §4) |
| legs: modifications at chosen points | none (loss 0) | No |
| level at bad places | `GoodPrime` excludes them | Yes in shape |
| zero legs ⇔ F_q-local systems (Drinfeld's lemma; Katz: coefficients of characteristic p) | coefficients ℓ-adic with ℓ ≠ p | No: Drinfeld's bridge needs ℓ = p |
| ℓ-adic local systems ↔ shtukas only via Lafforgue (cohomology of moduli **with legs**) | — | Not an identity of objects |

Reading: over F_q(t), `ShtukaOf` is a property of ρ as a Weil sheaf: lattices, Frobenius equivariance at each place,
and Weil-type short vectors (`short`, at θ·log N). [G] So `RepresentationHasShtuka` over F_q(t) should follow from
Deligne's Weil II (purity) and semisimplicity, with no moduli of shtukas involved. Not checked.

## 4. One structural difference, in Lean [L]

`New/FF/WeilCircle.lean` (Mathlib only; standard axioms):
- `card_adjoinRoot`: the residue field at P has q^deg P elements.
- `closure_norms_eq_zpowers`: over F_q[t] the residue sizes generate exactly q^ℤ in ℝ_{>0}^×. So the per-place
  circles ℝ_{>0}/N(v)^ℤ all cover one global circle ℝ_{>0}/q^ℤ, which is the base circle of Drinfeld's
  X^Weil = (X_k̄ × ℝ)/(F × log q)^ℤ (Scholze, lecture III).
- `dense_closure_log_two_log_three`: over ℚ, log 2 and log 3 already generate a dense subgroup of ℝ, so there is no
  global circle.

This is elementary, but it puts the difference exactly. Over F_q(t) the per-place axiom can be strengthened to a
single global Frobenius (s ↦ q s with the geometric Frobenius), and a Drinfeld-type object would need that
strengthening. `ShtukaOf` does not ask for it. Over ℚ it cannot exist, which matches Scholze's "(Spec F_p)^Weil is
local only". So `ShtukaOf` is the right shape for ℚ and too weak to be a Drinfeld shtuka over F_q(t).

## 5. `World` and the jet layer [S][M]

- `World`: ℤ enters only through `Mat` (rows in ℤ) and `Mat.Integral`. `Divisors` is abstract (a type of places, an
  ℝ-divisor group, a degree). With F_q[t] rows and the places of P¹, the axioms read as Bost slope theory for
  continuous-rank bundles on P¹: `deg_tens`, `slopes_tens`, `exact` (degree under integral maps). No Frobenius. A
  base, not a shtuka.
- Sernau's `DistributionModel` (the layer's jet fields): Dec 26, PR 78. In form these are Hasse–Taylor jets at a
  place. In content they are not: the carry is 0, the weights are flat, and the Witt action has depth 1 over a
  characteristic-p target (compiled).

## 6. What the `CrossingCollapse p` port would still add

It would give existence of the **datum** (`FFAdelic.Existence`, PR 107) over F_q(t): Sernau's base side, with no
Frobenius. It cannot test the word "shtuka", because neither `AdelicModel` nor `World` carries a Frobenius, and
`ShtukaOf` lives on the Galois side. What it can still test:
1. that the datum is the same object over ℤ and F_q[t] (v4/v5's claim that the base is characteristic-blind);
2. a hierarchy theorem for planar counts mod p, of independent interest (the VP ≠ VNP diagonal argument, odd p first).

A cheaper shtuka-side next test [G]: state `ShtukaOf` over F_q(t) with the dictionary above and check that ρ's own
Weil-sheaf data, a constant family Z(s) = Spanned ρ, satisfies every field. That is a vacuity test for the spec, and it
belongs with the L5 audit. It needs a gln build.
