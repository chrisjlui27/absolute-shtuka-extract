# Vacuity test: does gln's `ShtukaOf` force `Z(s)` to move with `s`?

Dec 30. gln `constantterm/gln` @9924a353b. The Lean file `ShtukaVacuity.lean` compiles against
the two gln modules that define `ShtukaOf` and gln's `Z(s)` (9,017 jobs). It uses only the
standard axioms; see `check-output.txt`. This test follows the interface test
(`../interface-test/memo.md`), whose verdict was that `ShtukaOf` over F_q(t) is not a Drinfeld
shtuka.

## Verdict

**The definition does not force `Z` to depend on `s`.**
- A constant family `Z(s) = Z₀` meets `ShtukaOf` exactly when it meets `ConstShtukaOf`. That is
  the same structure without the `scale` field, which holds automatically, and with `frobenius`
  replaced by "every Frobenius power is a loss-0 automorphism of the one lattice `Z₀`, in the
  fibre at depth `s`".
- So the comparison of `Z(p^j s)` with `Z(s)` carries nothing beyond Galois stability of one
  lattice. The parameter `s` still enters `ShtukaOf`, but only through the fibre depth
  `W.fibre I ω s` and the height bound `Low _ s`, not through `Z`.
- This is the zero-leg, étale-φ-module (Weil-sheaf) shape. A Drinfeld shtuka is not of this
  shape: its Frobenius is a modification at legs, not an isomorphism.

**Whether `Z` really moves depends on the place system `W`.** gln's own construction is
`Z(s) = s⁻¹ • hn (s • C)`, where `C` does not depend on `s`. The field `unique` pins `Z(s)` down
up to `Same`, so a constant solution exists exactly when this one does not depend on `s`.

## Lean results (all compiled, standard axioms)

| name | statement |
|---|---|
| `shtukaOf_const_iff` | `ShtukaOf W ρ θ tr (fun _ => Z₀) I s ↔ ConstShtukaOf W ρ θ tr Z₀ I s` |
| `shtuka_eq_of_homogeneous` | if `W.hn (c • C) = c • W.hn C` for all `c > 0`, then `V.shtuka W s = V.shtuka W 1` for every `s > 0` |
| `le_pair_rescaled` | from the place-system axiom `le_pair_harderNarasimhan`: `ofReal (s · (∫ pair(C v, z) − pair(s⁻¹ • hn(s • C), z))) ≤ height z` |
| `le_pair_of_homogeneous` | if `hn` is homogeneous along `C`, then `∫ pair(C v, z) ≤ pair(hn C, z)` for every `z` of finite height, so the height term drops out |

So in gln's construction, `s` is the inverse weight of the Arakelov height term. At scale `s`,
`Z(s)` is the HN flag with a height error of at most `height/s`. The Frobenius field compares
two such weights, `s` and `p^j s`. gln's `HeightAverageLaws` states the same bound as an axiom
(`Flag_le_pair_average`, `Flag_dist_average_const`). Here it is derived from the
`HeightedPlaceSystem` axiom alone.

Reading only, not compiled: in gln's concrete model (`ModelOverPrimes.Zones.hn` →
`Motives.average`), the HN average maximises `markedDeg − s·t·rk`. Here `markedDeg` is
Σ_p (ramp length at depth `s·w_p`) − `ht X`. So `s` weighs the local reduction depth against
the global height. `Z(s)` is constant only if the height term is idle on these inputs. Nothing
in the axioms forces that, and nothing found rules it out.

## What this means for L1 (F_q(t))

- The `s` direction of `ShtukaOf` plays the part of Scholze's ℝ_{>0} factor, but it is a
  height-weighting scale, not a curve direction with legs. Over F_q(t) the matching data would
  be a Weil sheaf, which is a Frobenius-stable lattice at each place with no modification. It
  would not be a Drinfeld shtuka. This confirms the interface-test verdict.
- The CrossingCollapse p port would still add only the existence of the F_q(t) datum. It would
  not supply a shtuka.

## Not done

- No place system `W` was built. It is not decided whether gln's existential `W` (in
  `AbelianMotives.Shtukas`) has a homogeneous `hn`, which would make its `Z` constant.
- The `scale` field already makes `Z(m s)` the same as `Z(s)` for every `m` of size 0. The real
  `s` movement is therefore only at exponential scales, such as `p^j` with `j` growing. This
  was read from the source, not compiled.
