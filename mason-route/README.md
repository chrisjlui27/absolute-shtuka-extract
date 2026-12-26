# Mason–Stothers by the working Definition's route

## Referee corrections (26 Dec 2026)

Applied from the independent Fable referee report `research/referee-mason-rh-curves/referee-mason-rh-curves.md` (referee Lean files in that folder). The mathematics is correct and every theorem compiles. The text below is unchanged.

- The Lean project does not contain the Definition. No clause is a Lean object; the clause names are doc comments on lemmas about k[X]. "Mason–Stothers is Lean-proved from the Definition" should read: Mathlib's Wronskian proof is re-cut into steps that we label by clause, and the labels are on paper.
- `route_mason` is Mathlib's own proof re-cut. It does not reference `Polynomial.abc`, but it is the same Wronskian proof, built from the same Mathlib support lemmas, with two blocks copied verbatim. The sharp constant is Mathlib's (Snyder's), not something the route produced.
- `mason_inseparable` as stated has no content: its conclusion "∃ e" holds for every field and every integer p ≥ 2, since deg rad(abc) ≥ 2 always. The intended theorem (e = the inseparable exponent) is true; a pinned statement compiles (`MasonInseparablePinned.lean` in the referee folder). "Attains it with e = 1" is meaningful only for the pinned statement.
- "The one clause-free step is a degree-lowering derivative" is corrected. The auxiliary form W = ab′ − a′b, the pole law and the elimination all use the same global derivation. What is true: the degree-lowering bound is the one property of d/dt that the memo does not assign to a clause, and the attribution of the other three uses is open too.
- Readings, not theorems: the steps as "one per clause"; clauses 2, 3, 8 idle and clause 4 degenerate; "non-zero carry price = arithmetic form of separability". The release-shape toy runs were quoted from track 47 and not rerun.

Machine check for `research/mason-route/mason-route-memo.md` (project files, Dec 25).
Lean 4.36.0, Mathlib v4.36.0, Mathlib only.

**Route (`src/MasonRoute/Route.lean`).** Each step is a theorem named by the Definition clause it
instantiates over `k(t)`:

- `meter_exact` (clause 6 meter): `deg divRadical x + deg rad x = deg x`.
- `three_legs`, `coprime_legs` (clause 5+7): `a + b + c = 0` makes the three legs share one Wronskian.
- `pole_law` (clause 6): `divRadical (a*b*c) ∣ wronskian a b`.
- `liouville` (clause 1): `q ∣ F`, `deg F < deg q` ⇒ `F = 0`.
- `budget`: `deg W < deg a + deg b` (not a clause: the global derivation of degree −1).
- `aux_form_vanishes`: if `deg rad(abc) ≤ deg c` then `W = 0`.
- `elimination`: `W = 0`, coprime ⇒ `a' = b' = 0`.
- `route_mason`: the statement of Mathlib's `Polynomial.abc`, assembled from the steps above
  without calling it. `route_mason_char_zero`: Mason for every non-constant triple in char 0.

**Characteristic p (`src/MasonRoute/Descent.lean`).**

- `pullback_escapes`: over `ZMod p`, `X^p + 1 = (X+1)^p` has `W = 0`, all derivatives `0`,
  `deg rad ≤ 2 < p + 1`.
- `derivative_pow_char_eq_zero`: `(d/dt)^p = 0` on `R[X]` in characteristic `p ≠ 0`
  (the jet p-map is zero; the Witt translation derivation's is the next digit, track 48).
- `pth_root_of_derivative_eq_zero`: over a perfect field, `f' = 0` ⇒ `f = g^p`.
- `mason_inseparable`: over a perfect field of characteristic `p`, every non-constant coprime
  triple has `deg a + p^e ≤ p^e · deg rad(abc)` on each leg for some `e`.

Axioms: `[propext, Classical.choice, Quot.sound]` (`check-output.txt`).
Build: `lake exe cache get` in `.lake/packages/mathlib`, then `lake build`; `lake env lean Check.lean`.
