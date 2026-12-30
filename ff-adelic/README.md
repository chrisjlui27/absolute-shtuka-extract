# Adelic model over F_q(t): first steps (plan item L1, Dec 30)

Goal of L1: Sernau's `AdelicModel` over `F_q(t)` (existence), then test whether the reciprocity layer
specialises to Drinfeld/Lafforgue shtukas there. This folder is the start: the statement in Lean, the
function-field scalars, and a reduction of the one existence step that reads `ℤ`.
Base: `lsernau/abc-lean` @ `6b1a33c` (Lean 4.36.0, Mathlib v4.36.0). Inputs: the Dec 26 memos
`research/function-field-datum/ff-datum-memo.md` and `ff-seed/README.md`.

## Results

**1. The statement compiles.** `FFAdelic.FFAdelicModel Fq` (`New/FF/AdelicModel.lean`) is Sernau's
15-field structure over `K = RatFunc Fq`. Twelve fields are copied verbatim (they only need `[Field K]`).
The three arithmetic ones use the dictionary: finite places `HeightOneSpectrum Fq[X]` with weight
`log #(Fq[X]/P) = deg P · log q`; lattices in a place module over the integral closure of `Fq[X]` in
`K̄`; the Hadamard size with the house `q ^ deg` (the place `∞`). `FFAdelic.Existence Fq` is the L1 target.
It is not proved.

**2. Function-field scalars.** `FFSeed.instValuedSeminormedRing` makes `Fq[X]` a scalar ring of Sernau's
tensor folder exactly as `𝓞 K` is: trivial absolute value, house `‖f‖ = q ^ deg f` as norm
(`FFSeed.house`, built from Mathlib's `cardPowDegree`; no diamond with `Fq[X]`'s ring structure, checked by `rfl`).

**3. The seed over F_q[t] reduces to one statement about counts mod p. Nothing about t is used.**
`HasNonTreeFunctionalOver R` is step 1 (Seed) over any scalar ring; for `𝓞 K` it is Sernau's statement
(`hasNonTreeFunctionalOver_iff`, `Iff.rfl`). Main theorem:

    crossingCollapse_of_not_hasNonTreeFunctionalOver :
      R of characteristic p, trivial absolute value, constants F_p of norm ≤ 1,
      ¬ HasNonTreeFunctionalOver R  →  CrossingCollapse p

and for `F_q[t]`: `hasNonTreeFunctionalOver_polynomial_of_not_crossingCollapse : ¬ CrossingCollapse p →
HasNonTreeFunctionalOver Fq[X]`. `CrossingCollapse p` says: for each `C` and all large `r`, every network
on `n ≤ C r` crossing chords (at most `2^(C r)` input families) is, **modulo p exactly**, an
`F_p`-combination of fewer than `2^r` networks on thin cycles. That is Sernau's `HasThinApproximation`
with error 0 and no modulus `2^b`. The proof is Sernau's `eventually_exists_thinCycles` with one
replacement (`exists_orthogonal_zmod`): his test vectors are short integers read in `𝓞 K`; in
characteristic p they are constant `F_p`-vectors, whose mass is at most the number of inputs, so no
size condition and no transference are needed. Then exact linear algebra over `F_p` closes it.

Consequences:
- The Dec 26 picture "t in place of 2" was not quite right. The modulus `2^b` is replaced by the
  characteristic p, a single digit, and `t` never appears: `F_q`, `F_q[t]` and every function field of
  characteristic p need the same statement, `¬ CrossingCollapse p`.
- So the remaining work (Sernau's `VertexReduction` and `Diagonalization`, about 4,100 lines) becomes a
  hierarchy theorem for planar counts **mod p, with exact identities**. Real values mod 1, the
  truncation errors, and the base-(−2) digits all go away.
- One design point does not carry over as is. Sernau's diagonal loop uses **two** reductions,
  `x₁ ≈ x₂ + 1/4` and `x₂ ≈ x₁ + 1/4`, which is absurd mod 1 because 1/4 + 1/4 ≠ 0. Exactly mod p the
  same loop gives `2 = 0`, which is a contradiction only for **odd p**. In characteristic 2 a loop of three
  reductions (`3 ≠ 0` in F₂) or a one-reduction loop like the VP ≠ VNP paper's `V = 1 + V`
  (`thm_noacc`, which already works over finite fields) is needed.
- Nearest existing exact argument: Anthropic's *VP ≠ VNP over every field* (github.com/anthropics/formal-math,
  `vp-vnp/`, paper §2.4): its contracting case ends in an exact diagonalization over a finite field. Sernau's
  seed cites it for the wire metric. Porting should start from there, not from the ℝ/ℤ version.

## Not done / open

- `¬ CrossingCollapse p` (the char-p vertex reduction + diagonal argument). Not attempted beyond the plan
  above. No argument yet that it is true; the cut-rank bound alone cannot refute it (mixed thin cycles beat
  it, as Sernau's own docstring example shows).
- Steps 2–4 of existence over `F_q(t)` (Liouville by minimality, Hahn–Banach height, Markov–Kakutani mean).
  The Dec 26 memo says they use `K` only through the product-formula inequality. They are not re-proved here.
- Whether gln's Reciprocity layer specialises to Drinfeld shtukas (the second half of L1).

## Files

| file | contents |
|---|---|
| `New/FF/SeedReduction.lean` | `house`, `instValuedSeminormedRing`, `HasNonTreeFunctionalOver`, `exists_orthogonal_zmod`, `CrossingCollapse`, the reduction theorems |
| `New/FF/WeilCircle.lean` | residue sizes generate q^ℤ over F_q[t]; log 2, log 3 dense over ℚ (interface test, `interface-test/memo.md`) |
| `New/FF/AdelicModel.lean` | `FFAdelic.LocalLattices`, `GlobalLattices`, `weight`, `hadamardSize`, `FFAdelicModel`, `Existence` |
| `CheckFF.lean`, `check-output.txt` | axioms: `propext`, `Classical.choice`, `Quot.sound` only; no `sorry` |
| `setup.sh` | builds the two files in a fresh copy of Sernau's tree |
