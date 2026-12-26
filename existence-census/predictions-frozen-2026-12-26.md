# Predictions frozen before the existence census

Frozen: 2026-12-26, 05:15 UTC, before any release source, explorer graph or Sernau file was opened in this thread.
Basis: project memory and research/next-steps-debate/synthesis.md only.
This file is not to be edited after the census starts. Corrections go in the census report.

## What was already known when this was frozen (does not count as confirmation)

- K1. Dec 18 referee pass 2: `ArithmeticGaussianGeometry` and its existence theorem are in the proof closure of all 56 statement parts of the release.
- K2. Rational abc reads the geometry at one site (track 27), via `Nonempty ArithmeticGaussianGeometry`.
- K3. In Sernau's refactored tree, abc reads `AdelicModel.nonempty ℚ` and RH reads `AdelicModel.nonempty L` once, L Galois containing √−1 (PR 72).
- K4. Five non-abc parts (BMY, Lang–Vojta finiteness, Bombieri–Lang FromEquations, Shafarevich ×2) use the per-prime CAT(0) product, the λ-line field and the S-modified degree. These are fields of the same geometry object as far as we know, not a second existence statement.
- K5. Existence itself is proved by Zorn + compactness + Hahn–Banach + ultrafilter (release) or invariant mean (Sernau).

## Definitions used to score

- Release part: one of the 56 statement parts with an explorer graph in the Sutherland repo.
- Existence site: a theorem in a part's proof closure whose statement is `Nonempty S` or `∃ x : S, …` for a structure S carrying axioms, whose proof uses choice through a soft device (Zorn, compactness, ultrafilter/ultralimit, Hahn–Banach, invariant mean, Baire), and whose witness is then used by the rest of the proof as a hypothesis-like object (the proof never looks inside the witness, only at its fields).
- Not an existence site: constructed mathematics (explicit definitions, even if noncomputable), ordinary Mathlib choice (bases, algebraic closures, Haar measure, Frobenius elements), ∃ of a number or a prime found by counting.
- "The one existence statement": release `Nonempty ArithmeticGaussianGeometry` (and the structures it is literally built from in the same chain: the flat, the functional axioms), or Sernau `AdelicModel.nonempty K`.

## Predictions

- P1. Every one of the 56 release parts has exactly one existence site in the above sense, the one existence statement. No part has a second, independent one.
- P2. Nothing else is data: no part takes as hypothesis-like input any other non-constructed structure. In particular Frobenius structures, A_inf-type objects, Witt actions, CAT(0) spaces and Kodaira–Spencer classes, wherever they occur, are either explicit constructions or theorems about the one object.
- P3. v0 paragraph (Builder's wording): an object over a number field K is the classical Schmidt height datum of a+b=c at every place (∞ included) together with a nonzero, rotation- and local-permutation-equivariant, homogeneous information layer with Chernoff tails satisfying norm_sq_eq; such layers exist only non-constructively and form a set, not a point; Frobenius, the swap carry and the Kodaira–Spencer class are theorems about any of them, not data.
- P4. Most embarrassing outcome named in advance: the Zilber–Pink part (its step 16, A_inf) reads non-constructive structure beyond the one existence statement.

## The K question (the debate gave no prediction; recorded here as this thread's guess, marked as such)

- G1 (guess). The release calls existence at one fixed base only (ℚ, no K parameter), so "one object serves every K" holds trivially in the release: number-field parts reach K through constructions on top of the one object over ℚ.
- G2 (guess). Sernau's tree has `AdelicModel K` parametrised by K, has no base-change or restriction lemma between `AdelicModel K` and `AdelicModel K'`, and each consumer calls `nonempty` at its own K. So functoriality in K is neither proved nor used there.
- G3 (guess). No part calls existence at infinitely many K or at a K depending on the input in a way that would need compatibility between the objects.

## Outcomes

- Confirm: P1 and P2 hold for all 56 parts. Then the pruned datum can be called the single non-constructive input of the whole release (still not "Alpöge's Definition").
- Kill: some part has a second existence site, or reads a non-constructed structure not derived from the one object. Then the pruned datum is "the input of abc and RH", and the second site becomes the next thing to read.
- Partial: one statement in all parts, but some parts read fields or consequences that the pruned datum (what abc and RH read) does not have. Then the pruned datum is too small and the fields it lacks get listed.
- G1–G3 are scored separately and do not affect confirm/kill.

## Conjectures outside the frozen paragraph (not tested by the census)

Non-tree spectral point; local components entropy mod p and x log|x|; the layer's non-commutativity is the carry.
