# rotations-shears

Lean checks for the memo "A model with rotations and shears: one shear line is explicit, three
bits hit the Fano plane" (Dec 23 2026, project folder `research/rotations-shears-fable/`).

Standalone over Mathlib (Lean 4.34.1, Mathlib `d13f23b`); it does not import the root extract.

- `RotationsShears/Fano.lean`: `fano_bot`. Seven submodules arranged as the points of the Fano
  plane (a frame of three independent ones, and the third point of each line inside the sum of the
  other two) force the seventh to be zero when 2 acts injectively. No dimension hypothesis, so it
  covers every multiplicity. This is the obstruction to a reflection-type frame model of the
  Gaussian layer on three bits over a field of characteristic not 2.
- `RotationsShears/Line.lean`: the two integer matrices by which the shears of one line
  `{a, b, a xor b}` act on the fibre plane; relations of `S₃` and incidences with the three lines.

Build: `lake build`, then `lake env lean Check.lean` for the axiom audit (`check-output.txt`).
