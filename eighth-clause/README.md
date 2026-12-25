# Eighth clause: Frobenius at the counted primes

Declaration-level dependency check of the Riemann hypothesis and abc proofs in
`lsernau/abc-lean` @ 6b1a33c (Lean v4.36.0), and the memo `eighth-clause-memo.md`.

- `DepCheck.lean`: `#depreport root "out" targets…` walks the constants used by the
  type and value of `root` (theorem/definition/opaque values, constructors, recursors) and
  prints a path to each target. Imports only `Lean`.
- `RH.lean`, `Sub.lean`, `ABC.lean`: the runs. They import `Theorems.Riemann` /
  `Theorems.Abc` from the abc-lean tree, so they are run there, not built by this repo's lakefile.
- `reports/`: outputs. Main results: `Theorems.riemannHypothesis` depends on
  `ModP.SpectralMeasure.exists_isTeichmullerAction` (path in `rh-report.txt`);
  `Theorems.abc` uses no `SplittingHoms.IsFrobenius`, swap, `IsLocalPairing` or `discPairing`
  (`abc-report.txt`); RH-only / abc-only / shared `New` modules at declaration level.

Reproduce: in abc-lean, `lake exe cache get && lake build Theorems.Riemann Theorems.Abc`
(about 65 CPU-minutes), then
`lean -o D/DepCheck.olean DepCheck.lean` and
`LEAN_PATH=$(lake env printenv LEAN_PATH):D lean RH.lean` (report paths are absolute; edit them).
