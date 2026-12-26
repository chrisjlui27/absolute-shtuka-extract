# L-function reread of the Lean

Declaration-level dependency audit of `lsernau/abc-lean` @ 6b1a33c and a graph-level scan of the
release reading edition @ d4095ec, asking where L-functions enter and where they meet abc. Read `memo.md`.

- `Run.lean` + `DepCheck.lean`: run inside abc-lean after
  `lake build Theorems.Riemann Theorems.Abc Theorems.Artin Theorems.SerreUniformity Theorems.ZilberPink Theorems.Szpiro Theorems.NumberFields Theorems.Torsion`
  (22,001 jobs with the Mathlib cache). Output paths in `Run.lean` are relative; edit as needed.
- `reports/*.txt`, `*.modules`: closure reports for 10 roots; `consts/` has the abc and RH constant lists (gzip).
- `reports/scan-out.json`: release scan (Mathlib references per explorer view); `scripts/scan.py`, `orphan.py`.
- `reports/sclosure-out.csv`: Sernau import closures per theorem file; `scripts/sclosure.py`.
