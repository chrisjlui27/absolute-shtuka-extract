# abc through L-functions and motives

Memo: `memo.md`. Lean: `src/AbsoluteShtuka/LFunctions/ModularDegree.lean` plus the 248 orphan files of release project 10
listed in `orphan-files.txt` (copied into `src/P/SzpiroConjecture/` with `demodule.py`, which strips module-system syntax).

Build: `lake build AbsoluteShtuka.LFunctions.ModularDegree` (11,681 jobs, completed Dec 26 with the Mathlib cache).
`lake env lean l-functions-motives/Axioms.lean` prints only propext, Classical.choice, Quot.sound.

Numerics: `python3 frey.py` (needs `pip install cypari2`), then `resid.py`.

Dec 26 follow-up: the modularity hypothesis is discharged with OpenAI's compiled modularity theorem in
`src/AbsoluteShtuka/LFunctions/Unconditional.lean` (setup and closure in `modularity/README.md`):
`modularDegree_le_unconditional`, `modularDegree_le_conductor_semistable`,
`modularDegree_le_conductor_of_newformFact`. Build: `lake build AbsoluteShtuka.LFunctions.Unconditional`.
