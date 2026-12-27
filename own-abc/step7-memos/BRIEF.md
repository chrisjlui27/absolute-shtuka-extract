# Brief: opening step 7 of our level-2 abc proof (Dec 26 2026)

## Goal (Lui's standard, verbatim)
"A model run at 2, strict, following our understanding of the proof. Importing or writing our own when possible,
making a note of which. Then we would have specifically the pieces we dont understand after."

Level 2 is merged (PR 94). Ledger: `own-abc/LEDGER.md` in the repo (= /mnt/project-files/research/own-abc-level2/LEDGER.md).
Step 7 is the one block marked "not understood": `AbsoluteShtuka.Proof.criterionBudget_of_geometry`, 16,144 release
theorems in its closure. This pass opens it, split into three parts worked in parallel. Another thread is converting
steps 3a, 3b, 4, 5a, 5b, 5h to ours: do NOT touch those (in particular `criterionBudget_of_coprime`,
`wittInterpolation`, `wittElimination`, `auxiliaryForm`, `certificate_mem_nullSpace`, `cutoff_le_tower`).

## What step 7 is in Lean
`src/AbsoluteShtuka/Proof/PrimeSelection.lean`, `Lifts.lean`, `DigitModels.lean`, `Degree.lean`, and
`src/AbsoluteShtuka/AbcFromShtuka.lean` (`maxIdentity_39_of`, `arithmeticCondition_19_of`, `budget_of_geometry`).
The release assembles almost everything from named inputs, e.g.
- `primeConditionDepCoeff : DepCardCondition logSqrtLog := @signIdentityScale prodIdentityStep_2 primeCondition_11 … hzeroDepDepHcont` (24 inputs)
- `arithmeticInProof_60 : MaxLogCondition` = `topSizes` from 22 named conditions (ResidueBoundAssembly/DisjointUnion.lean)
- `degLog_2 d : d.NumberFieldAlgebraMapCondition 2000 := degLog_4 d gaussianRealBound _` (10 fields: filterLocal, box, …)
That makes the level-2 treatment mechanical at the top: our theorem = the assembly, written by us, with every
input an explicit hypothesis; then each input is classified.

## The strict standard for "ours" (same as the ledger)
A Lean proof is **ours** only if (1) it is written here from our plain-math understanding (not copied or re-cut from
the release), and (2) `#audit_ours name` (own-abc/OwnAbc/Audit.lean) finds **zero release theorems** in its closure.
Release *definitions* are allowed (they are the statement's vocabulary). Imported inputs must enter as explicit
hypotheses of our theorems, so they are visible in the statements. Then a separate `example`/`theorem` applies our
theorem to the imported release theorems, and its audit count is the "imported" size.
Each input gets a row: name | plain-math statement | status (ours / imported+understood on paper / imported+not understood) | closure size | where its plain math lives.

## What we already understand (read these first; do not rewrite them)
- /mnt/project-files/research/human-proof-6-11/part1-steps-6-7.md (steps 6–7, [W]/[S]/[P] marks)
- /mnt/project-files/research/human-proof-6-11/addendum-2-I3-L2-L3-L4.md
- /mnt/project-files/research/human-proof-6-11/resists/step7-lift-family.md (upper/lower derived from lifts: [W]; lift family itself [P], with sub-lemmas (a)–(e) in §7)
- /mnt/project-files/research/human-proof-6-11/resists/step7-pinches.md (pinches [W] modulo package facts; step-function calculus nodes 7–9, 11–13, 15 [S]; §5 21-node path; §7 ranked resists)
- /mnt/project-files/research/lift-elimination-gaps/lift-elimination-memo.md, /mnt/project-files/research/proof-gaps-2-5/ (gap3-tor-depcard.md, gap5-constants.md), /mnt/project-files/research/last-three-lemmas/
These were written from reading, without builds. Where your Lean contradicts them, report a numbered Correction.

## Lean setup (shared container, 4 cores, 15 GB RAM)
Repo: /home/user/absolute-shtuka-extract (branch claude/project-thread-wp3h5f). Lean 4.34.1 via elan
(`export PATH=$HOME/.elan/bin:$PATH`). The release extract is being built by the lead; **wait until the file
/tmp/step7-lean-ready exists** before running any Lean. Then:
- Compile single files with `cd /home/user/absolute-shtuka-extract && lake env lean <file>` (run from repo root).
- **Never run `lake build`, `lake update` or `lake exe cache`** (the lead owns the build; parallel lake runs break it).
- Run at most ONE Lean process at a time (three agents share 15 GB). Heavy imports take a few GB and ~1–3 min.
- Put your Lean in your own files only: `own-abc/OwnAbc/S07<Part>/*.lean` (folder given in your task). Your files may
  import release modules (`P.…`, `AbsoluteShtuka.…`) and `OwnAbc.Audit`, not each other's or other OwnAbc modules
  (those aren't built as .olean). Keep a file `own-abc/OwnAbc/S07<Part>/Check.lean`-style section at the bottom of your
  main file with `#audit_ours` lines and `#print axioms`.
- No `sorry`, no new `axiom`. Lean options: `autoImplicit false`.
- If `failed to read file … .ir` appears, tell the lead (vm.max_map_count is already raised).

## Output
1. Lean files in your folder, compiling, with the audit output saved next to them as `audit-output.txt`.
2. A memo at /mnt/project-files/research/step7-core/<part>-memo.md: (a) status table of every input of your part
   (name | plain math | ours / imported-understood / imported-not-understood | closure size | source); (b) the plain
   math you newly wrote, in numbered steps with Lean names; (c) Corrections to the earlier memos; (d) "what remains not
   understood", ranked, each with size and the smallest sub-lemmas a human proof would need.
3. Final message to the lead: 15–25 lines: what became ours (theorem names, audit counts), what is imported and
   understood, what is imported and not understood (with sizes), corrections.
Shared folder /mnt/project-files is a network mount: write only your own files, use trailing slashes on folder
paths, never search the whole folder, re-read a file ~10 s after writing it. Scratch in /tmp/<part>/.
Do not commit or push; the lead does that.
