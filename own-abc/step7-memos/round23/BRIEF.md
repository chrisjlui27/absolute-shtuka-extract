# Brief, round 23 of step 7 (Dec 27 2026): the five pieces we don't understand

Lui, Dec 27: "Start on the five step 7 pieces, and go to next steps on making abc theorem more ours."
Round 1 (PR 99, merged) split step 7 into ours/imported; the residue is listed in `own-abc/STEP7.md`
(repo /home/user/absolute-shtuka-extract, branch claude/project-thread-wp3h5f = main + nothing yet).
Read first: own-abc/STEP7.md, the round-1 memo for your piece in own-abc/step7-memos/, and the round-1 Lean in
own-abc/OwnAbc/S07Lifts, S07Pinch, S07Degree (reuse its `#audit_proof`/`#audit_direct` commands).

Goal for each piece: (1) read the release proof below the round-1 leaf and write plain math, numbered, with Lean
names, until it is understood or you can name the exact sub-lemma where understanding stops (and why: classical
fact we can cite? genuinely new? pure bookkeeping?); (2) wherever a layer is understood, write our own Lean for it
with the deeper pieces as explicit hypotheses (same standard: the proof adds 0 release theorems beyond its
statement's vocabulary), so the imported leaves shrink and become more specific; (3) measure every new leaf.
Prefer depth on the biggest piece over breadth. A precise "stops here, and here is why" counts as progress.

Rules (shared 4-core, 15 GB container):
- Lean 4.34.1: `export PATH=$HOME/.elan/bin:$PATH`; release is already built. Compile only with
  `cd /home/user/absolute-shtuka-extract && lake env lean <file>`. Never run lake build/update/cache.
- At most ONE Lean process of yours at a time (three agents share the machine). If `failed to read file … .ir`,
  run `sysctl -w vm.max_map_count=262144` once.
- Write Lean only in your own folder (given in your task); import release modules and OwnAbc.Audit only. No sorry,
  no new axiom, autoImplicit false. Save audit output as audit-output.txt in your folder.
- Memo: /mnt/project-files/research/step7-core/round23/<piece>-memo.md: status table (piece | before | now | Lean |
  size), plain math, corrections to round 1, ranked what still resists with smallest sub-lemmas. Network mount:
  write only your files, re-read ~10 s after writing.
- Do not commit or push. Final message to the lead: 15–25 lines, what moved, sizes before/after, where it stops.
