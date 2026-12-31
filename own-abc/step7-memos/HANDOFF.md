# Step 7 handoff for Tuesday (written Dec 31, 2026)

Thread: "Understand step 7's analytic core". Lui, Dec 31: "After this round, lets pause for this week. Write a
handoff for next Tuesday, and update all relevant planning documents as final step."

**Targets moved (OPEN-TARGETS.md):** T2 (own the abc proof) only. Nothing here moves T1 (the explicit non-tree
point); step 7's analytic core is downstream of the existence of the geometry and never constructs the Gaussian
layer. Round 21's finding (castGtNeSec is domination + rigidity, not Weyl) touches T3 only as a fact about where
the log measure enters.

## Where things stand

- **PR 118** (branch `claude/project-thread-wp3h5f`): rounds 7–24, 40 Lean folders `own-abc/OwnAbc/S07R7*`…`S07R24*`,
  memos `own-abc/step7-memos/round7..round24`. Main merged in Dec 31 (the conflict was one line of STEP7.md's
  ranked residue with the Gaussian-groundwork thread). No CI is configured on the repo; no review comments. Needs
  Lui to merge. Earlier rounds merged: PRs 99, 101, 103, 104, 108, 115.
- Ledger: `own-abc/STEP7.md` (sections Round 1–24), copy at `/mnt/project-files/research/step7-core/STEP7.md`.
- Audit standard: "ours" = 0 release theorems cited by our proofs, 0 beyond statement vocabulary; deeper pieces are
  `Facts` structures typed `type_of% @releaseLemma`. Plugs must list every field (round-18 "all-ours" sizes made with
  `{ x with … }` are upper bounds).

## What is understood (all layers ours, classical in kind)

1. Assembly of lift family and pinches, level-condition calculus (window bookkeeping), choice of p, clean prime q.
2. Rank invariance (rowHaEq), plane count (Bose NᵀN = pI + J), Pythagoras identity.
3. Frobenius-limit core: contraction on the CAT(0) filtration cone; cell evaluation by continuity; CN at every t.
4. Parabolic weight: explicit McShane formula Φ'; `subLeGen` 479/0; jet Gram arithmetic = one exact sequence
   (EvalSplit), proved outright; own jet filtration `jetF` (= release by rfl).
5. Partner/opposite constructions: tail signatures (Langer strong HN), Kleiner–Leeb / Tits opposite via ultraproduct.
6. Lift family T3–T5: `castGtNeSec` (Z.m = D.m) by domination + equal mass + rigidity; domination =
   `hLMonoFibreGt` = classical fibre computation (rank-2 parabolic on P¹) + realisation + atom removal.
7. Realisation (`stepEqOnePoint`): known in kind (Katz/Gieseker divided-power compatibility via Lucas, G_a
   divided-power actions, Steinberg SL₂ presentation); only the combination is uncited (nearest: Wakabayashi,
   dormant opers, arXiv:2201.11266). Weyl-conjugation block closed in round 24.

## What is open (ranked)

1. **Lattice quotient** `LatQuotJ` (93/88/87 beyond vocabulary under `existsSub`, `powBoundInProof_565`,
   `algebraMapEqIsUnit`): the metric quotient itself is ours given it. Biggest single item.
2. **Shared grading calculus** (74 of the 147 outside the core under `stepEqOnePoint`) and `existsSpanUniv`
   (27): framework bookkeeping, one base each.
3. **Graded subquotient system** `grImpl` (≤ 65): needs the release proofs that use it rebuilt, since it sits inside
   them.
4. Small: `SymInv` (~16); Riemann–Roch remainders `rangeEqPow_3`, `addLeRange`, `aevalIdentityLeRangeBound`;
   Kummer congruence `valuationBound_47` under Witt nodes.
5. Not this thread: Gaussian groundwork (469, thread "Own step 7's Gaussian groundwork", PR 117 merged); steps 3–5
   and 10 (other threads); step 6 has no ledger row.

Nothing in the list is unread mathematics. What is left is release definitions and vocabulary; the returns per
round have been diminishing since round 17.

## Suggested next steps for Tuesday

1. Lui merges PR 118 (restart the branch from main afterwards).
2. Decide whether step 7 is "understood enough": the honest summary is yes, every block is classical in kind and
   its layers are ours; owning the remaining ~300 is refactoring of release definitions.
3. If continuing: own `LatQuotJ` (one round), then the grading base (one round); `grImpl` only with a rebuild plan.
4. Package step 7 for Neon in the one-file txt format (Lui, Dec 30: "at a stopping point"); this pause is such a
   point, but a Neon round was deferred "until next set of results", so it waits for Lui.
5. Write the uncited SL₂ realisation as a short plain-math note (it is the one place step 7 combines known
   pieces in an unpublished way).

## How to run a round

Brief at `research/step7-core/roundN/BRIEF.md` (copy the previous one); 1–2 agents write Lean in
`own-abc/OwnAbc/S07RN*/` with per-round `/tmp/rNN-x/` scratch dirs; build with
`sysctl -w vm.max_map_count=262144; lake build OwnAbc.S07RNx.Y` in the background with a long timeout (audits take
~20 min and ~7 GB each); append a Round N section to STEP7.md, copy memos, push, update PR body.
