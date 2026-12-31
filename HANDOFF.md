# Handoff for Tuesday 5 January 2027

*Written 31 Dec 2026, when Lui paused the project for the week ("After this round, lets pause for this week").
Final: includes the closing states of the three threads that finished their round on Dec 31.
Copies: `/mnt/project-files/handoff-jan5/HANDOFF.md` and repo `HANDOFF.md`. Register of targets:
`research/OPEN-TARGETS.md`. Marks: [L] compiled Lean, [P] written proof, [C] read in source, [I] inference.*

## 1. The week in one paragraph

Two goals ran this week. **Goal 2, own the abc proof (T2)**, ground on in four parallel threads: steps 1–5 are all
ours since Dec 29; this week step 6's laws became ours, step 9 became ours except the one input it shares with step 10,
step 10's rigidity lemma became ours modulo CN, and step 7's two big blocks were taken down layer by layer (the
`subLeGen` compatibility is now 0 beyond its vocabulary; the Gaussian groundwork's Pythagoras count fell 913 → 469,
and none of what remains is Gaussian). **The Definition side** got a register of open targets (Dec 30), statement v5
on gln's `AdelicModel`, a consolidated no-go table, an F_q(t) model statement with the seed reduced to one mod-p
statement, a shtuka interface test, and the Gestalten reading. **Nothing this week moved T1** (an explicit model)
toward a solution; its no-go table and requirement list are complete.

## 2. Unmerged PRs (repo `chrisjlui27/absolute-shtuka-extract`)

| PR | Thread | What | State on Dec 31 | Note |
|---|---|---|---|---|
| 118 | Understand step 7's analytic core | Step 7 rounds 7–24 (40 folders `S07R7*`…`S07R24*`) | open; main merged in, STEP7.md conflict fixed | Paused after round 24. Thread note: `research/step7-core/HANDOFF-tuesday.md`. Also edits `OPEN-TARGETS.md`. |
| 119 | Make more of the abc proof our own | Step 10 rigidity ours modulo CN; CN unit-matrix splitting ours | open, no review | Touches `own-abc/LEDGER.md` |
| 120 | Bridge the torus spine to abc's second half | Step 6.A's two generic layers (Zorn, invariant solution) ours | open | Touches `LEDGER.md`, `STEP6.md` |
| 121 | Own existence steps 8, 9 and 11 | Step 9 C2, duality, rerouting ours; step 8 parity piece; step 11 measured | open, stopped clean | Touches `LEDGER.md` |
| 122 | Own step 7's Gaussian groundwork | Docs only: thread handoff `own-abc/step7-memos/gaussian-handoff/HANDOFF-tue.md`, T2 line, STEP7 pause note (all Lean merged in PR 117) | open | Also edits `OPEN-TARGETS.md` and `STEP7.md`. |
| (this thread's PR) | Write the handoff | this file, reconciled `OPEN-TARGETS.md`, ledger status note, PLAN-v2 status | open, docs only | Its `OPEN-TARGETS.md` already contains 118's and 122's edits: on conflict take this PR's version. |

**Merge order suggested:** 120 → 119 → 121 (each touches a different row of `LEDGER.md`; expect small textual
conflicts in the header/totals lines, resolve by keeping both rows), then 118 → 122 (both touch `STEP7.md` and
`OPEN-TARGETS.md`), then this thread's docs PR last. Merging needs Lui's go-ahead; no
thread has standing permission.

## 3. Per target

### T1. An explicit adelic model (the constructive target)

- **Where it stands.** Open, new mathematics. The classical Schmidt model passes 14 of 15 fields; all non-constructive
  content is the nonzero layer. No-go table complete (atomic, finite-dimensional, distributive, XOR, Hilbert at every
  finite level, Crofton, tree-like, fibred, moment/GIT, tensor networks, Smith forms; `PackingNoGo` added Dec 30).
- **This week.** Nothing toward a solution. Every T2 result this week says "T1 does not move": the spectral point in
  step 9's duality comes from compactness, not a construction [L, PR 121].
- **Open.** Mixed laws (atom + continuous part); does a GaussianModel imply a non-tree point; do step-3 slopes converge.
- **First move Tuesday.** None directly (curved-point hunts stay on the STOP list). The live lever is T4's
  orthogonality-only rewrite, which would readmit atomic laws.

### T2. Own the abc proof

- **Where it stands.** Steps 1–5 ours (0 release theorems). Top counts (Dec 29): `abc_of_datum` 15,974, `abc` 24,466;
  these totals have not been re-measured since, because the week's step 6–11 work sits in unmerged PRs and in
  `_of`/`_own` theorems with named hypotheses rather than in the top theorem.
- **Step 6** [L, PRs 114 merged, 120 open]: laws E1, E2 (subadditive), Schmidt, 6.B submodularity ours (0 beyond
  vocabulary); 6.A's Zorn and invariant-solution layers ours; 6.A's layer 3 still imported (802 beyond vocabulary:
  no cycle gains 717, span 309); the nine estimates at 2000 not understood; `deg ⊤ = 0` belongs to the Gaussian side.
- **Step 7** [L, PRs 115, 117 merged; 118 open]: `subLeGen` 0 beyond vocabulary (round 13); Frobenius-limit core,
  cell evaluation, finite-level HN (only 143), Gram arithmetic, Witt nodes 11–14 ours; the lift family rests on one
  theorem `castGtNeSec` (spectral measure = log measure), whose weight is a star collapse whose unsourced step was
  identified as known in kind (Katz/Gieseker divided powers + Steinberg SL₂; round 23). Gaussian groundwork:
  Pythagoras 469 (~315 shared vocabulary that only a definitions refactor moves; single pieces ≤ 10 each, `conj'`
  next). Round 24 owned the jet filtration (`jetF`, = release by `rfl`; `addBound_8` 153 → 110 beyond vocabulary) and
  closed the Weyl-conjugation block. Open, ranked: lattice quotient `LatQuotJ` (~90 beyond vocabulary), shared grading
  calculus (~74) and `existsSpanUniv` (27), graded subquotients `grImpl` (≤ 65, needs a rebuild plan), small leaves
  (`SymInv`, Riemann–Roch remainders, Kummer congruence `valuationBound_47`). The thread's verdict: every block is
  classical in kind and its layers are ours; what is left is refactoring of release definitions.
- **Step 8** [L, PR 121]: parity endgame ours; step 8 = `Compression → False` with `Compression` (cheap crossing +
  routing ⇒ compressed half-identity, ~3,185 decls of universality) the named import.
- **Step 9** [L, PR 121]: ours given only four-point ⇒ flat (step 10) and step 8's input (`step9_own''''`, 0).
- **Step 10** [L, PR 119]: rigidity ours modulo CN; CN splitting ours; CN for valuation metrics still imported
  (231 release theorems in 24 files, ~4,000 lines; list in `own-abc/step10-memos/cn-release-closure-by-file.txt`).
- **Step 11** [measured, PR 121]: 11a 4,550 (rank as far-field slope + Gaussian law 3,333; prime functionals 2,172),
  11b 3,728; smallest real stage binary ⇒ mixed seed (1,147).
- **First moves Tuesday.** (1) Merge the open PRs (order above) and re-measure `abc_of_datum` and `abc` once, so the
  week's work shows in the top numbers. (2) CN for valuation metrics (unblocks step 9's last input and the step 10
  bridge). (3) Step 7: decide with Lui whether step 7 is "understood enough" (both step 7 threads lean yes) or
  continue with `LatQuotJ`, the grading base and `conj'`, i.e. owning release definitions as a refactor. (4) Step 11's binary ⇒ mixed seed, or step 8's `Compression`.

### T3. Bridge the torus spine to abc's second half (step 6)

- **Where it stands.** Act two is triple-free [checked]; H2 is now **compiled**: an Arakelov degree gives gln's
  `SubspaceHeight` laws (`Step6Map.ofArakelovDegree`, PR 114 merged). The thread then turned to owning step 6 (T2).
- **Open.** The cusp-torus conjecture (act two swaps the Frey torus for 𝔾_m, the Tate curve at q = 0); JetCurve
  parabolic weights vs Legendre monodromy; a model map, not just a height-package map.
- **First move Tuesday.** The cusp-torus conjecture against gln's `JetCurve.torus` in the abc closure (source + one
  numeric check), since it is the only T3 item that is a map rather than a shape.

### T4. Which model fields are needed

- **Where it stands.** Every field is read by abc, RH and FM; `lattice_step_mem_uIcc` by none. **Drop test done**
  [L, PR 110]: gln's `nonneg` and `top_le` replaced by one weaker shift-invariant field `top_sub_le`; abc, RH and FM
  rebuild (326 modules, 0 errors). So those two fields are a normalisation plus one inequality. Gaussian law not
  needed; any c > 0 suffices.
- **Open.** The orthogonality-only rewrite of steps 3 and 5 (no rotation equation); if it works, atomic laws come
  back for T1.
- **First move Tuesday.** Scope that rewrite: list where Sernau's steps 3 and 5 read `F(ψx) = ι₀F(ax) ∔ ι₁F(bx)`
  and whether orthogonality of copies suffices at each site (source reading, no build).

### T5. A model over F_q(t) and the shtuka test

- **Where it stands.** Statement compiles; the seed reduces to `¬ CrossingCollapse p`, one exact mod-p statement
  [L, PR 107]. gln's `ShtukaOf` over F_q(t) is not Drinfeld and a constant Z passes it [L, PR 111].
- **Open.** `¬ CrossingCollapse p` (port from the VP ≠ VNP exact diagonalization; char 2 needs the one-step loop from
  anthropics/formal-math `thm_noacc`); steps 2–4 over F_q(t); the Drinfeld comparison.
- **First move Tuesday.** Odd p first: redo Sernau's VertexReduction + Diagonalization mod p with exact identities.

### T6. Open items of the Definition statement (v5)

- **Where it stands.** v5 on gln's `AdelicModel` (PR 106): functoriality (compatible systems) and exact Gaussian law
  are gln theorems for good models. Good models are convex; "good + exact products" looks extreme-point only [P, no
  Lean]. No map either way between good models and gln's World.
- **Open.** N4, N5 (is the 0.8806 ceiling attained), mixing convexity in Lean, good model ⇒ World, clause F as one
  Lean statement.
- **First move Tuesday.** Low priority; take only if T2 merges stall.

### T7. Is the object a shtuka in Scholze's sense

- **Where it stands.** `ShtukaOf` matches the (K_p × ℝ>0)/(F × p)^ℤ shape at p only. Gestalten reading (Dec 30):
  gln's `pencilFibre_smul_leAlong` matches Scholze's Frobenius periodicity of the flow on [M(F_p)]; the Frobenius step
  is exact, the only lax step is one carry at node p−1 → 0. Check passed in weak form (a gln lemma, not a model field).
- **Open.** Is gln's existential `hn` homogeneous (if yes, s = inverse weight of the Arakelov height term); a proved
  map or no-map between a model field and a piece of Scholze's definition.
- **First move Tuesday.** The homogeneity question (source reading of gln's World construction).

## 4. Recommended first moves on Tuesday, ranked

1. **Merge the four open PRs** (after 118's conflict fix) and **re-measure the top theorems** once. Cheapest, and it
   turns a week of `_own` theorems into one honest number per step.
2. **CN for valuation metrics** (T2): the single import shared by steps 9 and 10.
3. **Decide the step 7 endgame with Lui**: declare step 7 understood (residue = release definitions and vocabulary),
   or refactor the definitions (`LatQuotJ`, grading base, renaming group, rank axioms). Optional: a short plain-math
   note on the uncited SL₂ realisation, the one place step 7 combines known pieces in an unpublished way.
4. **T4 orthogonality-only scoping**: the only route that could change T1.
5. **T5 odd-p `¬ CrossingCollapse p`.**

Neon: the stopping-point package is ready (`neon-audit-dec31/neon-feedback-dec31.txt`), not sent.

## 5. Restarting work

- Containers do not keep the toolchain: Lean 4.34.1 (own-abc, gln) / 4.36.0 (Sernau tree) via elan from
  raw.githubusercontent + release tarball unpacked with python `zstandard`; `lake exe cache get` works.
- `sysctl -w vm.max_map_count=262144` before big builds ("failed to read file ….olean.private").
- Build times: full `OwnAbc.Check` ~45 min; release `S11Existence` ~90 min; step 7 audits >20 min and ~7 GB each;
  a S07G1 file 2–5 min.
- Branches: restart each thread branch from `main` after its PR merges.
- Audit gotchas (auto-generated `.eq_1`/`.congr_simp` lemmas and Prop-structure projections count as release
  theorems): see the memory notes own-abc-level2, step7-gaussian-groundwork, own-existence-steps-8-9-11.
- Per-thread handoffs: step 7 core `research/step7-core/HANDOFF-tuesday.md`; Gaussian groundwork
  `research/step7-core/gaussian-handoff/HANDOFF-tue.md`; existence steps 8, 9, 11: memory note and PR 121 body
  (resume at step 11's binary ⇒ mixed-alphabet seed, 1,147, or step 8's `Compression`; release `S11Existence` build
  ~90 min, oleans do not survive the container).

## 6. Still paused or stopped

Goal 4 (other theorems); constants work (MUX q, carry costs, ℓ-Bini, W2); curved-point hunts; adeles rounds;
Ш bound, ideal Waring; adjoint-Selmer numerics. Plan C (Fable math + attribution adversaries) still owed "later".
