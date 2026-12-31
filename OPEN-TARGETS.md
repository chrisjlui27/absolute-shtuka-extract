# Open targets register

*Started 30 Dec 2026, at Lui's request: "The wider constructive target should be an open problem that we check
all results against." Every new result, memo or PR should say which target(s) below it moves, and how, using
each target's check. Keep this file short; update a target's status line rather than adding prose.
Marks: [L] compiled Lean, [P] written proof, [C] read in source, [I] inference.*

## How to use

For a new result, answer three questions and write the answers at the top of its memo:
1. **Which target?** (T1–T7, or "none": an audit or a side result is fine, but say so.)
2. **Which column moves?** *Proved* (a step toward a solution), *Ruled out* (a new no-go), *Requirements*
   (what a solution must satisfy got sharper or weaker), or *nothing* (restatement).
3. **Does it pass the target's check?** If not, it does not count as progress on that target.

---

## T1. An explicit adelic model (the wider constructive target)

**Problem.** Construct, explicitly (a named object, no proof by contradiction, no Zorn or ultrafilter choice), a
model of the weakest layer abc reads: Sernau's `LocalLogVolumeFamily ℚ`, i.e. the classical Schmidt height datum
plus a **nonzero** layer F that is homogeneous, invariant under local permutations and rotations, has a Chernoff
tail, and satisfies `norm_sq_eq` with some c > 0. Along every route we know, this is equivalent to giving an
**explicit non-tree (curved, planar crossing) point of Strassen's asymptotic spectrum** at ≥ 4 sites, together
with its values on joint laws (sums of GHZ networks sharing legs).

So yes: a constructive definition of a non-tree spectral point is the current form of T1. It is the only known
route, not the problem itself; a model built another way would also solve T1.

**Proved.** The classical model (W = ℚ, F = 0, ℤ_p lattices, η = log Schmidt height) passes 14 of 15 fields and
fails only `norm_sq_eq` [L, PR 14], so all non-constructive content is the nonzero layer. The crossing point gives
the layer through curvature, with an explicit scale from half-perimeters [L, PR 17]. Any c > 0 works for abc
(c only moves the constant) [L, PR 73]. Ultrafilters in the chain are removable or replaceable by compactness, so
ZF + DC is expected to suffice [one step L, rest I; S3 note §4]. Existence itself is non-constructive: the seed is a
proof by contradiction.

**Ruled out** (table in `nogo-comparison/nogo-comparison-note.md` §2): atomic laws, finite-dimensional or
countable-range W (`AtomicLaw` = the "flat apartment" no-go) [L]; finite-dimensional World (`PackingNoGo`) [L];
distributive or event layers, including on 𝔸/ℚ (`CommutativeNoGo`) [L/P]; cancelling ∔ (XOR) [P]; Hilbert/Gram
layers at every finite level m ≥ 3 (`AffineLayer`) [L]; Crofton or averaged flats [L, PR 4]; support-type and all
tree-like points [L, PR 17]; cut-weighted quantum functionals (Botero et al. 2604.18283); fibred continuous
geometries (rotations + shears) [L]; moment polytopes/GIT, tensor networks, {2,∞} Smith forms (Dec 23 memos).

**A solution must be:** atomless; non-distributive; non-linear at every finite level; curved (positive Gaussian
exponent from GHZ rates, tree and κ = 0 metrics give 0); non-fibred; exact on the rotation equation
`F(ψx) = ι₀F(ax) ∔ ι₁F(bx)` (abc reads it in steps 3 and 5); defined on joint laws; and c ≤ 0.8806.

**Check.** Does the result (a) name an object or a finite procedure, (b) avoid every row of the no-go table, saying
which hypothesis it drops, and (c) give values on joint laws, not only on single GHZ networks? A result that only
*weakens the requirements* (see T4: abc reading orthogonality instead of the rotation equation would readmit atomic
laws) moves T1 too, and should say so.

**Status.** Open, new mathematics. Curved-point hunts have been on the STOP list since Dec 26
(`next-steps-debate`). Reopen only with a mechanism not already in the no-go table. Open sub-items: mixed laws
(atom + continuous part); does a GaussianModel imply a non-tree point (the converse); do step-3 slopes converge.

## T2. Own the abc proof

**Problem.** A Lean proof of abc whose ledger shows 0 release theorems in the proof beyond statement vocabulary
(own-abc `LEDGER.md`, `STEP7.md`).
**Status at the Dec 31 pause** (details: `handoff-jan5/HANDOFF.md`; ledger `own-abc/LEDGER.md`, `STEP6.md`, `STEP7.md`).
**Proved.** Steps 1–5 all ours (PR 100). **Step 6** [L]: laws E1, E2 (subadditive), Schmidt, 6.B submodularity ours,
0 beyond vocabulary (PR 114); 6.A's Zorn and invariant-solution layers ours (PR 120, open). **Step 7** [L]: assembly of
lift family and pinches, level-condition calculus, plane count (Bose NᵀN = pI + J), Pythagoras assembly, choice of p,
clean prime q (PRs 101, 103, 108); rounds 6–24 (PR 115 merged, PR 118 open, paused; handoff
`step7-core/HANDOFF-tuesday.md`): rank invariance, Frobenius-limit core (contraction on the CAT(0) cone), `subLeGen`
(479/0), jet Gram arithmetic, Witt nodes 11–14, partner and opposite constructions, `castGtNeSec` (domination + equal
mass + rigidity), the SL₂ realisation (known in kind: Katz/Gieseker + Steinberg; combination uncited), the
Weyl-conjugation block, own jet filtration. Gaussian groundwork G1–G12 (PR 117 merged; handoff PR 122): Pythagoras
913 → 469, none of the residue Gaussian-specific. **Step 8** [L, PR 121]: parity endgame ours; step 8 =
`Compression → False`. **Step 9** [L, PR 121]: C1, C2, duality, rerouting ours; LB from step 8's input and four-point ⇒
flat only. **Step 10** [L, PR 119]: rigidity ours modulo CN; CN's unit-matrix splitting ours.
**Remaining (imported).** Step 6: 6.A layer 3 (802 beyond vocabulary), the nine estimates at 2000, `deg ⊤ = 0`
(Gaussian side). Step 7: release definitions and shared vocabulary, not unread mathematics: lattice quotient `LatQuotJ`
(~90), grading calculus (~74), `grImpl` (≤ 65); Gaussian groundwork ~315 shared vocabulary + single pieces ≤ 10
(`conj'` next). Step 8: `Compression` (universality, ~3,185 decls). Steps 9–10: CN for valuation metrics (231 release
theorems), the one import they share. Step 11: 11a 4,550, 11b 3,728 (smallest stage binary ⇒ mixed seed, 1,147).
Top counts not re-measured since Dec 29 (`abc_of_datum` 15,974, `abc` 24,466); re-measure after the open PRs merge.
**Check.** Does a ledger count drop, or does a row move from imported to ours, under the audit standard?

## T3. Bridge the torus spine to abc's second half (step 6)

**Problem.** Show how steps 6–11 read the same objects as the torus spine (steps 1–5), through the AdelicModel.
**Proved.** Step 6.B fed the triple returns only the per-prime half-ledger and the product formula, so act two is
triple-free [checked]. gln's abc lives on P¹ ∖ {0,1,∞} with a 𝔾_m Teichmüller torus in both abc and RH closures [C].
**Proved (Dec 30 evening).** H2 compiled: `Step6Map.ofArakelovDegree`, an Arakelov degree gives gln's
`SubspaceHeight` laws [L, PR 114]. A height-package map, not a model map; the thread then moved to owning step 6 (T2).
**Open.** Test the conjecture that act two swaps the Frey
torus for the cusp torus 𝔾_m (Tate curve at q = 0); JetCurve parabolic weights vs Legendre monodromy.
**Check.** Does the result give a map or identity between a spine object and a step 6–11 object that compiles or is
checked numerically? A shape match counts as nothing.

## T4. Which model fields are needed (necessity, plan L3)

**Problem.** For abc and RH, find the minimal set of AdelicModel fields from which the proofs still go through.
**Proved.** Every field occurs in the abc, RH and FM closures; after cutting existence, almost all are still read on
the consumption side; `lattice_step_mem_uIcc` is read by no consumer; `top_le`, `nonneg` enter at 1–5 sites
[L, Split.lean]. Gaussian law not needed [L, PR 11]; c > 0 suffices [L, PR 73].
**Drop test done** [L, PR 110]: `nonneg` and `top_le` replaced by one weaker shift-invariant field `top_sub_le`;
abc, RH and FM rebuild (326 modules, 0 errors). So the pair = one inequality + a normalisation invisible to deg.
**Open.** Rewrite steps 3 and 5 with orthogonality of copies only (no rotation
equation). The second, if it works, reopens atomic models for T1.
**Check.** A field counts as unneeded only when the proof compiles without it. "Not read" ≠ "not needed", and
"read" ≠ "needed".

## T5. A model over F_q(t) and the shtuka test (plan L1)

**Problem.** Prove `FFAdelic.Existence Fq`, then test whether the layer specialises to Drinfeld/Lafforgue shtukas.
**Proved.** Statement compiles; the seed over every char-p function field reduces to `¬ CrossingCollapse p`, an exact
mod-p statement with no t [L, PR 107]. gln's `ShtukaOf` over F_q(t) is not Drinfeld (zero legs, ℓ-adic coefficients),
and a constant Z passes it [L, PR 111].
**Open.** `¬ CrossingCollapse p` (port from the VP ≠ VNP exact diagonalization; char 2 needs a different loop);
steps 2–4 over F_q(t); the Drinfeld comparison.
**Check.** Does it prove a step of existence over F_q(t), or compare a function-field object with a known shtuka in
Lean or on paper with every step checked?

## T6. Open items of the Definition statement (v5)

**Problem.** Settle the statement's open items: N4 (a released Alpöge Definition carries Frobenius/Witt as data);
N5 (the J-part of the top face over ℚ is not a point; is the ceiling 0.8806 attained); are good models closed under
convex mixing; does every good adelic model yield a gln World; clause F as one Lean statement.
**Check.** Does it decide one of these, with a proof or a counterexample?

## T7. Is the object a shtuka in Scholze's sense

**Problem.** Decide whether the AdelicModel, or gln's `ShtukaOf`, matches Scholze's shtukas over Spec ℤ
("Ein Jugendtraum", Dec 2026): legs, the real/twistor part, arithmetic Kodaira–Spencer.
**Known.** `ShtukaOf` matches the (K_p × ℝ>0)/(F × p)^ℤ shape at p only; no legs, no twistor part, no line bundle.
The definition does not force s-dependence. Open: is gln's existential hn homogeneous. Results of the Gestalten
reading go here or under T1.
**Check.** Does it produce a map, or prove one cannot exist, between a named piece of the model and a named piece of
Scholze's definition?

**Paused or retired** (not targets now): goal 4, other theorems (Lui, Dec 30); constants work (MUX q, carry costs,
ℓ-Bini, W2); Ш bound and ideal Waring; further adeles rounds.

---

## Pass over the Dec 30 results

| Result | Target | What moves |
|---|---|---|
| S1 field table + build (`adelicmodel-field-table`) | T4 | Baseline: every field occurs in abc, RH, FM closures. Nothing proved about need. |
| Existence vs consumption split (`plan-v2-short-term/Split.lean`) | T4 | *Requirements*: names the drop-test candidates (`top_le`, `nonneg`) and one unused field. |
| Statement v5 on gln (PR 106) | T6 | Bookkeeping: functoriality (compatible systems) and exact Gaussian law proved in gln for good models. N4, N5 unchanged. |
| No-go note S3 (PR 105) | T1, T4 | T1 *ruled out* column consolidated, flat apartment = `AtomicLaw`; weak form still atomless; ZF + DC expected. Defines T4's sharpest test. No step toward a solution. |
| `PackingNoGo` (Lean) | T1 | *Ruled out*: no finite-dimensional World. Same lesson as `AtomicLaw`, on the World side. |
| Good models under mixing (evidence) | T6 | Partial: "good" is convex, "good + exact products" looks extreme-point only. Not decided. |
| World seam, source reading | T6 | Nothing: no map either way found; "good model ⇒ World" still open. |
| `Matching` audit slice | none | Spec audit (not vacuous on its face). |
| F_q(t) statement + seed reduction (PR 107) | T5 | *Proved*: one exact mod-p statement left for the seed. Does not move T1: the seed stays a proof by contradiction. |
| `ShtukaOf` interface + vacuity tests (PR 111) | T5, T7 | *Ruled out*: `ShtukaOf` is not Drinfeld over F_q(t) and does not force s-dependence. |
| Step 7 rounds 3–5 (PRs 103, 108) | T2 | *Proved*: level calculus, plane count, Pythagoras assembly ours; residue named. |
| Torus spine → second half (memo) | T3, T1 | T3 *proved*: act two triple-free; 𝔾_m torus found in gln closures. H2 not compiled. T1: H5 restates the no-go for finite-rank torus pictures (nothing new). |
| Scholze "Jugendtraum" notes | T7 | *Requirements*: firsthand spec to test against. No comparison proved. |
| Neon second reply, links checked (PLAN-v2) | T1 | Helminen's Hexagon abstract (Dec 23) states the same flat-apartment no-go; agrees, adds nothing we use. |
| Gestalten reading (`gestalten-reading/memo.md`) | T7, T1 | T7 *Requirements*: flow as torsor data, Frobenius at closed points as theorem, p-adic integral locus Scholze lacks. Follow-up: in gln `pencilFibre_smul_leAlong` the Frobenius step is exact (scaling by p = Frobenius pull-back at t^p=t+1); the only lax step is one carry at node p−1→0. Matches Scholze's Frobenius periodicity; check passed in weak form (gln lemma, not a model field). T1: nothing (no inequalities in Gestalten). |
| Gaussian groundwork G1–G12 (PR 117, merged Dec 31) | T2 | *Proved*: averaging lemma incl. √N bound (CAT(0) + renaming symmetry, no Gaussian law), partition-path toolkit, stepSub rank calculus, weight extension, Weyl uniqueness, NatAbs, orthogonal cones as product. Pythagoras residue 913 → 469. T1: nothing. |

**Net for Dec 30.** No result moves T1 toward a solution. T1's no-go table and requirement list are now complete
and in one place. The live way to change T1 is T4's orthogonality-only rewrite, which would weaken T1's
requirements. T2 and T5 made real progress.

## Pass over the Dec 31 results (pause)

| Result | Target | What moves |
|---|---|---|
| Step 6.A Zorn + invariant-solution layers (PR 120) | T2 | *Proved*: two generic layers ours; layer 3 sized (802). |
| Step 7 rounds 7–24 (PR 118) | T2 | *Proved*: see T2. Returns diminishing since round 17; residue is release definitions. |
| Gaussian groundwork G1–G12 (PR 117, PR 122) | T2 | *Proved*: Pythagoras 913 → 469; no Gaussian-specific residue. T1: nothing. |
| Step 9 C2, duality, rerouting; step 8 parity; step 11 measured (PR 121) | T2 | *Proved*: step 9 ours given four-point ⇒ flat. T1: nothing (duality's spectral point is by compactness). |
| Step 10 rigidity modulo CN, CN splitting (PR 119) | T2 | *Proved*. |
| H2 compiled (PR 114, Dec 30 evening) | T3 | *Proved*: height-package map only. |
| Drop test (PR 110, Dec 30) | T4 | *Requirements*: two fields → one weaker field. |

**Net at the pause.** No result moves T1 toward a solution. T2 moved most; T3 and T4 one step each; T5–T7 unchanged
since Dec 30. Tuesday's ranked first moves: `handoff-jan5/HANDOFF.md` §4.
