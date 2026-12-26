# Referee report on the Definition statement v3 (Fable, cold)

26 December 2026. Subject: `research/definition-statement/definition-statement-v3.md` (PR 81) and the rewrite it
came from (PR 70, `definition/pruned/`). I did not use the earlier referee report in that folder.

How I checked. I read Sernau's source at `lsernau/abc-lean` commit 6b1a33c directly. I rebuilt the project's
`definition` package from a clean clone on Lean 4.36.0 (`CheckPruned`, `CheckWorkingQ`, `CheckRH`, `CheckRHAbc`,
19,591 jobs, no errors) and Sernau's `Theorems.Abc` and `Theorems.Riemann`. I wrote my own dependency checker
(`Common.lean`, `RefA.lean`, `RefB.lean`, `RefC.lean` in this folder, outputs `RefA.out`, `RefB.out`) instead of
reusing the project's report commands. I recompiled `EqualCharCollapse.lean`. I did not rebuild the two patched forks
(any c > 0, RH without thin tails) or the layer-set Lean; sibling referees cover those.

Marks: **CONFIRMED** (I checked it against source or a compile), **CORRECTED** (true in substance, wording or
detail wrong), **UNVERIFIED** (paper or reading only, or not rechecked here), **STALE** (overtaken by later work).

## Verdict

The statement is sound. No claim that it marks as compiled failed to compile, and all 15 fields say what the
statement says they say. I found no fatal error. There are seven corrections, one of which matters (the row about
Alpöge's release, C1), and a block of paper-only claims that the statement mostly labels honestly.

## Corrections, most important first

**C1. §5 last row and §0 item 3, "sole input of Alpöge's release".** The row reads as if the 56 release parts read
the object of §2. They do not. The release has no adelic model. Its object is `ArithmeticGaussianGeometry` over ℚ
only (34 fields, a Gaussian law, no rotations), and the project's own bridge file
(`definition/src/ShtukaDefinition/Bridge/Statement.lean`) says the two structures cannot be joined by a map of
structures. Also "all 56 parts read one existence statement" is too strong by the census's own table
(`existence-census/census-report.md`): four zeta parts (ERH, Artin, Dedekind twice) read a strengthened existence
statement with two extra properties and not the plain one, and all 56 read a second existence statement for the
Arakelov degree. What I can confirm is the version for Sernau's tree: the whole source has exactly two call sites of
`AdelicModel.nonempty`. The row should be split into "Sernau's tree: yes, two call sites" and "release: a different
structure, same role, with the exceptions in the census".

**C2. §4.5, "On paper, not compiled", and "cone".** Stale and loose. Convexity, the radial formula and the ceiling
c ≤ 5 were compiled in `layer-set/` (commit f57f2f5, 16:30:04 UTC, 35 seconds before v3's own commit; its
check output shows standard axioms; I did not rebuild it). And what is proved is that the segment from L₀ to a layer
stays in the set for s in (0, 1]. That makes the set star-shaped about L₀, not a cone: nothing shows it is closed
under s > 1. The ceiling 5 has since been lowered to 0.8806 in another thread.

**C3. §4.4, the compiled lemma.** The lemma (`map_eq_of_p_dvd`, `map_teichmuller_add`, recompiled here) is about a
ring map from W(K), K a perfect field of characteristic p, into any ring R in which p = 0. R is not required to be
perfect. v3 says "into a perfect ring of characteristic p". The lemma is also a two-line fact (such a map kills p), so
the weight of §4.4 rests on the paper argument around it, not on Lean.

**C4. §2, "ord_𝔭 π = 1".** Not an axiom. A place module has operators π^s but no element π (`PlaceModule.twist`),
and the only tie between π and 𝔭 is the one-sided `pow_le_annihilator` (𝔭^e kills o/π^e o). Sernau's docstring says
explicitly that a·o = π^(ord a)·o is not claimed. "ord_𝔭 π = 1" belongs in the Picture paragraph.

**C5. §0 item 1, "calls existence exactly twice: at ℚ for abc and at L for RH".** Two call sites, yes
(`New/WittVanishing/DigitHeight/Scales.lean:82`, `New/Zeta/CastelnuovoSeveri.lean:122`). The first is at a generic
number field F. abc over ℚ instantiates it at ℚ, which the ℚ-only compile confirms. Sernau's repository also proves
far more than abc and RH (about 40 theorem files: Vojta, Mordell, Szpiro, Zilber–Pink and so on), all through these
two sites. v3 and one project note ("only abc over ℚ in Sernau's tree") understate this.

**C6. Appendix A rows 11 and 6, the "Consumed" examples.** Row 11 says "local superadditivity in RH". The field `lattice_step_mem_uIcc` has one direct consumer
in the source, the special fibre (`Adelic/Reduction.lean`). Anything in RH uses it through the fibre. I found no
lemma matching the phrase. Row 6 has the mirror problem: its example is "special fibre is additive", but the
fibre does not depend on `filtration_ofCoeffs_add` at all (my checker, `RefA.out`). The fibre's additivity comes
from field 11 alone. Real consumers of field 6 are `inner_copy_filtration` and the Witt action.

**C7. §3 omits part of the datum.** J and each Δ_𝔭 must also satisfy the three log-volume rules, the value on
identity matrices (`one`) and invariance under all symmetries (`ConvexLogVolume`). §3 reads as a full definition but
lists only convexity, homogeneity, the two tails, `hasOrderGE` and the product bound.

Smaller points. §4.2 "changing the tail field or the constant stops the respective proof" is ambiguous: the c > 0
fork compiles after a 21-file patch, which is the opposite of "stops". §4.3 says Frobenius is a theorem about every
model, but no Frobenius structure is in the abc closure (it is RH-only), and the Witt action theorem has hypotheses
on the profile. In the patched tree the model has a 16th field (`tailExp`), so "at the 15-field rung" is 16 there.
The predictions file was committed at 05:08:40 UTC (c5c0ee6), not 05:15; it does precede the census commit (05:33).

## Claim by claim

### §0 What is asserted

| Claim | Status | Evidence |
|---|---|---|
| Every number field has an adelic model (Sernau) | CONFIRMED | `AdelicModel.nonempty` compiles in my rebuild; statement read |
| Sernau's tree proves abc over ℚ and RH | CONFIRMED | `Theorems.abc_explicit`, `Theorems.riemannHypothesis` rebuilt; axioms propext, Classical.choice, Quot.sound; `RefB.out` |
| Existence called exactly twice | CORRECTED | C5 |
| datum ⇒ abc over ℚ, existence absent | CONFIRMED | `PrunedDefinition.abc : PrunedDefinition ℚ → AbcInequality`; conclusion is abc for coprime positive a + b = c with ε = 1/(n+1) and an explicit constant; closure (98,736 constants) contains neither existence theorem, no `sorryAx`; `RefA.out` |
| datum ⇒ RH over ℚ(i), existence absent | CONFIRMED | `riemannHypothesis_of_workingDefinition`, conclusion is Mathlib's `RiemannHypothesis`; closure 109,804 constants; same checks |
| The datum is the §3 family | CONFIRMED | Lean hypothesis is `WorkingDefinition` plus three named hypotheses; `toFamily_ofFamily` is `rfl` |
| 15-field rung is a reading, not compiled | CONFIRMED, and stronger than stated | With the closure cut at the step datum ⇒ model, no field of the lower-rung datum is read, no recursor of either structure is used, and no new adelic model is built downstream (`RefC.lean`). Since the proof takes its model out of a `Nonempty`, "any model ⇒ abc" follows logically. It is still not a named theorem. |
| Not-claimed list | CONFIRMED as consistent with the body, except C1 | |

### §1 Setting

All CONFIRMED against source: house, mass, size (`hadamardSize` = Σ log(mass + 1)); sites are ℕ+ × ℕ; profiles
(strictly a profile is the family of partitions, and coefficients plus a local permutation present it); variance
log q; the symmetry monoid; rotations as two copies of the sites; rank modules (also complete, with least and
greatest subspaces); filtration norm and ∔. ∔ is commutative by a lemma (`coneAdd_comm`). "Not associative, not
cancellative" is stated in Sernau's docstrings with examples; I did not find or write a Lean counterexample.

### §2 The 15 fields

| # | Field | Status | Note |
|---|---|---|---|
| 1 | `M` | CONFIRMED | |
| 2 | `action` | CONFIRMED | `Symmetry →* M.Hom M`; `Hom` preserves value differences and commutes with A ∩ t⁻¹B |
| 3 | `filtration` | CONFIRMED | |
| 4 | `filtration_smul` | CONFIRMED | |
| 5 | `filtration_nnreal_smul` | CONFIRMED | |
| 6 | `filtration_ofCoeffs_add` | CONFIRMED | only for unmoved coefficient profiles, as v3 says |
| 7 | `norm_sq_eq` | CONFIRMED | at `block 1 {(2, 0)}` |
| 8 | `dense` | CONFIRMED | definable also admits 0 and whole powers as starting points |
| 9 | `dist_truncate_sq_le` | CONFIRMED | squared distance, exp(2¹⁷‖F x‖² + 5 − r) |
| 10 | `lattices` | CONFIRMED, with C4 | over 𝓞 of the algebraic closure; six axioms match |
| 11 | `lattice_step_mem_uIcc` | CONFIRMED | |
| 12 | `η` | CONFIRMED | |
| 13 | `η_add` | CONFIRMED | |
| 14 | `η_infKer_add_le` | CONFIRMED | all integral p, finite s, n; index as described |
| 15 | `η_smul` | CONFIRMED | local permutations only |

Other §2 sentences. "This law excludes h = 0": UNVERIFIED, it is Sernau's docstring claim with a sketch, not a
lemma. "K^N is not a model because it has no nonzero layer": not in the source; CONFIRMED on paper by me (a
filtration of K^N has finitely many jumps, rotation equivariance forces the jump multiset {aλ_i + bλ_σ(i)} to equal
{λ_i} for every angle, and that fails for all but finitely many angles unless every jump is 0). "No explicit model
is known": not checkable.

### §3 The datum

Fields CONFIRMED against `LocalLogVolumeFamily`, `GaussianLogVolume`, with the omission C7. "A family gives a
model, Sernau's proof goes this way": CONFIRMED (body of `AdelicModel.nonempty`). "c appears at the model rung only
as 2^(17+τ)": CONFIRMED by reading the patch (the model's normalisation field is untouched); the patched build was
not rerun. "Any c > 0 gives abc": UNVERIFIED here.

### §4 Facts

| Claim | Status | Note |
|---|---|---|
| 4.1 Existence outline | CONFIRMED in outline | Matches the head of `Gaussian/Main.lean` (tensor functional in a plane with curved norm, limit rank, mean of slopes, invariant mean) and `exists_invariant_height`. "Non-tree", "minimality" and the Hahn–Banach attributions are the project's words; UNVERIFIED |
| 4.2 abc reads all 15 fields, RH reads 14 | CONFIRMED | My checker, on the project theorems and on Sernau's own: RH does not read `dist_truncate_sq_le`, everything else is read by both |
| 4.2 fork results | UNVERIFIED | not rebuilt; wording ambiguous |
| 4.3 Fibre, Witt action, Taylor formula, vanishing | CONFIRMED present | `AdelicModel.fibre`, `exists_isTeichmullerAction`, `translation_div_mem`, `exists_jetDuality`, `Atlas.exists_vanishingChain` are all in the abc closure; none of the last three is in the RH closure |
| 4.4 compiled lemma | CORRECTED | C3 |
| 4.4 12 fields verbatim, 3 translate; restriction to number fields | UNVERIFIED | paper; `AdelicModel` needs `NumberField K`, so nothing over F_q(t) can even be stated in this Lean |
| 4.5 convex; c radial; ceiling | STALE label, CORRECTED wording | C2 |
| 4.5 compact and metrizable; never a point; Galois action; top face | UNVERIFIED | paper |
| 4.5 L₀ meets every field but non-degeneracy | UNVERIFIED | paper; consistent with Sernau's docstring on `le_pairLogVolume_sub` |

### §5 Readings not allowed

Alpöge's Definition, shtuka, unique: CONFIRMED as stated (no such fields exist). Derivation: UNVERIFIED (rests on
the PR 75 reading). Strassen point: a judgment, not checkable. Functorial in K: CONFIRMED to the extent that I
found no map between models of different fields in the source; the census says the same. Sole input: CORRECTED, C1.

### Appendix A

Field wording: CONFIRMED, rows 1 to 15. "abc/RH" column: CONFIRMED. "Consumed" examples: CONFIRMED for rows 2
(`inner_copy_filtration`), 4 (fibre), 7 (Witt action and jet duality depend on `norm_sq_eq`), 9
(`dist_info_truncate_le`), 13 and 14 (`liouville_inequality_filtration` depends on η, `η_add`, `η_infKer_add_le`
and not on `η_smul`), 15 (`lipschitzHeight_condProj_le`). Rows 6 and 11: CORRECTED, C6. Rows 5, 8, 10, 12: UNVERIFIED
beyond the docstrings. F_q(t) column: UNVERIFIED, paper. The shift h ↦ h + t·|ι|: CONFIRMED by hand against the
three height laws.

### Appendix B and C

P1 to P4 are quoted faithfully and scored as the census report scores them. The Zilber–Pink line matches the PR 77
memo, which is a reading with nothing built: UNVERIFIED. N1: see C2. All ten PRs cited (64, 70, 72, 73, 74, 75, 76,
77, 78, 81) exist, are merged, and have matching titles: CONFIRMED.

## The rewrite (PR 70)

| Claim | Status | Note |
|---|---|---|
| `PrunedDefinition.abc` from one datum over ℚ, standard axioms | CONFIRMED | rebuilt |
| Pruned Definition = Sernau's family, both round trips by `rfl` | CONFIRMED | rebuilt |
| "The free constant c is not data" | CORRECTED | True only because the hypothesis `LayerScale` already demands c ≥ e⁻⁵; `normalize` overwrites a number. It carried no mathematical content until PR 73 |
| All 17 clause-F lemmas in the closure as theorems | CONFIRMED | 17 of 17 in my rebuild |
| 9 of them "stated for every Gaussian model with no further hypothesis" | CORRECTED | they have hypotheses, e.g. `exists_isTeichmullerAction` needs two conditions on the profile |
| Clause 8 absent from abc | CONFIRMED, check weaker than reported | 3 of the 5 names tested are not in the environment at all, so their absence says nothing; the 2 that are present are absent from the closure |

## Not checked

The existence proof itself. The two patched forks. The layer-set Lean. Any paper argument in §4.4 and §4.5 beyond
what is noted. The release-side census (explorer graphs).
