# The Definition, pruned to what the Lean derivation of abc reads

## Referee corrections (26 Dec 2026)

Applied from the two independent Fable referee reports `research/referee-abc-working-definition/referee-report.md` and `research/definition-statement/referee-fable/referee-fable-report.md`. Nothing that Lean checks was wrong. The text below is unchanged except where marked.

- Framing. abc is already an unconditional theorem of the same tree, so "Definition ⇒ abc" is trivially true as a bare implication. The whole content of this result is a dependency fact: Sernau's abc proof runs from this datum as its only model input, and the proof term does not pass through the existence theorems. It is not evidence that the Definition is the right object, since any theorem of the tree threads the same way. Quote the headline as the dependency fact.
- "The free constant c is not data" is corrected. `normalize` applies only when `LayerScale` (c ≥ e⁻⁵) is already assumed, and there it only overwrites a number. The sentence should read "c ≥ e⁻⁵ may be replaced by c = e⁻⁵". After PR 73, c is a free positive parameter that the proof reads: it sets τ and with it abc's constant.
- The round trip is a retraction, not an equivalence: the composite that starts from a working Definition forgets c.
- The 9 clause-F lemmas "stated for every GaussianModel with no further hypothesis" do have hypotheses. For example `exists_isTeichmullerAction` needs two conditions on the profile. The split 8 + 9 is a syntactic test on statement types.
- "Clause 8 absent from abc" stands, but the check is weaker than reported: 3 of the 5 names tested are not in the environment at all, so their absence says nothing. The 2 that are present are absent from the closure.

*Dec 26 2026. Thread "Rewrite the Definition from Lean's needs" (step 1 of the Dec 25 evening list). Builds on the working-Definition derivation (`../working-definition-abc/`, PR 64) and clause F (`../shared-axiom/`, PR 62). Lean: repo `definition/pruned/` (`PrunedDefinition`, `CheckPruned`), on Sernau's tree `lsernau/abc-lean` @ `6b1a33c`, Lean 4.36.0. Output: `check-output.txt` here. Marks: **[L]** compiled today, **[R]** reading.*

## 1. Verdict

It is a pruning, and a large one. **The Definition that abc reads is one datum over ℚ: Sernau's `LocalLogVolumeFamily ℚ`.** Every other clause is a theorem about what that datum generates, or classical geometry.

- **Input** (the whole Definition): clause 1, the height datum (log-volume rules, value on identities, convexity, places Δ_𝔭 seeing ord_𝔭, product formula as Hadamard's bound); **homogeneity** J(c•p) = c·J(p); clause 2 as a two-sided tail law at one fixed scale: invariance under local permutations and rotations, the **Chernoff upper tail**, and a lower bound **≥ e^−5** at variance 12. `PrunedDefinition.abc` **[L]**.
- **The free constant c is not data.** [Corrected 26 Dec 2026, see the referee corrections at the top.] `normalize` sets it to e^−5 and changes nothing else; with that the pruned Definition and Sernau's datum are the same thing, both round trips by `rfl` **[L]**. So the earlier wording "one constant c > 0" names no freedom in what abc uses. Whether a smaller c would also do is step 2 of the list, not tested here.
- **Consequences, not clauses:** "submodular in the shifts" (theorem of the rules, PR 38/64); clause 3, pairing ≤ mutual information, in every Gaussian model mod p (`clause3_seesNoMore`, in abc's closure) **[L]**; clauses 4, 5+7, 6 built inside the proof (PR 64's module counts) **[L]**.
- **The derivative clause, clause F, is not an input either.** All 17 clause-F lemmas are in the closure of `PrunedDefinition.abc` as proved theorems **[L]**. Their statements split cleanly:
  - 8 mention no datum at all: pull-back along u ↦ u^(ℓ^e) on ℙ¹ (`RationalMap.pow`, `hasFibres_pow_char`, `le_multiplicity_pow_char`, `map_pow_primeFieldPoint`), the contact law C4 and its global form, HN fibres under pull-back, and the Teichmüller ring map. This is classical geometry of ℙ¹ in characteristic ℓ (F1).
  - 9 are stated for every `GaussianModel` over 𝔽̄_ℓ with no further hypothesis [Corrected 26 Dec 2026, see the referee corrections at the top.]: Frobenius-stable rounding, the Artin–Schreier shear, the arc law on ℝ₊/ℓ^ℤ, the orbit line, the reflection u ↦ 1 − u, the relation (fs + ft − 1)^n = 0, the Witt action, the spectral measure; `red_digitPoint` also names the adelic model. These are theorems about the model the datum generates (F0, F2).
- **Clause 8** (counted-prime Frobenius): absent from the closure, as before (RH only) **[L]**.

So the Definition is not "clauses 1 + 2 + F". It is clauses 1 + 2 (with the three conditions). F is the single *named* derivative structure, the one statement from which the proof's clauses 4 to 6 (and RH's clause 8) are built, but it is a theorem of the generated model and of ℙ¹ geometry, not an axiom. **[R on the packaging; L on every membership and statement fact.]**

## 2. Restated Definition (working text)

> Over ℚ, a homogeneous Schmidt height datum whose places are one global functional re-priced per prime (product formula as Hadamard's bound), carrying a rotation-invariant Gaussian layer pinned at one scale from both sides: Chernoff's upper tail, and a lower bound e^−5 at variance 12.

Everything else in the earlier eight-clause text is downstream:

| Part | Role | Lean | Read by abc |
|---|---|---|---|
| 1. Height datum (six fields) | input | `WorkingDefinition` fields | all six |
| Homogeneity | input, added | `Homogeneous` | yes |
| 2. Layer: invariance, lower bound | input | `invariant`, `layer` | yes |
| Chernoff upper tail | input, added | `ChernoffTail` | yes |
| Layer scale e^−5 | input, added; c itself not data [corrected, see top] | `LayerScale`, `normalize` | yes |
| Submodular in shifts | theorem of the rules | `submodular` | — |
| 3. Pairing ≤ MI | theorem in every Gaussian model mod p | `clause3_seesNoMore` | as theorem |
| F. Frobenius–affine law | theorem: ℙ¹ geometry (8 lemmas) + every Gaussian model (9) | closure list | as theorems |
| 4. Cheapest lift | built from the model + F at 𝔽_ℓ-points | `CheapestLifts`, `New.Lift` | built inside |
| 5+7. Witt action / s + t = 1 | built from F (torus + reflection) | `Orbit.Scalars`, `WittAction` | built inside |
| 6. Radical, proof half | built (elimination, digit height); datum trace = `hasOrderGE` | `JetElimination`, `DigitHeight` | built inside; meter unused |
| 8. Counted-prime Frobenius | F at Galois sheets + Galois datum | absent | no (RH only) |

## 3. Which half of F proves (sibling threads, weighed)

- **Carlitz test (PR 67, `../carlitz-derivative/`):** the Carlitz model keeps the torus half (toric lift, δ(t) = 0, Teichmüller, Fermat quotient) and has zero additive carry; the release's elimination fails there. So the half of F that *proves* is the reflection/translation half with non-zero carry [s] + [t] − 1, and the torus half is base-like. This agrees with Lean here: the Frobenius pull-back and rounding lemmas also sit in `ModP.exists_spectralMeasure`, the base's own spectral measure, which uses no Witt action (shared-axiom memo, closure table). Adopted: **F1 + torus belong to the base; the derivative is F2's swap with its carry.**
- **Shtuka gaps (PR 66, `../shtuka-gaps/`):** the Kodaira–Spencer class at ℓ is the commutator of ψ^ℓ with u ↦ 1 − u, i.e. the obstruction made of the same carry, with value Leinster's entropy mod ℓ, and Shannon entropy at ∞. Read here: the carry that proves is an entropy read at one place, so clause 2's layer (entropy, everywhere) and the carry (entropy, one prime) are one quantity at different places. This is a reading, not a Lean link to the datum; no global product formula for these components is known (that is abc restated).

## 4. Limits

- `PrunedDefinition` *is* Sernau's datum, whose existence is non-constructive. Pruning does not make the Definition explicit; it says what an explicit one must provide, and that nothing beyond clauses 1–2 needs to be postulated.
- "Not read by abc" is about this proof (Sernau's tree, threaded). A different proof could read more.
- The statement test is syntactic (constants in the lemma's type). "Mentions GaussianModel" means universally quantified over models, which is what makes it a theorem about the generated model.

## 5. Reproduce

```
cd definition && (cd .lake/packages/mathlib && lake exe cache get)
lake build PrunedDefinition CheckPruned    # 19,466 jobs, ≈ 20 min on 4 cores
```
