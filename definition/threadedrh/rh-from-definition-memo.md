# The Riemann hypothesis from the working Definition, in Lean (Dec 26)

## Referee corrections (26 Dec 2026)

Applied from the independent Fable referee report `research/rh-from-definition/referee-report.md`. Every compiled claim was rebuilt and reproduced. The text below is unchanged except where marked.

- Framing. RH is already an unconditional theorem of the same tree, so "Definition ⇒ RH" is trivially true as a bare implication. The whole content of this result is a dependency fact: Sernau's RH proof runs from this datum as its only model input, and the proof term does not pass through the existence theorems. It is not evidence that the Definition is the right object, since any theorem of the tree threads the same way. Quote the headline as the dependency fact.
  In the same spirit, "clauses 3 to 8 are theorems, not assumptions" holds by construction, since the structure only has fields for clauses 1 and 2.
- Clause labels are name markers. The table assigns Sernau's constants to clauses by name or substring. The counts are right. Whether those constants are the clauses is a reading, and "reached" is not "needed", in every row.
- C1. "RH needs the Definition over ℚ(i), not ℚ" is a fact about this proof, not about RH. Sernau's proof asks for the model over a Galois field containing √−1, and ℚ(i) is the smallest such field for ζ. Nothing shows a proof over ℚ is impossible. The table line "The Definition must be posited over number fields, not only ℚ" should read "this proof uses it over ℚ(i)". The open question "does a Definition over ℚ give one over ℚ(i)?" is trivially true as a Lean implication, because `WorkingDefinition.holds` proves existence over every number field. The real question is whether there is a canonical base change.
- C2. Clause 8's Frobenius property is not built from Mathlib's `IsArithFrobAt.exists_primesOver_isConj`. `FiltrationCone.eventually_isFrobenius` does not depend on it at all: it takes `NumberField.ActsAsPow c v.p v` as a hypothesis and is Sernau's own, and its statement does not mention the model. Mathlib's `arithFrobAt` enters separately, in `Ladder.index_inequality`, to choose the element. "A theorem, not an axiom" stands.
- C3. "abc uses c ≥ e⁻⁵ quantitatively" is not shown here. abc fails in the fork because the fork deletes the field abc reads. That shows abc's proof reads thin tails, not that abc needs the scale e⁻⁵. Row 2a should say "abc reads the thin-tail field, whose constant 2¹⁷ was derived from e⁻⁵".
- C4. "Removing Chernoff breaks the model [L]" has no compiled artifact. It is a source fact (the filtration's integrability proof uses `tail_le`). Mark it [R].
- C5. "Gives all of Sernau's statements": the threaded `Riemann.lean` carries three of the five theorems of Sernau's file. `extendedRiemannHypothesis` and `exists_continuation_dedekindZeta` are not compiled in the threaded library.

**Result.** RH compiles from the working Definition the same way abc did: one call of the existence
theorem in Sernau's RH proof is replaced by the Definition as a hypothesis. Two findings make it
instructive:

1. **RH asks for the Definition over ℚ(i), not over ℚ.** [Corrected 26 Dec 2026, see the referee corrections at the top.] abc asked for it over ℚ only.
2. **RH reads less of the information layer than abc.** In a fork of Sernau's tree with the layer
   constant c any positive number and no thin-tail field, RH still compiles. abc does not compile there.

Every derivative clause (3 to 8) and the Frobenius axiom are built inside both proofs, never assumed.
RH and abc differ only in which consequences of Frobenius they use.

Standard axioms only, no `sorry`, no existence theorem in the closure. Repo: `definition/threadedrh/`,
`definition/clausereport/`, `definition/rhweak/` (branch `claude/project-thread-imzbvq`), on
`lsernau/abc-lean` @ `6b1a33c`, Lean 4.36.0.

## Theorems

- `ShtukaThreadedRH.riemannHypothesis_of_workingDefinition`: one `W : WorkingDefinition ℚ(i)` +
  `Homogeneous` + `ChernoffTail` + `LayerScale` ⇒ Mathlib's `RiemannHypothesis`. ℚ(i) is
  `CyclotomicField 4 ℚ`, and ℚ (as the first cyclotomic field) is embedded in it.
- `NumberField.riemannHypothesis_of_embedding` (threaded): the Definition over one Galois L ∋ √−1 ⇒ ERH
  for every K ↪ L. `HasDefinitionGaloisI` (Definition over every such L) gives all of Sernau's
  statements (Riemann, Dirichlet GRH, Dedekind ERH with continuation).
- Fork (`rhweak/`): `ShtukaRHWeak.riemannHypothesis_of_workingDefinition`, with `Homogeneous` and
  `ChernoffTail` **only**, any `c > 0`. The fork changes 5 files of Sernau's tree (`fork.patch`): the
  numeral exp(−5) becomes a field `layerConstant > 0`, the variance bound reads c·Var ≤ 60‖F‖², and
  `AdelicModel.dist_truncate_sq_le` is deleted. The fork's model still exists (`AdelicModel.nonempty`
  compiles). abc fails there, at `WittVanishing/DigitHeight/ProjectionsAndTails.lean:129`, which
  reads the deleted field.

## Clause table (RH vs abc, both from the working Definition)

Marks: [L] = compiled or proof-term fact, [R] = reading.

| Clause | RH | abc | Change for the Definition |
|---|---|---|---|
| 1. Rigid height datum (6 fields) | **Used.** All 6 reached. The proof reads every adelic-model field built from them: η, η_add, η_infKer_add_le, η_smul, lattices, lattice_step_mem_uIcc [L] | Used, same [L] | None. Homogeneity is needed for RH too: the model's `filtration_nnreal_smul` is read by both [L] |
| 2a. Layer non-degenerate, constant c | **Used, qualitatively.** Any c > 0 suffices (fork compiles) [L]. c's only RH role is F ≠ 0 (fair coin has positive norm) | Used quantitatively: c ≥ e⁻⁵ feeds the 2^17 thin-tail constant [L for the field, R for necessity] | Write "c > 0". Flag the scale e⁻⁵ as abc-only (step 2 tests whether abc needs it) |
| 2b. Chernoff upper tail | **Used, as integrability only**: the filtrations need finite second moment (`integrable_mul`) to be points of the cone. Removing it breaks the model [L] | Used, quantitatively (thin tails) [L] | Keep it, but for RH a finite-variance tail condition would do [R, untested] |
| 2c. Thin tails (model field) | **Not read** [L] | Read (ProjectionsAndTails, step 6(b) truncation) [L] | abc-only |
| 2d. Rotations invariance | Read (model `action`) [L] | Read [L] | Restore "rotations" in the wording (as the abc memo already said) |
| 3. Pairing ≤ MI | Theorem, reached [L] | Theorem, reached [L] | Not a clause |
| 4. Cheapest lift | Built inside (CheapestLifts 25 constants) [L] | Built inside (26) [L] | Not a clause |
| 5+7. Witt/Teichmüller action from s+t=1 | Built inside, used (`exists_isTeichmullerAction`, Serre's `exists_ringHom_teichmuller`) [L] | Same [L] | Not a clause |
| 6. Radical: residue law | Shared (`red_digitPoint`, 8 constants) [L] | Shared (7) [L] | Belongs with the base |
| 6. Radical: one-prime Witt vanishing | **Absent** (0 constants) [L] | Built inside (1,644 constants) [L] | abc-only consequence |
| 6. Radical: meter | Idle | Idle | — |
| 8. Frobenius at counted primes | **Used**, built inside: `IsFrobenius` (32), `eventually_isFrobenius`, Stepanov swap, `samePairing_polygon`, `IsLocalPairing`, `discPairing` [L]. Source: Mathlib's arithmetic Frobenius (`IsArithFrobAt.exists_primesOver_isConj`) = Galois theory [L] | Absent (0) [L] | Not an axiom: a theorem of Galois theory over L |
| F. Frobenius-affine power map | Used, built inside (`RationalMap.pow`, `hasFibres_pow_char`, `map_pow_primeFieldPoint`, `leastSaturating_pow_smul`) [L] | Same constants [L] | Not an axiom: a theorem of characteristic p |
| New: base field | **ℚ(i)**, Galois: `HeightBoundParameters.I_sq` [L] | ℚ [L] | The Definition must be posited over number fields, not only ℚ |

## What it teaches about the Definition

1. **The base is the same for both theorems.** RH and abc read the same datum (clauses 1 and 2 with
   homogeneity and a tail bound) and every field of the same adelic model, except one. So the
   "measuring" half of the Definition does not depend on the theorem. Quantitative constants are the
   one thing that varies, and abc pays for them. RH needs only "the layer is not zero" and "tails have
   finite variance". The wording "one constant c > 0" is exactly right for RH, compiled.
2. **There is no derivative clause to assume in either proof.** Clauses 3–8 and the Frobenius axiom
   are all theorems inside both proofs. This includes clause 8, which comes from Mathlib's Frobenius
   elements in Galois extensions. In the restatement (step 1), "the Frobenius axiom as the single
   derivative clause" should be a *theorem* of the base plus characteristic-p arithmetic, and the
   Definition is the base alone. The two theorems use Frobenius differently:
   - RH uses Frobenius permuting Galois sheets at every counted prime (specialization B).
   - abc uses Witt vanishing at one auxiliary prime (specialization A).
   - Both use the Witt/Teichmüller action, the residue law and the power map.
   This matches Scholze's split (RH needs the flow + Frobenius, abc needs "differentials"), now at the
   level of the working Definition.
3. **The Definition has to live over number fields, and RH fixes which one.** The upper bound
   evaluates a Harder–Narasimhan curve on ℙ¹ marked at 0, 1, −1, ∞ at the point i. Here i is the fixed
   point of the quadruple's B₂ symmetry: the maps used take i to ±i (`Tree/Wall.lean`). So RH needs
   the Definition over a Galois field containing √−1. For Riemann's ζ that field is ℚ(i); for ζ_K it
   is the Galois closure of K(i).
   - The base field moves with the theorem: ℚ for abc, ℚ(i) for RH.
   - Open: does the Definition over ℚ give one over ℚ(i) (base change or Weil restriction)? If yes,
     ℚ suffices for both. If no, the Definition is genuinely a family over number fields.
4. **Prediction check.** The curves memo predicted "exponents, not sharp constants". RH has no
   constant at all to be sharp, and it uses the layer only qualitatively. That is consistent: the
   quantitative layer is what abc's explicit constant consumes.

## Gaps and next steps

- "Reached" is not "needed" for the 12 datum fields. The fork settles LayerScale (not needed) and thin
  tails (not read). It shows Chernoff is used, for integrability. Whether a weaker tail (finite
  variance) suffices is untested; that would be one more field change in the fork.
- Base change ℚ → ℚ(i) of a working Definition: not attempted.
- Step 2 (c > 0 for abc) is now sharpened: the only abc consumer of the scale is the thin-tail field,
  read once in `ProjectionsAndTails`. A c-dependent truncation constant there is the whole test.
