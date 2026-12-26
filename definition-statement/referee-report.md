# Referee report on "The object, stated: an adelic model over a number field" (v2, 26 Dec 2026)

Cold read. Checked against Sernau's `abc-lean` at commit 6b1a33c (read only, nothing built) and against the
project memos the note cites (opened to check representation, not treated as verified).

## Verdict: major revision

No FATAL item: nothing found makes the object ill-defined or the note's main reading of the source wrong. The field
count (7 + 8 = 15), the names, the quantifier structure of the Schmidt law, the scope of η-invariance (local
permutations only) and the non-claims of §0 are all right. But the note's one job is to state the Definition, and
as written the Definition (a) misstates one field, (b) leaves the lattice clause undefined, (c) mixes two different
objects (the 15-field model and the "one rung down" family) in §3 and §5 so that two stated results are false for
the object the Lean defines, and (d) is twice the requested length and unreadable cold past §2.

What I could not check: every "compiled" claim that rests on the project's own PRs (64, 70, 72, 73, 75–79). I saw
memos and saved outputs for them, not builds. I also did not build Sernau's tree.

---

## 1. Is §2 a faithful, complete paraphrase of the 15 fields?

Faithful in outline, not complete, and wrong in one place.

**Misstated**
- **Thin tails** (`dist_truncate_sq_le`). Lean: `dist (F x) ((F x).truncate r) ^ 2 ≤ exp(2^17 * ‖F x‖^2 + 5 - r)`.
  The note says truncation "moves F(x) by at most exp(…)", dropping the square. When the bound is below 1 the note's
  version is strictly stronger than the field. Row 9 of the dictionary has the same slip.
- **Sample space** (§1). Sites are `ℕ+ × ℕ`: a pair (q, l), with q ≥ 1 and infinitely many sites of each size.
  The note says "of size q_n ≥ 2" and does not say each size occurs infinitely often. The second fact is needed
  for rotations to make sense.

**Missing**
- **Lattices** (`lattices : GlobalLattices`). The note gives only the picture in quotation marks, plus equivariance
  and "𝔭ᵉ kills o/πᵉo". The field is a structure (`LocalLattices` = `PlaceModule` over the ring of **all algebraic
  integers** `𝓞(K̄)` + `IntegralStructure` + three fields). Its axioms are what a reader needs and none is stated:
  πⁿo^ι ≤ lat(S,n) ≤ o^ι; log volume of lat(S,n) = n(dim S − |ι|); compatibility in n; an integral matrix t with
  tS ≤ T maps lat(S,n) into lat(T,n); lat(0,n) = πⁿo^ι; the lattices form a complete metric lattice with base o
  and operators π^s, s ∈ ℤ. Without "over all algebraic integers" the reader cannot see why the special fibre in
  §3.4 is over 𝔽̄_p.
- **Action** (`action : Symmetry →* M.Hom M`). §2 says "an action on its subspaces by isometric maps". The field
  is an action on the subspaces of **all powers W^ι**, by maps that preserve differences of dimension and commute
  with A ∩ t⁻¹B (hence with tA + B) for matrices t over K. Row 2 is closer than §2.
- **How a rotation acts on a profile.** §1 gives X ↦ aX + bX′ but not the action: the sites split into two copies
  of all sites and the profile x goes to ax on one copy and bx on the other. Equivariance in §2 cannot be read
  without it.
- **Where η lives.** η is a function on definable subspaces of all powers W^ι, each bundled with its ι; zero
  subspaces and whole powers are definable. Density is per power, for the distance dim(S+T) − dim(S∩T); §2 says
  "dense" with no topology (only row 8 gives it).
- **Indices in the step-lattice clause.** Lean: with V(ζ,c) = lat(F(ζ)_c, 1),
  V(ξ,a) ∩ V(η,b) ≤ V(ξ+η, a+b) ≤ V(ξ,a) + V(η,b) for all a, b. The note drops a, b.
- **"mass"** is used in the Schmidt law and never defined in the note (sum of the houses of the entries of a row;
  the size is Σ_j log(mass_j + 1)). "House" is defined two paragraphs later.

**Over-strengthened**
- "for W = K^N … the lattices **are** S ∩ 𝒪_𝔭^N and η **is** the logarithm of Schmidt's height." The docstring says
  "would be": this is a picture. K^N is not an adelic model, and no explicit adelic model is known. The note should
  say so in one sentence, since a number theorist's first question is "what is an example?".

**Right, and worth keeping as stated**
- Equivariance of F is for all symmetries, rotations included; η-invariance is for local permutations only.
- Additivity is F(ξ+η) = F(ξ) ∔ F(η) for coefficient families (unmoved profiles), ξ, η of any sign.
- Normalisation: the Lean fixes the site (2, 0); "one two-symbol site" is equivalent by equivariance.
- Schmidt law: for every definable A, every matrix p over 𝒪_K, every finite set s of primes and every n,
  η(A ∩ ker p) + index_{s,n}(p, A) ≤ η(A) + Σ_j log(mass_j + 1). Matches.
- ∔ commutative (`coneAdd_comm`), not associative, no cancellation. Matches.

Notation clash: η is both a coefficient family and the height inside one Definition (the Lean docstring warns
about this itself). Rename the coefficient family.

## 2. Dictionary, row by row

| # | Field | Verdict | Fix |
|---|---|---|---|
| 1 | `M` | correct | — |
| 2 | `action` | correct, loose | "on subspaces of all W^ι, preserving differences of dimension, commuting with tA+B and A∩t⁻¹B (t over K); need not come from an action on W". "No classical counterpart" is the note's gloss, not the source's: mark it as such |
| 3 | `filtration` | correct | — |
| 4 | `filtration_smul` | correct | add "g any symmetry, rotations included" |
| 5 | `filtration_nnreal_smul` | correct | — |
| 6 | `filtration_ofCoeffs_add` | correct | add "for coefficient families ξ, ζ (unmoved profiles)" |
| 7 | `norm_sq_eq` | correct | "the site (2, 0)" |
| 8 | `dense` | correct | add "in each W^ι" |
| 9 | `dist_truncate_sq_le` | **wrong** | "dist(F, trunc_r F)² ≤ exp(2¹⁷‖F‖² + 5 − r)" |
| 10 | `lattices` | incomplete | list the axioms (item 1 above); classical picture is S ∩ V^N + πⁿV^N with V a valuation ring of K̄ above 𝔭 |
| 11 | `lattice_step_mem_uIcc` | correct, loose | put in the indices a, b, a+b. "RH's step joins" in the Consumed column: see §3.4 below |
| 12 | `η` | correct | "on definable subspaces of all W^ι" |
| 13 | `η_add` | correct | — |
| 14 | `η_infKer_add_le` | correct | say size(p) = Σ_j log(mass_j + 1) |
| 15 | `η_smul` | correct | — |

The F_q(t) column is a paper dictionary from one memo, which itself says the structure does not literally
specialise and that existence there is unverified. Head the column "paper translation, not checked" or drop it.
The "abc / RH" column for row 9 (RH ✗) rests on a fork in which the field was deleted and RH still compiled; I saw
the memo, not the build.

## 3. Claims in §0, §3, §4, §5

**§0**
- The two "Claimed" sentences together assert abc and RH outright: models exist over every number field
  (Sernau's `AdelicModel.nonempty`) and one model implies each. The note never says this in so many words. A cold
  reader will stop here. Say it plainly, and say what the note's own evidence is: the implication is the
  project's compilation; the existence is Sernau's theorem, which this project (as far as the cited memos show)
  compiled but did not audit; whether the formal statements match the conjectures is outside the note.
- "one object … over ℚ implies abc" is stated for the 15-field model. The compiled theorems named in the memos
  (`abc_of_workingDefinition`, `riemannHypothesis_of_workingDefinition`) take the **lower-rung** datum plus
  `Homogeneous`, `ChernoffTail`, `LayerScale` as hypotheses. In Sernau's tree the proofs do read only
  `Nonempty (AdelicModel F)` (two call sites, confirmed by grep), so the claim is plausible, but the note should
  name a theorem whose hypothesis is literally `AdelicModel ℚ`, or state the hypothesis that was compiled.

**§2, "One rung down"**
- "a convex, homogeneous log volume J on labelled **integral** matrices": J is a `GaussianLogVolume K`, on matrices
  over the field K. Δ_𝔭 is on matrices over 𝓞(K̄). Only the comparison is on matrices surjective over 𝒪_K.
- The field `hasOrderGE` is omitted: for a ∈ 𝔭ᵉ, Δ_𝔭 treats a as having order ≥ e. It is the only thing that ties
  Δ_𝔭 to the prime 𝔭. Without it the description has no arithmetic content. Also omitted: invariance under the
  symmetries, the value on identity matrices, and the three log-volume rules. One line each would do.
- "With all profiles zero this **is** the Schmidt height … which is classical." The source says "the picture is";
  the memo's support is a paper argument in another memo. "of a+b=c" is unexplained.
- "An adelic model is built from a local log-volume family" reads as "every adelic model". The source proves:
  a family gives a model (after a further choice of η). Nothing says every model arises this way.

**§3**
1. Existence: matches `Adelic/Main.lean`. Fine.
2. abc. (i) "any c > 0 in place of e⁻⁵": e⁻⁵ is not in the 15 fields. It is in `le_pairLogVolume_sub`, one rung
   down. In the 15-field object the corresponding statement (per the layer-constant memo) is that 2¹⁷ may be
   replaced by 2^(17+τ). As written the reader will take e⁻⁵ to be the "+5" in the tail bound. (ii) n is
   undefined (ε = 1/(n+1)). (iii) "The thin-tail field cannot be dropped": the evidence is that abc's proof stops
   compiling at one line when the field is deleted. That shows the proof reads it, not that it is necessary. The
   source memo marks necessity as a reading.
3. RH. "abc fails without them": same overclaim. Write "abc's proof does not compile without it".
4. (i) The memo behind this item says its dependency check "shows use, not necessity" and that "derivatives of
   Dirac masses" is the comments' picture; the note keeps neither caveat. (ii) `translation_div_mem` does not
   depend on the model at all (it is proved from nine abstract fields); "the proof constructs … from the digit
   filtrations" overstates. (iii) Last sentence: "The two Frobenius properties … follow, per field, from the lattice
   field." The memo says something different: Sernau's RH **does without** the two properties, the work they do
   being done by a theorem that rests on `lattice_step_mem_uIcc`; for the release's object they do not follow from
   its fields, and whether every such object has them is open. Nothing there was built. Also only one of the two
   is a Frobenius property.
5. (i) "12 of 15 … the other 3 translate" is a paper reading. (ii) "over F_q(t) the layer's Witt action has depth
   one (compiled …)": what is compiled is a general lemma about Witt vectors of a **perfect** field of
   characteristic p mapping to a characteristic-p ring. The note's wording ("Witt vectors", any ring) is false
   without "perfect". That the lemma applies to a layer over F_q(t) is a paper translation, and no such layer is
   known to exist (the note's own N3). (iii) The inference "abc is false over F_q(t), so …" needs a model over
   F_q(t); the memo is careful to say "if the datum exists". The note is not.
   "Step 4" means three things in this note: the plan's step 4 (header), the function-field check (here), and
   Sernau's step 4 (dictionary, "step 6(b)").

**§4**
- "A Strassen point? No. No semiring with ⊗ on all pairs **exists** on the model side." The memo says none "can be
  named at this rung". That is an absence in the code, not a non-existence theorem.
- "Not canonical: the set of layers is never a point." A set with more than one point can still have a canonical
  point; §5 lists two candidates. Write "not unique; no canonical choice is known".
- "The only non-constructive input? … Zilber–Pink also reads a classical canonical-model tower, proved without the
  model." The census itself lists this row as undetermined; the resolution is a later read-only memo. Say "read,
  not built". "All 56 release parts read the one existence statement" omits that four of them read a stronger
  statement (census row 2).
- Derivation, shtuka, functoriality, L-functions: stated at the strength of the memos, apart from the caveats in
  §3.4 above.

**§5**
- **Internal inconsistency.** The note defines 𝓛(K) as "all local log-volume families over K". A
  `LocalLogVolumeFamily` has non-degeneracy constant ≥ e⁻⁵ by definition. Then "the half-open segment from L₀ to
  any layer consists of layers" is false for that set: the segment leaves it as soon as s·c(L) < e⁻⁵. The claim
  holds only for the relaxed set ⋃_{c>0} 𝓛_c(K), which the note uses (𝓛_c appears in "Compact for fixed c")
  without defining. The memo has the same slip.
- Consequently "Non-uniqueness is unconditional (the segment above)" is proved only for the relaxed set. For the
  Lean's `LocalLogVolumeFamily` it would need a family with c(L) > e⁻⁵, or two distinct families, and neither is
  shown.
- At the 15-field rung non-uniqueness is immediate and uninformative: if η satisfies the three laws so does
  η + t·|ι| for any real t (additive over direct sums; both sides of the Schmidt law shift equally because
  A ∩ ker p stays in the same W^ι; invariant). This is my own check by inspection of the three laws, not
  compiled. The note should say that uniqueness can only be asked modulo this, and that §5 is about a different
  object.
- "Soft choices … So the non-constructivity is 'a compact convex set with no distinguished point', not a need for
  strong choice." The premise is marked [inference] and the conclusion is not. It also leaves out the
  Hahn–Banach step that produces η in `Adelic/Main.lean`, which is at the 15-field rung and not in 𝓛(K) at all.
- Convex, radial coordinate, c ≤ 5, compact for fixed c, what acts: these match the memo and its [P] marks.
- "what abc reads is a direction out of the classical Schmidt model, not a point" combines a paper result with a
  compiled one about a patched structure. Mark it [P].

**§6**
- N2 "Holds": the evidence is on paper, about families, while the prediction is about "every adelic model over ℚ".
  The "profile-zero part of an adelic model" is not defined. Write "holds on paper for models built from a
  family".

## 4. Readability, cold

§1 and the four clauses of §2 can be followed by the intended reader with the fixes above. From "One rung down"
on, the note is written for someone inside the project.

Used before (or without) being defined:
- §0: "this project"; PR numbers; "Alpöge's Definition"; "its layer"; "the release"; "the referee's ruling".
- §1: "involves finitely many sites"; the action of a rotation on a profile; "jumps" when dimensions are real.
- §2: "steps"; "dense" (topology); o, π, the exponent i in oⁱ; "mass"; "integral matrix p" (shape, ring); "index";
  "labelled matrices"; "log volume"; "Chernoff upper tail"; "the v0 paragraph"; "the pruned Definition";
  `norm_sq_eq` inside a quotation.
- §3: "non-tree seed"; "minimality"; "invariant mean"; e⁻⁵; n, τ; "digit filtrations"; "character module";
  "clause F"; θ, f, [s]; "the release's RH"; "step joins"; "Frobenius rank invariance"; "depth"; "step 4 check".
- §4: "jet side"; "Dirac masses"; "census", "score PARTIAL", "56 release parts"; "residue-model family";
  "consumer-side"; "canonical-model tower"; "digit line"; "closed orbits weigh log p".
- §5: "layer" (in §2 it is the first clause of a model; here it is an element of 𝓛(K)); c(L); 𝓛_c(K);
  "realisation lemma"; "frame origin"; "top face"; "J-part"; "the t → 0 limit"; "slope lemma"; "block sum".
- §6: P1–P4 are scored without being stated; "existence site".
- Dictionary: "conditional projections"; "pencil laws"; "step 6(b)"; "local pairing"; "jet duality".

## 5. Length

Main text (§0–§6) is about 2,050 words, roughly four to five pages; the dictionary is about one. The target of two
pages needs the main text halved. Suggested cuts, in order:
1. §6 (dated predictions): move out whole. It is a project log, not part of a statement. (−300 words)
2. §4: keep one line per reading, in a table "reading / status / source"; move the census detail out. (−250)
3. §5: one paragraph (convex; cone with the classical datum at the apex for the relaxed set; compact for fixed c;
   open question) with a pointer to the memo. (−300)
4. §3 items 4 and 5: two sentences each. (−200)
5. PR numbers: one line at the end, not inline.
Spend about 150 of the saved words on the lattice axioms, the rotation action and the sentence "no explicit
example is known".

## 6. Fix list, by severity

FATAL: none.

MAJOR
1. §2 and row 9: the tail bound is on the **square** of the distance.
2. §2 and row 10: state the lattice axioms and that the lattices are modules over all algebraic integers.
3. §0: say outright that existence plus the two implications amount to asserting abc and RH, and state which part
   is the project's compilation, which is Sernau's theorem, and what was not audited. Name the compiled theorem
   and its exact hypothesis (15-field model, or lower-rung datum with three extra hypotheses).
4. §3.2 and §5: separate the two rungs. e⁻⁵ and c are not in the 15 fields. Define 𝓛_c(K) and the relaxed set;
   as defined, "the segment consists of layers" and "non-uniqueness is unconditional" are false for
   `LocalLogVolumeFamily`.
5. "One rung down": J is on matrices over K, not integral ones; add `hasOrderGE`; "is the Schmidt height" → "the
   picture is"; "built from" → "a family gives a model".
6. Overclaims to reword: "cannot be dropped" / "abc fails without them" (§3.2, 3.3); "No semiring … exists" (§4);
   "Not canonical" (§4); the last sentence of §3.4 on the two properties; the unmarked conclusion of "Soft choices"
   (§5); "Holds" for N2 (§6).
7. §3.5: add "perfect"; mark the F_q(t) statements as paper and conditional on a model existing there.
8. Length: halve the main text (cuts in §5 of this report).
9. Readability: define or remove the terms listed in §4 of this report; fix the three meanings of "step 4" and the
   two meanings of "layer".

MINOR
10. §1: sites are (q, l) with infinitely many of each size; q ≥ 1 in the Lean. Define the rotation on profiles.
11. §2: the action is on subspaces of all powers and commutes with tA+B and A∩t⁻¹B; η is on definable subspaces
    of all powers; density is per power for dim(S+T) − dim(S∩T); put the indices a, b in the step-lattice clause;
    define "mass" before use; rename the coefficient family η.
12. §2: "are / is" → "would be" for K^N, and add that no explicit model is known.
13. §3.2: define n; note that η ↦ η + t·|ι| preserves all three height laws (unchecked in Lean), so uniqueness is
    only meaningful modulo it.
14. Dictionary: rows 2, 4, 6, 7, 8, 11, 12, 14 as in the table above; relabel or drop the F_q(t) column.
15. Mark every "compiled" claim with who built it and on what tree (Sernau's, or a patched fork).
