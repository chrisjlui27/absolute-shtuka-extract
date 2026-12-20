# Folding OpenAI's arithmetic square into the absolute shtuka

Written Dec 20, 2026. Thread "Fold the arithmetic square into the absolute shtuka".
Builds on `research/bsd-claim/basic-square-vs-agg-memo.md` (source reading, untested hypotheses) and the
readable proof `research/human-proof/v2/v2-rev87.md` §10 (three components of The Definition).

Sources read for this pass (`pdftotext -layout`): Ш paper §5.1 eq. (5.1), Assumption 5.32, Defs 15.10–15.15,
§16.1.5 Def 16.8, §16.3.1–16.3.4; BSD paper §1.3 (Examples 1.4, 1.5, Def 1.6). Lean: `bsd/` extract
(`QGauge`, `QBar`, `Square.Sheets`, `Square.Plates`), abc extract (`ArithmeticGaussianGeometry`,
`ArakelovDegree`). New Lean: `fold/` in the repo (branch `claude/project-thread-v7agau`).

Labels: **(Lean)** compiled; **(src)** read in a paper; **(inference)** my reading.

## Bottom line

1. **The one-factor shadow hypothesis is half right.** The square's one-factor core and AGG share exactly one
   inequality, and Lean checks the dictionary: a *grading with rebate*
   `ht(ker) + ht(im) + Σ_p (length lost at p) ≤ ht(U) + fee`.
   - Square (Lean `QGauge.ht_grade`): rebate `Σ_{p∈labels} (D·dim im − dim im(red_p U))`, fee `δ·ht U`.
   - AGG (Lean `ArakelovDegree.cut`, with `ht = −deg`): rebate `Σ_ℓ log ℓ · rel_ℓ`, fee `card·log 2`.
   - Ш paper (5.1): `deg X + Σ_v m_v δ_v ≤ deg K + deg Q`, no fee.
   Same quantity in all three: log of the index that appears when one takes an image *after* passing to the
   prime. Reductions carry images in both (`red_carries` vs `map_red_le_and_rel_le`). **(Lean)**
   - But **AGG is not "the square minus slots"**: the square's Lean has **no Gaussian layer at all** (no
     partitions, entropy filtrations, renaming group). AGG's Gaussian layer is what abc uses to *select one
     prime*; the BSD square never selects a prime, it sums over all of them with the triangular weight.
     So the honest statement is: **square one-factor core = AGG minus Gaussian layer, with Witt depth moved
     into the reductions** (square's `red_p` is free at depth `D`; AGG's `red P` is depth one and the depth
     lives in the places `pl ℓ`). **(Lean + src)**
2. **The local data at p is a Fargues–Fontaine modification, and AGG is its crystalline specialization.**
   - Square at p: lattices over `A_inf = W(O_{C_p^♭})`, modified to order `m = nt` along the legs
     `P_j = p − [ϖ^{1/p^j}] = φ^{−j}(ξ)` (Def 15.12–15.13). Frobenius moves legs along the orbit and
     relabels the Galois branch (Def 16.8: `Frob^j ∘ τ = ι_v ∘ σ`). **(src)**
   - Lean (`Fold.Crystalline`, Mathlib only): `φ(p − [y]) = p − [y^p]`; along any map to a reduced ring
     killing `ϖ`, **every leg of the orbit maps to `p`**, and the order-`m` modification `(ξ_j^m)` maps onto
     `(p^m)`, i.e. to `W_m(k)`. **(Lean)**
   - Reading: AGG's digit models at Witt depth `m` over `F̄_p` are the square's thickness-`m` leg lattices
     at the *crystalline point*, where the Frobenius orbit of legs collapses to the one divisor `(p)`.
     Component 1 of §10 (the Witt translation derivative) lives here: it is the jet direction transverse
     to the leg, seen after the legs coalesce. **(inference, anchored by the Lean lemma)**
3. **The second direction supplies S × Spec ℤ synthetically, and the lens law is the arithmetic `dF = 0`.**
   - Second factor = sections over the log-frequency line `x = log s`, evaluations at bands, Frobenius graphs
     = translation by `j log p`, triangular weight = overlap `|I ∩ (I − j log p)|`. **(src)**
   - In the function-field model the diagonal meets the Frobenius graph with multiplicity one *because*
     `dF = 0` (BSD Example 1.5). The square does not derive this; it **posits** it as the lens law
     (`LensPage`: joint image = `ker(lo − hi)`, `dim Lens ≈ t·ν·log p`), and the model proves it from
     A_inf node lengths: two legs at different shifts meet with length `ikm`, `m = min(g, g′)` (§16.3.2).
     **(src + Lean names)**
   - Those meetings happen at the closed point of `Spec A_inf`, i.e. at the crystalline point where the
     Lean lemma shows all legs coalesce. So **Frobenius-graph intersections in the square = collisions of
     the leg orbit at the crystalline point**; AGG keeps only the collided point. **(inference)**
4. **What is still missing for a Scholze shtuka.** Free legs (they remain Galois branches of the auxiliary
   field K), an Archimedean leg (∞ enters only as spectator cost/frequency measure), and an arithmetic
   Kodaira–Spencer class *as a datum*. The square has the *consequence* of `dF = 0` (transversality) as an
   axiom, which is what an intersection count needs, but not a derivative one can feed to Mason–Stothers.
   One derivative-shaped item does appear: at ramified q, separating branches costs the **different**
   (product of the other branch generators = derivative of the local minimal polynomial, §16.3.3,
   Assumption 5.32 with `R_q`). **(src)**

## How The Definition picture changes (v2 §10 → v3)

| §10 component | v2 (AGG only) | v3 (AGG + square) |
|---|---|---|
| 1. Local Witt derivative | translation derivation of `W`, p-map = shift V, on digit models over `F̄_p` | lattices over `A_inf` modified along the Frobenius orbit of legs (FF curve); the Witt derivative is its crystalline specialization (Lean: legs → `p`, `(ξ^m) → (p^m)`) |
| 2. Global prime ranking | product formula + Gaussian rank + faithful reduction + Frobenius-rigid digit models | product formula is the *shared* core (Lean dictionary); Gaussian layer is abc-specific (one prime); the square replaces "rank the primes, pick one" by "impose all primes on one space of sections" (BSD) |
| 3. Existence | LB ⇔ flat; root = tensor price H | unchanged; same root H for the square (Thm 7.2) |
| new: second factor | absent | sections/evaluations over log-frequency line; Frobenius graphs; lens law = arithmetic transversality (`dF = 0`) |

Candidate statement, v3 (ours, not Alpöge's):

> An absolute shtuka over Spec ℤ is (i) a real-rank theory with a degree that grades with rebate over all
> places (the shared core); (ii) at each prime p, a family of A_inf-lattices modified to finite order along
> the Frobenius orbit of a leg, compatible with Frobenius (which relabels branches) and with crystalline
> specialization to Witt digit models over F̄_p; (iii) a second factor of sections with evaluation maps over
> the log-frequency line, whose Frobenius-translated evaluations meet with lens length mass·comass·log p.
> AGG is (i) + (ii) at the crystalline point + a Gaussian layer; the square is (i) + (ii) + (iii) without
> the Gaussian layer.

What this does for abc: the abc proof uses (ii) only at the crystalline point and one selected prime. The
fold suggests a different abc route, with the same shape as the BSD lower bound: impose the Witt
vanishing conditions at *all* primes on one space of sections and let the lens law count coincidences,
instead of selecting one good prime. That is open problem D3 ("square as abc base") made concrete. It
would also give the radical a structural door: if the auxiliary field K is the Kummer field of the triple,
its root discriminant (≈ log rad) enters the square through `R_q` in Assumption 5.32. Untested.

## Lean (repo `chrisjlui27/absolute-shtuka-extract`, dir `fold/`)

- `Fold/Shadow.lean`: `GradesWithRebate`, `CarriesImages`; `square_gradesWithRebate`, `square_carriesImages`,
  `agg_gradesWithRebate`, `agg_carriesImages`, `agg_rank_red`.
- `Fold/Crystalline.lean` (Mathlib only): `leg`, `frobenius_leg`, `frobenius_iterate_leg`, `map_leg`,
  `map_leg_of_root`, `map_span_leg_pow`.
- `Fold/Lens.lean`: `lens_frobenius_gluing` (pairing = Frobenius graph `t = p^k s`; `lo∘ey_s = hi∘ey_t`; lens length = mass·comass·log p; `beam` intertwines actions twisted by `Frob^k` on branches).
- **COMPILED Dec 20** (`lake build`, 9,404 jobs with Mathlib, no sorry); every theorem uses only propext, Classical.choice, Quot.sound (`fold/reports/check-output.txt`, copy next to this memo).
- Audit: the square's interface closure (`Rectangle.Pages` + `Square.Trial`, 154 modules) has no Gaussian or entropy-filtration structure; the one "entropy" hit is a scalar unit `Params.ent`.

## Next steps

1. Square as abc base (D3): write the Witt vanishing criterion of abc as conditions on one space of
   sections at all primes; compute the lens correction Q for abc data; see if `2m ≤ m + Q` has an abc
   analogue.
2. frobeniusLimit (strong HN of a parabolic bundle on P¹, track 37) vs the register HN of the leg
   modification on the FF curve: both live on "genus 0" curves where bundles split by slope. Test the
   closed form `S² = ∫ 2((p+1)γ/2 − ⌈γ⌉_p)²` against FF slopes of `T/∏ β^m`.
3. Kummer K: compute `R_q` for `K = Q(ζ_N, (a/c)^{1/N})` and see where it enters Thm 7.2's bounds.
