# abc through L-functions and motives: is there a version, and what is it?

## Referee corrections (26 Dec 2026)

Applied from the independent Fable referee report `research/referee-kato-motive/referee-report.md` (check files `optimal_vs_frey.py`, `optimal_vs_frey-out.txt` there). No verdict changes. The text below is unchanged except where marked.

- The identity log deg φ = 2h_F + log N + log L(Sym²E,1) − c₀ is a classical theorem. "Checked on 20 Frey curves to 3 decimals" carries no weight: PARI's `ellmoddegree` computes the degree from that identity, so the residual had to be constant. c₀ = log 2π = 1.8379. The second value 2.126 is log 2π + log(4/3), one bad Euler factor at 2 in PARI's normalisation, and is not a function of N. A real check, done by the referee: PARI's analytic degree equals Cremona's modular-symbol degree on the optimal curve of all 20 classes.
- The degree table uses the Frey model y² = x(x−a)(x+b), which is not the optimal curve in 16 of the 20 classes. Its degree is 2×, 4×, 6× or 8× the optimal degree (8× for 1 + 80 = 81 and 1 + 2400 = 2401). The headline "deg φ = N^2.010 on the best triple" is the non-optimal curve 53130bo2; the optimal curve 53130bo1 has degree 1,579,253,760 = N^1.947. Also 1 + 48 = 49 and 7 + 9 = 16 are in one isogeny class (336e), so the table has 19 classes. No exponent claim depends on this.
- §0.2 "which is Szpiro, which is abc" should read "the height conjecture, which for Frey curves is abc". Plain Szpiro does not give abc with exponent 1. Likewise "abc ⇔ deg φ ≪ N^{2+ε} ⇔ Szpiro" should say "⇔ the height conjecture / modified Szpiro".
- §0.6 "abc's content is a deformation tangent space" holds in one direction only: abc ⇒ a bound on the adjoint Selmer group. The converse fails as stated, because on PR 87's numbers 68% of log deg φ sits at ℓ = 2, where the Frey representation is reducible and the Selmer dictionary does not apply. arXiv 0810.5176 is Agashe's solo follow-up, not Agashe–Ribet–Stein, and the ARS statement is for the optimal curve. Hida's theorem numbers were not checked.
- Lean `modularDegree_le`: f is any weight-2 cusp form on Γ₀(M) with E's coefficients, at any level M, not required to be a newform; D is the largest fibre for some c ≥ 1 (existential), so the true modular degree is ≤ D. The release's abc ⇒ degree theorem depends on a release lemma that bounds a Manin-type constant by C·log(2M) for every curve. It compiles in the release; its proof was not vetted, and the referee knows no such bound in the literature at that generality.
- §6.2 "clause 1 vs Kato height: half" is superseded by the correction at the top of `kato-triple/memo.md`.
- File counts differ between this memo (248 files copied) and PR 79 (205 orphan files); `orphan-files.txt` has 250 lines. Unexplained; no claim depends on it.

Dec 26 2026. Thread "Research an L-function and motive route". Asked (Lui): Baez's first post-millennium problem (Langlands reciprocity for motives plus the Grand RH) suggests L-functions and motives are the next step for GRH and number theory; is there a version of our work through them? Iterate to next steps where they exist.

**Marks.** **[L]** compiled Lean. **[G]** release explorer graph (declaration level, no build). **[S]** read in release source. **[N]** checked numerically here (PARI 2.19). **[K]** known in the literature (cited). **[R]** our reading.

**Inputs.** Baez, "Post-Millennium Problem 1" (Azimuth, Dec 25 2026): problem = (1) reciprocity: the L-function of a motive of a smooth projective variety over ℚ equals that of a cuspidal automorphic representation; (2) Grand RH for cuspidal automorphic L-functions of GL_n. Our Dec 26 L-function reread (`research/l-function-reread/memo.md`, PR 79): abc's proof term reads no L-function; the release has orphan modular-form code in project 10. Release reading edition `AndrewVSutherland/alpoge-anon-claude` (fresh clone today).

---

## 0. Answer in one screen

1. **Yes, there is a version, and it splits cleanly along Baez's two parts.** Reciprocity (part 1) lets abc be restated on the automorphic side. Grand RH (part 2) contributes nothing to the exponent. **[K, N, R]**

2. **The motive version is already a theorem in the release.** Project 03's `HeightConjecture.Statement` proves, for every abelian variety A of dimension g over every number field K: stable Faltings height ≤ (g/2 + 1/(n+1)) · (Σ_{bad w} log N(w) + log|disc K|)/[K:ℚ] + ack(28, g+n+d+5), and `SlopeSharp` proves the slope g/2 cannot be lowered. **[S]** For g = 1 over ℚ this is h_F(E) ≤ (½+ε) log(rad N) + C, which is Szpiro, which is abc (Frey curves). So "abc for motives" = **height of the weight-1 motive h¹(A) ≤ (rank/4 + ε) · log(radical of its conductor)**, Frey's height conjecture with the sharp slope, for all g. It reads no L-function (the reread found only Jacobi θ there). Its proof closure (explorer graph, 55,908 declarations) contains the same engine as abc, `IntegerPrimeVanishingCriterion` and the AGG existence theorem `nonempty_arithmeticGaussianGeometry_of_binaryModel`, but not the abc statement itself (`AbcInequality`, `QualitativeNaturalAbc`, `logarithmicRadicalBound` all absent). So the motivic height bound is a sibling of abc, proved from the same Definition, not a corollary of it. **[S, G]**

3. **The L-function version is the modular degree.** For E/ℚ with newform f of level N (reciprocity, Wiles–BCDT), the Petersson/Shimura identity gives, exactly up to a local constant,
   log deg φ_E = 2·h_F(E) + log N + log L(Sym² E, 1) − c₀.
   [Corrected 26 Dec 2026: this check is circular and c₀ = log 2π; see the referee corrections at the top.] Checked on 20 Frey curves: the residual is −1.838 or −2.126 (the two differ by log 4/3, a local factor at 2 or 3) on every curve. **[N]** Since L(Sym² E,1) is between 1/log N (Goldfeld–Hoffstein–Lieman, unconditional, no Siegel zero for Sym²) and a power of log N, **abc ⇔ Szpiro ⇔ deg φ_E ≪ N^{2+ε}** (Frey's degree conjecture). **[K]** On the best triple tested, 11² + 3²·5⁶·7³ = 2²¹·23 (quality 1.626), deg φ = 3,158,507,520 = N^{2.010} with N = 53,130 and Szpiro ratio 6.88. **[N]**

4. **The release proves abc ⇒ degree conjecture, but never uses it.** Project 10's orphan file `ModularParametrization/IcoIciOneBound.lean` has `icoIciOneBound : QualitativeNaturalAbc → (deg φ ≤ C(δ)·M^{2+δ} for every globally minimal E with a weight-2 newform of level M)`. `NewformLevels/HType.lean` pins the level between N′ and 2¹²·3³·N′ (N′ = ∏_{p|Δ} p or p²), given modularity in Atkin–Lehner form and one newform fact the release leaves as a hypothesis. **[S]** We discharge abc with our compiled `Chain.abc` in `AbsoluteShtuka/LFunctions/ModularDegree.lean`; it compiles (11,681 jobs) with only the standard axioms (§3). **[L]**

5. **Grand RH is idle for abc.** The only L-value in the identity is L(Sym² E, 1) at the edge of the critical strip. GRH would pin it to (log log N)^{±O(1)}, but unconditional bounds already pin it to N^{±ε}, so GRH changes constants, not exponents. The Frey curves on our table have L(Sym²,1) ∈ [0.94, 2.10] while the Szpiro ratio runs from 2.2 to 6.9. This repeats the Dec 10 verdict ("abc lives in an integer like deg φ") with the exact identity checked. **[N, R]**

6. **The motive side, one level down: abc's content is a deformation tangent space.** Mazur: the dual adjoint Selmer group Sel(Ad ρ_f)^∨ ≅ Ω_{R/W} ⊗ W, the Kähler differentials of the universal deformation ring at f. Hida/Wiles: its order equals the congruence module, which equals the normalised adjoint L-value L(1, Ad f)/(Ω⁺Ω⁻) (Hida, Pune lectures, Thms 3.12, 5.6, 5.7, for p ∤ N·k! and ρ̄ irreducible; Diamond–Flach–Guo arXiv 2512.02348 for the Bloch–Kato statement). **[K]** The congruence number is a multiple of deg φ, with equal p-parts when p² ∤ N (Agashe–Ribet–Stein). **[K]** So, away from primes dividing N, abc says the adjoint Selmer group of the Frey representation, i.e. the module of differentials of its deformation ring, has size at most N^{2+ε}. In function fields, Szpiro's proof of the same inequality runs through the Kodaira–Spencer map of the Frey family. This is the cleanest number-field meaning we have found for Scholze's "arithmetic Kodaira–Spencer" (track 8). **[K, R]** Pasten's unconditional Szpiro bounds (arXiv 1705.09251; 2609.17390: log Δ ≪ N log log N) work exactly here, bounding congruence measures η_f through Shimura curves. Full abc needs h ≪ log N, which they don't reach. **[K]**

7. **What this means for the Definition.** Under reciprocity the L-value factor is harmless and the whole abc content is the *period* of the Frey motive (its Faltings height). That is the Definition's base, the height datum (clause 1), not anything on the zeros side. This is why abc's proof term reads no L-function, why the release's motivic Height Conjecture reads none, and why the only abc–L meeting in the code is the orphan degree theorem, in the direction abc ⇒ automorphic integer. **[R]**

---

## 1. Baez's two parts, matched to what the code and literature do

| Baez part | role for abc | evidence |
|---|---|---|
| (1) reciprocity, motive ↔ automorphic | translates abc into an automorphic integer: deg φ, congruence module, adjoint Selmer | Frey/Murty degree conjecture; release `icoIciOneBound`; Hida/Mazur |
| (2) Grand RH on GL_n | only fixes L(Sym² E,1) or L(1, Ad f) to N^{±ε}; already true unconditionally to that precision | GHL lower bound; table §2 |
| motive heights (Kato) | the motivic abc itself: height(h¹A) ≤ (g/2+ε)·log rad(cond) | release `HeightConjecture.Statement`, `SlopeSharp` |

## 2. Numerics on Frey curves [N]

Scripts `frey.py`, `resid.py`; outputs `frey-out.txt`, `resid-out.txt`. Frey curve y² = x(x−a)(x+b), minimal model, PARI `ellmoddegree`, `E.area` (so 2h_F = −log area up to a constant), `lfunsympow(E,2)` at s = 2 (analytic s = 1).

| a + b = c | q | N | log|Δ|/log N | log deg/log N | L(Sym²,1) |
|---|---|---|---|---|---|
| 1 + 8 = 9 | 1.226 | 48 | 2.93 | 0.36 | 0.95 |
| 1 + 4374 = 4375 | 1.568 | 3,360 | 4.47 | 1.43 | 1.61 |
| 343 + 59049 = 59392 | 1.547 | 9,744 | 6.36 | 1.70 | 2.10 |
| 2 + 3¹⁰·109 = 23⁵ | 1.630 | 240,672 | 5.40 | 1.79 | 1.01 |
| 11² + 3²5⁶7³ = 2²¹·23 | 1.626 | 53,130 | 6.88 | **2.01** (Frey model, not optimal; the optimal curve gives 1.947, corrected 26 Dec 2026) | 1.53 |
| 1 + 2¹⁵ = 2¹⁵+1 | 1.041 | 174,768 | 3.68 | 1.41 | 1.52 |
| 1 + 26 = 27 | 0.756 | 1,248 | 2.23 | 0.84 | 1.39 |

The identity log deg − (2h_F + log N + log L(Sym²,1)) = −1.838 / −2.126 holds on all 20 curves to 3 decimals. [Corrected 26 Dec 2026, see the referee corrections at the top.] log|Δ_min| − 6(log deg − log N − log L) stays in [8, 28], the archimedean term, bounded above as theory says. So log deg/log N and the Szpiro ratio move together, and L(Sym²,1) does not.

## 3. Lean [L]

Repo branch `claude/project-thread-rcuyol`. Copied the 248 missing files of project 10's orphan closure (IcoIciOneBound, HCoeffIcoIci, NewformLevels.HType; 250 files, 38.8k lines) into `src/P/SzpiroConjecture/`, with the module-system syntax removed (`tools`-style conversion: drop `module`, `public import` → `import`, `@[expose] public section` → `section`). New `src/AbsoluteShtuka/LFunctions/ModularDegree.lean`:

- `qualitativeNaturalAbc` from `Chain.abc_every_eps`;
- `modularDegree_le` = `icoIciOneBound qualitativeNaturalAbc`: deg ≤ C·M^{2+δ}, given a newform with E's coefficients;
- `lValue_bounds` = `hCoeffIcoIci …`: ‖L^{(r)}(E,1)‖·|tors|² ≤ C·N′^{1/2+θ+δ}·Ω·heights (θ = 1/4 convexity), numerator of L(E,1)/Ω ≤ C·N′^{1/2+θ+δ}, small Mordell–Weil generators;
- `modularDegree_le_height` (no abc): deg ≤ C·M^{1+δ}·max(|c₄|³,c₆²)^{1/6};
- `degree_formula`: D·area = 4π²c²‖f‖²;
- `modularDegree_le_conductor (hNew) (hMod)`: level pinned to N′ up to 2¹²3³; hypotheses = modularity in Atkin–Lehner form (Wiles–BCDT, not in Mathlib) and `CuspFormPrimeCondition` (a cusp form whose coefficients are multiplicative at p has p | M; standard newform theory, left open by the release too).

Compiled Dec 26: `lake build AbsoluteShtuka.LFunctions.ModularDegree` succeeds, and `#print axioms` on all four theorems gives only propext, Classical.choice, Quot.sound. Not new mathematics (Frey 1987, Murty; Goldfeld–Szpiro). New: machine-checked from a compiled abc, with modularity (and for the pinned level, one newform fact) as the only hypotheses.

## 4. Next steps, ranked

1. **Converse in Lean (L ⇒ abc direction).** deg φ ≪ N^{2+ε} + L(Sym² E,1) ≫ 1/log N ⇒ Szpiro. Neither edition has the L(Sym²,1) lower bound. This is the one place where an L-function *proves* toward abc (only as an equivalence, not a proof). Worth it only if Lui wants the full Frey triangle machine-checked.
2. **Motivic abc beyond weight 1.** The release's height conjecture is for h¹ of abelian varieties. A Kato-height version for higher-weight motives (h ≤ slope·log rad(cond)) is not in the release and, as far as we found, not a standard conjecture. Test: does the Definition's height datum compute Kato's height (Hodge metric + Néron/H¹_cf integral structure) on h¹(E)? If yes, clause 1 is "the Kato height of the motive of a+b=c". Paper round.
3. **Arithmetic Kodaira–Spencer as the deformation tangent space.** Compare the Definition's derivative half (Witt translation, carry) with Ω_{R/W} of the Frey representation at a prime ℓ ∤ N: both are first-order deformation objects at one auxiliary prime. Check whether Alpöge's auxiliary-prime selection plays the role of Taylor–Wiles primes. Speculative; a paper round could settle "same object or analogy only".
4. Not worth doing: GRH or Grand RH as an abc input (idle for exponents, §0.5); Colmez-type height formulas (they cover only CM motives, and Frey motives are non-CM; the release's André–Oort uses theta-null heights, not Colmez).

## 5. Not checked

- The HeightConjecture closure was traced on the explorer graph only (graph level, not a build).
- Proof bodies of the orphan project-10 theorems beyond the top-level terms.
- The p | N part of the adjoint Selmer ↔ degree link (ARS equality needs p² ∤ N; Frey curves have 2-power and possibly p² | N at 2).

## Sources

- Baez, [Post-Millennium Problem 1](https://johncarlosbaez.wordpress.com/2026/12/25/post-millennium-problem-1/) and [series announcement](https://johncarlosbaez.wordpress.com/2026/12/21/post-millennium-problems/).
- Pasten, [Shimura curves and the abc conjecture](https://arxiv.org/abs/1705.09251); [Improved bounds for Szpiro's conjecture](https://arxiv.org/pdf/2609.17390) (Sep 2026).
- Hida, [Pune lectures on adjoint Selmer groups](https://www.math.ucla.edu/~hida/Lec14PuneF.pdf).
- Diamond–Flach–Guo, [Adjoint motives of modular forms and the Tamagawa number conjecture](https://arxiv.org/abs/2512.02348v1).
- Agashe–Ribet–Stein, [The modular degree, congruence primes and multiplicity one](https://arxiv.org/pdf/0810.5176).
- Kato, [Heights of motives](https://ar5iv.arxiv.org/html/1306.5691); Koshikawa, [On heights of motives with semistable reduction](https://arxiv.org/pdf/1505.01873).
- Wei, [Smallness of Faltings heights of CM abelian varieties](https://arxiv.org/abs/2111.00617) (Colmez side).

---

## 6. Follow-up rounds (Dec 26 afternoon, run at the coordinator's suggestion after Lui's "iterate")

### 6.1 Converse in Lean, as far as it goes without L(Sym²E,1) [L]

`src/AbsoluteShtuka/LFunctions/Converse.lean`, theorem `szpiro_of_degree`: for fixed δ, C,
**degree bound `DegreeBoundAt δ C` + Petersson lower bound `PeterssonLowerBound δ` ⇒
max(|c₄|³, c₆²)^{1/6} ≤ K·M^{1+2δ}·(1 + log max(|c₄|³, c₆²))**, i.e. log H ≤ (6+12δ) log M + O(log log H): modified Szpiro.
Inputs from release code only: degree formula `icoIci_6` (D·area = 4π²c²‖f‖²), area = lattice covolume `corollariesInProof_500`, area ≤ C₀·H^{−1/6}(1 + log(H/|Δ|)) `addIdentityLinearCombination`, a₁ = 1 `baseChangeLFunction`; plus our lemma |Δ| < H from 1728Δ = c₄³ − c₆². Builds; standard axioms only.
The one hypothesis, ‖f‖² ≥ κ·M^{1−δ}, is the Rankin–Selberg form of L(Sym² E, 1) ≫ N^{−δ} (Goldfeld–Hoffstein–Lieman give ≫ 1/log N for non-CM E). With `modularDegree_le` this closes the Frey triangle in Lean: **abc ⇒ degree bound ⇒ (given the L(Sym²) lower bound) Szpiro**. This is the only place an automorphic L-value is an input toward abc, and it enters as a lower bound on a size, at the edge of the strip, not through zeros. Formalising GHL would be a separate analytic project (Rankin–Selberg unfolding, Hoffstein–Lockhart, Sym² holomorphy); not started.

### 6.2 Round 2: is clause 1 Kato's height of a motive? [K, N, R]

Kato's height of a pure motive M is the Arakelov degree of L(M) = ⊗_r (det gr^r M_dR)^{⊗r}: a weighted degree Σ_r r·deg(gr^r) of the Hodge filtration, with the Hodge metric at ∞ and a p-adic Hodge integral structure (H¹_cf; Néron Lie algebra for abelian varieties). Clause 1's J is also a degree of a weighted filtration (support function of a matroid base polytope; shifts β = Faltings–Wüstholz weights), with Δ_𝔭 a lattice volume at each prime (schmidt-height-datum memo).

- **Same kind of functional.** Both are "Arakelov degree of a filtered integral structure, weighted by filtration index". [R]
- **Same values on the Frey motive, up to O(log log).** 2h_F(E_{a,b,c}) − log c stays in [−5.3, −2.6] on 25 triples with log c from 2.2 to 27.7, drifting like −log log c (`kato.py`, `kato-out.txt`). So h_Kato(h¹E_{a,b,c}) = ½·h(a:b:c) + O(log log c), and the conductor is rad(abc) up to powers of 2. The release's slope g/2 = ½ is exactly the factor ½ here. [N, K: Silverman's comparison of Faltings and naive heights]
- **Not the same data.** (i) The Definition has no archimedean metric (η is a Hahn–Banach price from Hadamard); Kato's height needs the Hodge metric. (ii) At bad primes Kato uses p-adic Hodge integral structures; clause 1 uses the valuated matroid of ord_𝔭 Plücker coordinates. They agree at good primes (Fontaine–Laffaille lattices are lattices). (iii) Clause 1 is evaluated on the triple (a point of ℙ¹ with legs 0, 1, ∞, a Kummer-type mixed object), and Kato's paper defines heights for pure motives. The passage triple → Frey motive is Frey's construction, not part of the Definition.
- **Verdict: half.** Clause 1 computes the same number as Kato's height of the Frey motive (×2, up to log log), by a functional of the same shape, but it is not Kato's construction: it lacks the archimedean Hodge metric and works on the triple, not on h¹. A Definition stated "through motives" would read: *the Kato-type weighted degree of the integral structure attached to a+b=c, with the archimedean place replaced by the information layer.* The release's HeightConjecture is the theorem that version proves for all h¹(A).

### 6.3 Round 3: Alpöge's auxiliary prime vs Taylor–Wiles primes [K, S, R]

| | Taylor–Wiles primes q | Alpöge/Sernau auxiliary prime P |
|---|---|---|
| how chosen | Chebotarev: q ≡ 1 mod ℓⁿ and ρ̄(Frob_q) regular semisimple | any large prime outside cofinite exclusions (P ∤ t, M, t^β + M^{k²}); no congruence, Frobenius at P never read (clause8-prime-count memo) |
| how many | r = dim of dual Selmer, at each level n | one per stage |
| limit | patching over n, via ultrafilters in modern versions (Scholze, Kisin) | stageUltrafilter: lim_k lim_P (Sernau GenericReduction.lean) |
| depth | n at the residual prime ℓ, through q ≡ 1 mod ℓⁿ | Witt length n at P itself (digits mod Pⁿ) |
| job | kill the dual Selmer group, so R = T and \|Sel(Ad)\| = η exactly | make a global filtration reduce faithfully to a local digit model, then a Liouville **inequality** at P |
| output | an identity (Bloch–Kato for the adjoint) | an inequality (height ≤ (1+ε)·log rad + C) |

- **Same method, opposite jobs.** Both borrow Frobenius-type structure at auxiliary primes chosen by counting and pass to an ultralimit. But Taylor–Wiles primes compute the tangent space exactly and say nothing about its size. Alpöge's prime bounds a height and computes no Selmer group. [R]
- **The adjoint Selmer link, made precise.** Through Taylor–Wiles (R = T) and Hida, abc becomes |Sel(Ad ρ_E)| ≈ η_f ≈ deg φ ≤ N^{2+ε} (away from ℓ | N). This is how Pasten's route works: Taylor–Wiles gives the identity, and the inequality has to come from elsewhere (Shimura-curve counting, so far h ≪ N log log N). Alpöge's engine supplies the inequality directly on the height side. So in the motive picture, Alpöge's prime is **not** a Taylor–Wiles prime. It is the missing inequality that Taylor–Wiles leaves open. [R]
- **Two "arithmetic Kodaira–Spencers".** (a) Global: the deformation tangent space H¹_f(ℚ, Ad ρ) ≅ (Ω_{R/W})^∨, whose size is abc's content. (b) Local at one prime: Buium's p-derivation and the Frobenius-lift obstruction, which is the Definition's derivative half (Witt translation, carries; shtuka-gaps memo: KS local only, global assembly = abc). abc is the statement that the local one at a generic prime controls the global one. No known theorem connects (a) and (b) directly. [R]
- **Verdict: no** (analogy at the method level only). The testable difference is clean: Taylor–Wiles needs a congruence and a regular-Frobenius condition, and Alpöge's selection uses neither.

### 6.4 Where the iteration stops

No further round has a real next step at the scale of this thread:
- Formalising the L(Sym²E,1) lower bound (GHL) is a large analytic project. It would only close an equivalence, not prove anything new.
- Kato heights for mixed (Kummer) motives would let the triple itself carry a motivic height. That is a research question in its own right, and the Frey construction already gives the numbers.
- Connecting the global (Selmer) and local (Buium) Kodaira–Spencer classes would be new mathematics. A positive answer would essentially be a new proof strategy for abc via R = T.
