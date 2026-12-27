# abc's bound on L(E,1)/Ω, compiled and joined with OpenAI's rank theorem and elliptic RH

26 Dec 2026. Thread "Compile abc's bound on L(E,1)/Ω" (item 2 of the L-function next steps).
Lean: `src/AbsoluteShtuka/LFunctions/ShaBound.lean`, axiom check `l-value-sha/Axioms.lean`.
Tags: [L] compiled Lean, [S] read in source, [M] classical mathematics.

## 0. Answer

1. **The release's abc ⇒ L(E,1) theorem was already compiled in PR 82** (`lValue_bounds = hCoeffIcoIci qualitativeNaturalAbc`).
   What had not been done is reading its hypotheses. The theorem has **two branches** [S]:
   - θ = 1/4 if the cusp form f is a Fricke eigenform (convexity);
   - **θ = 0 if the entire continuation G has no zero with Re s > 1.** In the classical normalisation
     (centre s = 1) that is exactly the Riemann hypothesis for E. So the release proves
     *abc + RH for E ⇒ Lindelöf-strength* bounds on L^{(r)}(E,1)/(Ω·Reg).
2. **OpenAI's BSD release proves elliptic RH in Lean** (`RankCircuits.HW.EllipticRH`, a conjunct of
   `RankCircuits.Arithmetic`), together with rank = analytic rank (`BSD.MainStatement`). Both trees use
   Mathlib's own `WeierstrassCurve.LFunction` at the same Mathlib commit d13f23b. [S]
3. **New compiled theorems** [L], taking OpenAI's statements verbatim as hypotheses:
   - `ne_zero_of_rh`: EllipticRH + completion ⇒ L ≠ 0 on Re s > 1 (Γ has no zeros), i.e. the release's θ = 0 hypothesis.
   - `derivative_le_of_rh`: for all r, k, δ there is C with
     ‖L^{(r)}(E,1)‖·|E(ℚ)_tors|² ≤ C·N′^{1/2+δ}·M^{δ}·Ω·Reg(P) for every k independent points P.
   - `leadingTerm_le`: given `MainStatement`, at r = rank E(ℚ) the order of vanishing is r, so the
     left side is the BSD leading term.
   - `analyticShaTam_le`: L^{(r)}(E,1)·|tors|²/(r!·Ω·Reg(P)) ≤ C·N′^{1/2+δ}·M^{δ}/r!.
   - `sha_le_of_bsdFormula`: **if** the BSD leading-term formula holds (hypothesis), |Ш| ≤ C·N′^{1/2+δ}·M^{δ}/r!.
   - `derivative_le_convex`: the θ = 1/4 branch, no RH, Fricke hypothesis.
4. **What it gives toward the Ш part of BSD.** With modularity at level M = N (newform), N′ | N, so the
   analytic order of Ш times ∏c_p is ≪_{r,ε} N^{1/2+ε}: this is Goldfeld–Szpiro's bound, for the
   *analytic* Ш. It becomes a bound on the actual |Ш| only through the BSD leading-term formula,
   which no Lean proves over ℚ (OpenAI's paper 002 claims it for q^∞-Selmer corank ≤ 1, no Lean;
   OpenAI's Lean has the full formula only over function fields). So: **a compiled bound on the
   BSD-predicted Ш, not on Ш.** Without RH, the convexity branch gives N^{3/4+ε}.
5. Consistent with Lui's Dec 20 decision to retire the Ш bound as a machinery target: nothing here is
   new mathematics or a new attack. It is the classical Goldfeld–Szpiro (1995) argument, already in
   the release, now fed by our compiled abc and OpenAI's RH and rank theorems.

## 1. The release statement, unfolded [S]

`WeierstrassCurvePeriodPairCondition_30` (src/P/SzpiroConjecture/LSeriesBounds/QualitativeNaturalAbcCondition.lean):
∀ r k δ>0, ∃ C ≥ 1, ∀ W : WeierstrassCurve ℤ, period pair L, level M, f ∈ S₂(Γ₀(M)), G : ℂ → ℂ, θ,
- `IsGloballyMinimalCastRingHom W L f`: Δ ≠ 0, W globally minimal, L the period lattice of W, M ≥ 1,
  **qExpansion f has coefficients (W/ℚ).LFunction** (modularity as hypothesis, any level M);
- `DifferentiableLSeriesCondition`: G entire and G = Σ aₙ n^{-s} on Re s > 2;
- `NatAbsMinCondition f G θ`: (θ = 0 ∧ G ≠ 0 on Re s > 1) ∨ (θ = 1/4 ∧ f is a W_M-eigenform, sign ±1);

then with B = C·N′^{1/2+δ}·M^{θ+δ}:
(a) for k ℤ-independent points P: ‖G^{(r)}(1)‖·|tors|² ≤ B·Ω·det(⟨Pᵢ,Pⱼ⟩);
(b) if G(1) ≠ 0 then L ∩ ℝ = ℤΩ₀ and every n whose prime powers divide the rational number G(1)/Ω₀ has n ≤ B
    ("numerator of L(E,1)/Ω ≤ B").

Dictionary: N′ = `corollariesInProof_3` = ∏_{p|Δ} (p² if p | c₄ else p), which divides the conductor N
for a minimal model. Ω = `twoCubicInProof` = 2∫_{4x³+b₂x²+2b₄x+b₆>0} dx/√(…) = ∫_{E(ℝ)}|ω| (the BSD real period,
all components). ⟨P,Q⟩ = (ĥ(P+Q) − ĥ(P) − ĥ(Q))/2 with ĥ = lim h(x(2ᵐP))/4ᵐ (Mathlib naiveHeight): the
Cremona/Sage normalisation used in the BSD regulator; any 2^r discrepancy is absorbed in C(r).
C depends on r and k: the bound is uniform only over curves of fixed rank.

The abc input enters only through 1/Ω ≪ H^{1/12} ≤ N^{1/2+ε} (modified Szpiro); the M^θ factor is the
L-value bound (convexity, or Lindelöf under RH).

## 2. OpenAI statements used (openai/math @ 25d68c07) [S]

- `OAI.NumberTheory.RankCircuits.HW.IsCompletion E L Λ`: L entire Euler product on Re > 3/2,
  Λ = N^{s/2}(2π)^{-s}Γ(s)L(s) on Re s > 0 for some N, Λ(2−s) = ±Λ(s).
- `HW.EllipticRH E`: Λ(s) = 0 ⇒ Re s = 1. Proved inside `RankCircuits.Arithmetic` (`EllipticRank.Main.arithmetic`),
  used by `BSD.RADCOM.C09.Energy.Elliptic.bound`. `HW.Radial E` even states L ≠ 0 on Re s > 1 directly.
- `BSD.MainStatement`: ∃! entire IsLFunction L, and analyticOrderAt L 1 = a = Module.rank ℤ E(ℚ).
- `RankCircuits.CompletionExistence` from `XL.Modularity.completion`.
- Bridge `BSD.lSeries_eq` (IsLFunction L ⇒ L = E.LSeries on Re > 3/2) is **private**; here it is the hypothesis `hbridge`.

## 3. What is and isn't discharged

| Input | Status |
|---|---|
| abc | discharged (our `Chain.abc`) |
| modularity as a Mathlib cusp form f on Γ₀(M) with E's q-expansion | hypothesis (OpenAI's modularity is an `Atlas`, not a CuspForm; sibling thread "Make the modular degree bound unconditional") |
| completion, elliptic RH, rank = order | OpenAI theorems, taken verbatim as hypotheses; not joined (full OpenAI closure is 14,694 modules; our bsd/ extract omits production/modularity/Join) |
| L-series bridge | OpenAI private lemma, hypothesis |
| BSD leading-term formula over ℚ | not in any Lean; hypothesis of `sha_le_of_bsdFormula` only |
| Néron–Tate positivity (Reg > 0) | not needed for the upper bound |

## 4. Not checked
- The release's proof route for the θ = 0 branch (it is compiled; I did not read how Lindelöf is derived).
- The OpenAI theorems themselves (compiled by OpenAI and Sutherland's page; not rebuilt here).

## 5. Build
`lake build AbsoluteShtuka.LFunctions.ShaBound` (11,675 jobs, Lean 4.34.1, Mathlib d13f23b, Mathlib cache) succeeds;
`lake env lean l-value-sha/Axioms.lean` prints only `propext, Classical.choice, Quot.sound` for all seven theorems
(`axioms-out.txt`). Fresh-container rebuild of the chain took about 1 h 45 min on 4 cores.

## 6. Update: modularity discharged (27 Dec, using PR 97)

Sibling thread "Make the modular degree bound unconditional" compiled OpenAI's modularity into the
release's cusp-form format (`Unconditional.modularity`, PR 97) and applied the release's own proof of
`CuspFormPrimeCondition`, which pins the level to N′ (`modularDegree_le_conductor_unconditional`).
New file `src/AbsoluteShtuka/LFunctions/ShaBoundUnconditional.lean` (branch merged with PR 97's) [L]:

- `derivative_le_convex_unconditional`: **no hypotheses at all.** For every globally minimal W with Δ ≠ 0
  and every entire continuation G of L(E,s): ‖G^{(r)}(1)‖/r!·|tors|² ≤ C(r,k,δ)·N′^{3/4+δ}·Ω·Reg(P).
  So the analytic Ш·∏c_p ≪ N^{3/4+ε} at the order of vanishing, with only "r = rank" to make it the BSD term.
- `derivative_le_of_rh_unconditional`: same with exponent 1/2+δ, hypotheses = OpenAI completion, elliptic RH, bridge.
- `analyticShaTam_le_unconditional`: + `MainStatement` ⇒ at r = rank, L^{(r)}(E,1)·|tors|²/(r!·Ω·Reg) ≤ C·N′^{1/2+δ}.
  M no longer appears: the level is pinned to N′, which divides the conductor.

Left as hypotheses: OpenAI's completion/RH/rank/bridge (compiled by OpenAI, closures not added to this build;
adding them = extending modularity/ with closure.py), and the BSD formula over ℚ (no Lean).
Build: `lake build AbsoluteShtuka.LFunctions.ShaBoundUnconditional` 13,139 jobs; all ten theorems standard axioms
(`axioms-out.txt`). Needs `sysctl -w vm.max_map_count=1048576`.
