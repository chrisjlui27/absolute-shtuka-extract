# Adjoint Selmer of the Frey curve: global × local decomposition (pass `local-global`)

Dec 26 2026. Brief: `../BRIEF-common.md`. Background: `research/l-functions-motives/memo.md` §0.3–0.6, §6.3.
Setup: E = E_{a,b,c}: y² = x(x−a)(x+b), N its conductor (rad(abc) up to a power of 2). Δ = Δ_min, so v_q(Δ) = 2v_q(abc) at odd q. ℓ ≥ 5 is a prime and W = Ad⁰ρ_{E,ℓ} ⊗ ℚ_ℓ/ℤ_ℓ. ρ̄_{E,ℓ} is irreducible for ℓ ≥ 5 (full rational 2-torsion plus Mazur) **[K]**.

## 0. Answer in one screen

**Verdict.** The size splits as *one global piece × a product of local pieces*. All of the height (log c) sits in the global piece. The local pieces see each bad prime q only through its exponent v_q(Δ) and its residue class mod ℓ. They never see v_q·log q, which is what the height is made of. So the split matches the project's earlier finding. rad enters as a per-prime count, and the hard part is height-type and global. **[R, N]**

1. **Mod ℓ dimension (Greenberg–Wiles).** h¹_Σ(Ad⁰ρ̄) − h¹_{Σ*}(Ad⁰ρ̄(1)) = Σ_{q∈Σ} h⁰(ℚ_q, Ad⁰ρ̄(1)). The minimal problem is balanced: ∞ gives −1, Fontaine–Laffaille at ℓ gives +1, unramified gives 0. Each relaxed bad prime q adds
   - **1** if ℓ | v_q(Δ) (ρ̄ unramified at q, the level-lowering case),
   - **0** if ℓ ∤ v_q(Δ),
   - plus extra terms only when q ≡ ±1 mod ℓ.

   So relaxing at all bad primes adds at most #{q | N : ℓ | v_q Δ} + #{q | N : q ≡ ±1 (ℓ)} ≤ 2ω(N). This is a pure prime count, an ω(N) quantity. **[K formula; R local computation]**
2. **Length, the local factor at a multiplicative q.** On the Tate curve the monodromy on T_ℓE is v_q(Δ)·(nilpotent). From that I get Tam_q(Ad⁰ρ_E) = ℓ^{ord_ℓ v_q(Δ)}, and the same value for the relaxation index #H⁰(ℚ_q, W(1)) when q ≢ ±1 mod ℓ. Taking the product over all ℓ ≥ 5: **Π_q Tam_q(Ad⁰) = the (ℓ ≥ 5)-part of Π_{q mult} v_q(Δ) ≤ 2^{ω(N)}·d(abc) = c^{O(1/log log c)}**. That is height-subexponential and harmless (this is a log of exponents, not the height itself). Relaxing further, at q where ℓ ∤ v_qΔ, would bring in factors (q−1)((q+1)² − a_q²) ≈ q³. Those are rad-type, but they would change the exponent 2, so the right Selmer condition matters. **[R derivation; N checks 3–4]**
3. **Decomposition, ℓ ≥ 5, ℓ ∤ N.**
   ord_ℓ deg φ_E = ord_ℓ η_E = length Sel_{D_N}(W) = **length H¹_f(ℚ, W) + Σ_{q|N mult} ord_ℓ v_q(Δ)** (when q ≢ ±1 mod ℓ).
   - The first term is the "new congruence" part: congruences of f_E with other newforms of level N.
   - The second term is the level-lowering part (Ribet): congruences with oldforms coming from level N/q, to depth ord_ℓ v_qΔ.
   - Steps used: deg = η (Agashe–Ribet–Stein, ℓ² ∤ N), η = |Sel| (Wiles, Taylor–Wiles, Diamond), Sel/H¹_f = local index (Greenberg–Wiles). **[K chain; R the explicit local index]**
4. **Precise "abc ⇔".** Write deg φ_E = D_{2,3}·D_{ℓ|N}·S(E)·T(E), where
   - S(E) = Π_{ℓ≥5, ℓ∤N} |H¹_f(ℚ, Ad⁰ρ_{E,ℓ}⊗ℚ_ℓ/ℤ_ℓ)| is the global piece,
   - T(E) = (ℓ ≥ 5, ℓ ∤ N)-part of Π_q v_q(Δ) is the local piece, = c^{o(1)}.

   Since log deg = 2h_F + log N + log L(Sym²E,1) − c₀ and 2h_F = log c + O(log log c):
   - **abc ⇒ S(E) ≪ N^{2+ε}.**
   - **S(E) ≪ N^{2+ε} ⇒ abc**, *provided* D_{2,3}·D_{ℓ|N} ≪ (Nc)^{o(1)}. That proviso is not known, and it is numerically large at our scale (item 6).

   The global piece carries log c + log N. Here log N enters with coefficient 1 as the level volume (Petersson normalisation), not through local Selmer factors. **[K, R]**
5. **Numerics [N].**
   - At 2 level-lowering examples (1+242=243 with q=3, ℓ=5; 1+4374 with q=3, ℓ=7), there is a newform g of level N/q with g ≡ E mod λ (a_p for p ≤ 300), and ord_λ((q+1)² − a_q(g)²) = 1 = ord_ℓ v_q(Δ).
   - ℓ^{Σ_q ord_ℓ v_q(Δ)} | deg φ_E held on **all 88 + 6 tested (curve, ℓ) pairs**, with q multiplicative and ℓ ≥ 5. This includes 2+3¹⁰·109 = 23⁵, where 5 | v_3Δ = 20 and 5 | v_23Δ = 10: predicted 5², found 5³.
   - Along 1 + (3^k − 1) = 3^k, log ΠTam_q / log c falls from 0.67 to 0.16 (k = 5…80).
6. **Caveat, new and important.** On Frey curves with N ≤ 3·10⁵, the **2-part of deg φ accounts for on average 65% of log deg** (v₂(deg) between 6 and 16, minus v₂(ΠTam) between 2 and 12). The ℓ ≥ 5 Tamagawa part is 0–3.2 nats. ℓ = 2, where ρ̄ is trivial (Eisenstein), is outside the adjoint-Selmer/R = T theory. So at this scale the theory's S(E)·T(E) covers only part of log deg. Whether D₂ grows like the height or like ω(N) is open. This is the lead to follow. **[N; R]**

## 1. Mod ℓ Euler characteristic (task 1)

Greenberg–Wiles (DDT Thm 2.19): h¹_L(M) − h¹_{L*}(M*) = h⁰(M) − h⁰(M*) + Σ_v (dim L_v − h⁰(ℚ_v, M)), with M = Ad⁰ρ̄ and M* = Ad⁰ρ̄(1). Global h⁰ = 0 because ρ̄ is absolutely irreducible.

- **∞:** L_∞ = 0 and h⁰(ℝ, Ad⁰) = 1, giving **−1**.
- **ℓ (FL/flat):** dim L_ℓ = h⁰ + dim Ad⁰/Fil⁰ = h⁰ + 1, giving **+1**.
- **q ≠ ℓ, unramified condition:** dim H¹_ur = h⁰, giving **0**.
- **q relaxed (L_q = H¹):** the local Euler characteristic gives dim H¹ = h⁰(M) + h⁰(M*), so the contribution is **h⁰(ℚ_q, Ad⁰ρ̄(1))**.

Cases for h⁰(ℚ_q, Ad⁰ρ̄(1)) **[R]**:
- **ρ̄ unramified at q** (good q, or multiplicative q with ℓ | v_qΔ): Frobenius eigenvalues on Ad⁰(1) are q, qα/β, qβ/α. In the level-lowering case α/β ≡ q^{±1}, so the eigenvalues are {q², q, 1} and h⁰ ≥ 1, with equality when q ≢ ±1 mod ℓ. The length version is #H⁰ = |(q−1)((q+1)² − a_q²)|_ℓ^{−1}.
- **ρ̄ Steinberg ramified** (ℓ ∤ v_qΔ): the flag on Ad⁰(1) has characters ε², ε, 1. ad(N) has a 1-dimensional kernel (the ε² line). So h⁰ = [q² ≡ 1 mod ℓ].

## 2. Integral local factor at a Tate prime (task 2/3) [R]

Put n = v_q(Δ) = v_q(q_E) and k = ord_ℓ n. On the integral basis {e, h, f} of Ad⁰, the generator σ of tame inertia acts by exp(n·ad e):
- f ↦ f + nh − n²e,
- h ↦ h − 2ne,
- e ↦ e.

On (ℚ_ℓ/ℤ_ℓ)³ the I-invariants are e ⊗ ℚ_ℓ/ℤ_ℓ ⊕ h ⊗ ℓ^{−k}ℤ/ℤ ⊕ f ⊗ ℓ^{−k}ℤ/ℤ. Frobenius acts by 1, 1, q^{−1} on W, and by q², q, 1 on W(1).

- **Tamagawa factor.** Tam_q = #(W^I/div)^{Frob} = ℓ^k·ℓ^{min(k, ord_ℓ(q−1))}.
- **Relaxation index.** #H⁰(ℚ_q, W(1)) = ℓ^k·ℓ^{min(k, ord(q−1))}·ℓ^{ord(q²−1)}.

Both equal ℓ^{ord_ℓ v_q(Δ)} when q ≢ ±1 mod ℓ. This is the same exponent as Serre's criterion "ρ_E mod ℓ^k is unramified at q ⇔ ℓ^k | v_q(Δ)" **[K]**. It also matches the Shimura-curve degree ratio deg φ_N / deg φ^D ≈ Π_{q|D} c_q (Ribet–Takahashi; Takahashi) **[K, recalled, not re-read]**.

Product over all ℓ: Π_q v_q(Δ). Bound: Π_q 2v_q(abc) ≤ 2^{ω(N)} d(abc) ≤ exp(O(log c / log log c)) **[K divisor bound]**.

So the local data is Σ_q log v_q(Δ). The height is Σ_q v_q(abc) log q. Only the exponent's logarithm is local.

## 3. Numerics (scripts and outputs in this folder) [N]

cypari2 (PARI 2.19.1 via pip). Models are `ellminimalmodel(ellinit([0,b−a,0,−ab,0]))`.

- **`localfactors.py`:** v_q(Δ), Kodaira types and c_q on 16 triples. c_q = v_q(Δ) at split multiplicative q, and c_q ∈ {1, 2} at non-split q.
- **`levellower.py`:** level-lowering congruence and ord_λ((q+1)² − a_q(g)²) = ord_ℓ v_qΔ = 1 (2 examples; ord ≥ 2 was not reachable at feasible levels).
- **`tamdivides.py`, `tamextra.py`:** ℓ^{Σ ord_ℓ v_qΔ} | deg φ held on 88/88 pairs (c ≤ 300, N ≤ 2.5·10⁵, multiplicative q, ℓ ≥ 5), including 37 pairs with ℓ | N. It also held on 4 extra high-quality curves.
  - Caution: an earlier run that included additive q = 2 had 189 "failures". The Tate-curve formula does not apply at additive q, as expected.
- **`family.py`:** along 1 + (3^k − 1) = 3^k and 1 + (2^k − 1) = 2^k, k ≤ 80, log ΠTam / log c falls from about 0.6 to 0.16–0.22.
- **`split.py`:** log deg split as (2,3-part) + (local ℓ ≥ 5 part) + rest, on 17 curves. Example: 2+3¹⁰·109 has deg = 2¹⁰·3²·5³·3863. The 3863 is "new congruence" (global), 5² is local, and the rest is ℓ ≤ 3 or extra.
- **`twopart.py`, `twopart2.py`:** v₂(deg) and v₃(deg) against ω(N) and v₂(ΠTam) on 28 curves.
  - The share of log deg in the 2-part has mean 0.65.
  - v₂(deg) − v₂(ΠTam) ranges from 2 to 12.
  - v₃(Tam) ≤ v₃(deg) on 28/28.

## 4. Not checked

- I did not re-read DDT, DFG, Ribet–Takahashi, Takahashi or ARS today. The marks [K] are from memory, with the theorem numbers as I recall them.
- I did not check that my integral local computation agrees with DFG's treatment of Tam_q(Ad⁰) at multiplicative q.
- I did not prove equality (rather than an upper bound) of the Greenberg–Wiles relaxation index. The identity in §0.3 is "≤ with equality under R = T at both levels" **[R]**.
- I did not cover q ≡ ±1 mod ℓ or the q = ℓ semistable condition in detail. In the ℓ | N case, the divisibility was checked numerically only.
- At ℓ = 3 I did not handle a possibly reducible ρ̄. The ℓ = 2 Eisenstein part has no theory here.
- I did not find a case with ord_ℓ v_qΔ ≥ 2 at a feasible level for the newform check.
- I did not verify the "level volume" reading of the coefficient-1 log N term against the period formalism.

## Sources

- Wiles, *Modular elliptic curves and FLT*, Ann. Math. 141 (1995), Ch. 1–2 (Prop 1.6 and the η_Q formula).
- Darmon–Diamond–Taylor, *Fermat's Last Theorem* (1995), Thm 2.19 (Greenberg–Wiles), §4.2 and §5 (numerical criterion). https://www.math.brown.edu/fdiamond/papers/ (author page; not fetched).
- Diamond–Taylor, *Non-optimal levels of mod ℓ modular representations*, Invent. Math. 115 (1994).
- Ribet, Invent. Math. 100 (1990) (level lowering).
- Ribet–Takahashi, PNAS 94 (1997).
- Takahashi, J. Number Theory 90 (2001).
- Agashe–Ribet–Stein, *The modular degree and the congruence number of a weight 2 cusp form*, Acta Arith. 151 (2012). https://arxiv.org/abs/1005.4016 (not fetched).
- Diamond–Flach–Guo, Ann. Sci. ENS 37 (2004).
- Fontaine–Perrin-Riou (Tamagawa factors).
- Background memo `research/l-functions-motives/memo.md`.
