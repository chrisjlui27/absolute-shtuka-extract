# The MUX pairing q, third pass (global routes) — memo (Dec 26)

Question (step 8 of the Dec 25 list): decide q = ⟪𝓘(m), 𝓘(c₀, c₁)⟫ for m = MUX(c₀; c₁, c₂) by a global route, since no local rule on the 8 outcomes decides it. Known: q ∈ [0.3101, 0.5] bit. Previous memos: `research/mux-pairing/`, `research/mux-pairing-2/`. Units are bits.

## Verdict

1. **q is still not decided; the interval stays [0.3101, 0.5].**
2. **New theorem (Lean, compiled): the "union angle" is a metric on all random variables.** Put Θ(A, B) = arccos √(H(A)/H(A,B)) + arccos √(H(B)/H(A,B)), the length of the path A → (A,B) → B, whose cosine is Theorem A. Then Θ(A, C) ≤ Θ(A, B) + Θ(B, C) for every jointly distributed A, B, C, from the Shannon inequality H(A,C) ≤ H(A,B) + H(B,C) − H(B) alone. On nested pairs Θ is the exact angle. **Consequence: no chain of nested angles, through any auxiliary variables, on any number of copies, randomized or not, can raise the MUX pairing above 0.3101.** This upgrades the Dec 25 finding ("the angle closure on 8 outcomes and on 2 copies stops at Theorem A") from a computation to a theorem at every scale. The lower-bound side of the question is closed for the whole angle method.
3. **What can still move the floor is narrow.** The Θ-floor table is *not* closed under superadditivity in general (explicit counterexample below), so mixing superadditivity with angles is the only remaining way the angle-type closure could rise. For the MUX pair I searched it with randomized auxiliaries X (asymptotic functions of E) and splits of (c₀, c₁) into its two independent bits: no gain, the optimum is the join path again. Witsenhausen (maximal correlation 1/√2) already rules out pure superadditivity. So a proof of q = ½ must use CAT(0) comparison beyond angles (the four-point inequality, which the floor table fails), the splitting axiom, or the model itself.
4. **Sernau's model law cannot be computed from the source.** `OfLogVolume` builds the model from a mean of slopes, an ultralimit and an uncomputed normalising factor; the model's docstring says outright "the law of F(x) is never computed". Since those steps involve choices (a Banach-type mean, an ultrafilter), "q in Sernau's model" is not even a single number unless the axioms force it. So route (a) collapses into route (b): only a rigidity theorem from the axioms can pin it.
5. **Upper side (second cone at q ≈ 0.33): not attempted beyond the earlier failures.** The Dec 25 mixed table at q = 0.329 remains the concrete target.

## 1. The theorem

Lean: `definition/pairing/PairingBound/UnionAngle.lean` (imports only Mathlib, builds in seconds; axioms propext, Classical.choice, Quot.sound; copy and axiom report in `lean/`).

| Lean | statement |
|---|---|
| `nestAngle a J` | arccos √(a/J), the angle of a nested pair with entropies a ≤ J |
| `unionAngle a b J` | nestAngle a J + nestAngle b J |
| `nestAngle_le_add` | a ≤ J ≤ T ⇒ angle(a,T) ≤ angle(a,J) + angle(J,T) |
| `key` | b ≤ x, y, T = x + y − b ⇒ angle(x,T) + angle(y,T) ≤ angle(b,x) + angle(b,y) |
| `unionAngle_triangle` | Θ(a,c; Jac) ≤ Θ(a,b; Jab) + Θ(b,c; Jbc) given max ≤ joint and Jac ≤ Jab + Jbc − b |
| `unionAngle_nested` | Θ(a,b; b) = nestAngle a b |

Hand proof (four lines). Let T = H(A,B) + H(B,C) − H(B) ≥ H(A,B,C) ≥ H(A,C).
(i) Θ grows with the joint entropy, so Θ(A,C) ≤ angle(a,T) + angle(c,T).
(ii) Along the chains A ⊂ (A,B) ⊂ "T" and C ⊂ (B,C) ⊂ "T": angle(a,T) ≤ angle(a,Jab) + angle(Jab,T), same for c.
(iii) Key step, with x = Jab, y = Jbc: going through the join is no longer than going through the shared part B. In cosines, with A=√x, B=√y, U=√(x−b), V=√(y−b): cos(left) = (AB − UV)/T and cos(right) = (b − UV)/(AB), and (AB − UV)·AB − (b − UV)·T = UV·(UV + T − AB) ≥ 0 because AB ≤ (x+y)/2 ≤ T.
Adding (i)–(iii) gives the triangle inequality.

Why it decides the angle method: every inference used in the Dec 25 closures of the angle type is "angle(A,B) ≤ Σ nested angles along a chain". Since Θ is a metric that agrees with the nested angle on nested pairs, every such sum is ≥ Θ(A,B), and the chain through the join attains Θ. So the best angle bound on any pair is exactly Θ, i.e. Theorem A.

## 2. Numerics

| check | result | script |
|---|---|---|
| triangle inequality for Θ on random 3-variable laws, optimiser over alphabets 2–4 | max violation 2·10⁻⁶ degrees, only at A = B = C (rounding of arccos near 1) | `tri2.py`, `tri3.py`, `tri3-out.txt` |
| the real-number reduction (5 free numbers), 4 M samples | max −0.48° (strict) | `num.py`, `num-out.txt` |
| 4-step chain m ⊂ (m,X) ⊃ X ⊂ (X,Y) ⊃ Y with randomized X, alphabets 2–8 | optimum = join path 77.33°, q ≥ 0.3101 (one apparent 76.0° hit was a NaN artifact, rechecked) | `chain4.py` |
| path m → X → Y with ⟪𝓘X, 𝓘Y⟫ lifted by superadditivity over Y = (c₀, c₁) | optimum = join path, no gain | `mix3.py` |
| is the Θ-floor closed under superadditivity in general? | **no**: A = B₁ with private noise on one value, B₂ independent; the superadditive bound exceeds the Θ-floor by 0.297 bit | `sup.py`, `sup2.py`, `sup2-out.txt` |

## 3. What would still decide q

- Lower side (q = ½): a non-angle argument. Candidates: the four-point CAT(0) inequality on many variables at once (the floor table fails it, the MI table passes), the splitting axiom `centered_subset_closure` applied to 𝓘(c₀,c₁) against 𝓘m (q = ½ ⟺ that splitting plus t = log 2 + q, Lean `q_eq_half_iff`), or a variance/barycenter inequality over the Stab(c₀,c₁)-orbit of 𝓘m. The theorem here says any proof must use one of these.
- Upper side (q < ½): a second entropy cone, target the q ≈ 0.329 mixed table of the second pass.

## Files

- `lean/UnionAngle.lean` (repo copy: `definition/pairing/PairingBound/UnionAngle.lean`), `lean/check-output.txt`. Build: `lake build PairingBound.UnionAngle` in `definition/` (only Mathlib needed). `CheckPairing.lean` lists the new axiom lines.
- `scripts/` (Python 3, numpy, scipy): each runs in under 2 minutes; `tri3.py` reads `tri2.py`, `sup2.py` reads `sup.py`.
