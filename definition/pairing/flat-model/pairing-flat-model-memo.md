# A flat model of the carry pairing

*Dec 25 2026. Thread "Build a flat model of the carry pairing". Continues `research/pairing-mi-clause/` (memo §5.7 and open item 5; PR 35). Labels as there: **(proof)** complete by hand, **(checked)** numerics in this folder, **(interpretation)** a reading, not a theorem.*

Setting (memo §5.7). E is uniform mod bⁿ. The carry family is all shifted digit truncations Z_{k,t} = ⌊(E + t)/b^k⌋, 0 ≤ k < n, t mod b^k. Its mutual-information matrix is

  K((k,t),(l,u)) = (n − max(k,l))·L − b^(−|k−l|)·h(frac((u − t)/b^min(k,l))),  L = log₂ b.

PR 35 proved that every block of nonzero frequency (under t ↦ t + 1) is positive semidefinite, so K is positive semidefinite iff the n × n orbit-average matrix

  C₀[k,l] = (n − max(k,l))·L − b^(−|k−l|)·τ_min(k,l),  τ_k = b^(−k)·Σ_{d<b^k} h(d/b^k)

is. Numerically C₀ was positive at bases 3–100 and had one negative eigenvalue at base 2.

## 0. Bottom line

1. **Theorem. C₀ is positive definite for every n at every base b ≥ 3, odd or even.** So the mutual informations of the whole carry family are the covariance of a Gaussian process (they sit in a Hilbert space) at every prime p ≥ 3, at every depth. **(proof, §1; certificate checked in `c0_proof.py`)**
2. **Theorem. At base 2, C₀ has exactly one negative eigenvalue for every n ≥ 3** (and is singular at n = 2). This upgrades the numerical observation to a proof. **(proof, §2)**
3. **The flat model is explicit (§3).** Above frequency 0, it is a family of independent time-changed Brownian motions in the level k, one per frequency, with clock g_φ(k). At frequency 0, the theorem says exactly this: **the Brownian bridge of the digit chain dominates the "carry process" b^(−k)·W(b^(2k)·τ_k)**, so the bridge splits as carry process + an independent Gaussian remainder. The model reproduces K to 5e-15. **(proof, checked)**
4. **Why 2 fails (§4).** The proof has a scalar invariant: the share of a digit's entropy that its average first carry takes, τ₁/log₂ b. The recursion starts at 1 exactly when this share is ½, and that happens only at b = 2: there τ₁/log₂ 2 = ½ (b=3: 0.386, b=5: 0.292, b=101: 0.108). At 2, the first carry of a half-block shift is the next digit itself (Witt's S₁(x,y) = xy mod 2; with y = 1 it is x), a fresh uniform bit. Every deeper level then pushes the matrix over the edge. At p ≥ 3 a carry never carries more than half a digit on average.
5. **"Adding low digits breaks Hilbert at every prime" is elementary (§5).** With D = E mod b^k, the four variables D, Z_{k,0}, Z_{k,t}, E already have a non-positive Gram matrix at every base (min eigenvalue ≈ −0.23 at b = 3, 5, 7; −0.25 at b = 2). The reason is completion: D is independent of both truncations and completes each to E, so a Hilbert space would force 𝓘(Z) = 𝓘(Z′). That is Sernau's non-cancellation 𝓘(E + D) ∔ 𝓘(D) = 𝓘(E) ∔ 𝓘(D). **(proof, checked)**
6. **For the Definition (§6).** Curvature in the information layer has two sources. One is **completion** (non-cancellation), at every prime. The other is **carries, at 2 only**. At p ≥ 3 the translation part (all top-digit windows of one residue, modulo the low digits) is Euclidean-consistent with "pairing = mutual information". So the pairing clause's "at most" is attained without contradiction on the carry family at every odd prime, and the only intrinsically curved carry geometry is 2-adic. The open smallest flat-triangle case (E mod 8) sits exactly on the 2-adic side. None of this is used by the abc proof, which needs only the one-sided law (PR 35).

## 1. Proof of the theorem for b ≥ 3

**Step 1: Schur complement at the top.** τ₀ = 0, so row 0 of C₀ is (n − l)·L, and C₀[0,0] = nL. Eliminating index 0 leaves, on k, l = 1..n−1,

  S = L·G − B′,  G[k,l] = min(n−k, n−l) − (n−k)(n−l)/n,  B′[k,l] = b^(−|k−l|)·τ_min(k,l).

G is the covariance of a Brownian bridge on [0, n] at the points n − k. C₀ ≻ 0 ⟺ S ≻ 0.

**Step 2: both kernels are Markov, so invert.** G⁻¹ = Δ, the Dirichlet Laplacian (2 on the diagonal, −1 off it). For k ≤ l, B′[k,l] = b^(−k)·b^(−l)·r_k with r_k = b^(2k)·τ_k. So B′ is the covariance of Y_k = b^(−k)·W(r_k) for a Brownian motion W. Since r is strictly increasing (τ_k is a trapezoid sum of the concave h on nested grids, so it increases) and r₁ > 0, B′ ≻ 0. Its inverse is the tridiagonal form Σ_k (y_k − y_{k−1})²/(r_k − r_{k−1}) in y_k = b^k x_k. For positive definite matrices, L·G ≻ B′ ⟺ B′⁻¹ ≻ (L·G)⁻¹ (Löwner order reverses under inversion). Written out, with m = n − 1, x₀ = x_{m+1} = 0, ρ = 1/b and w_k = τ_k − τ_{k−1}/b²:

  **C₀ ≻ 0 ⟺ Q_m(x) = Σ_{k=1}^{m} λ_k·(x_k − ρ·x_{k−1})² − Σ_{k=1}^{m+1} (x_k − x_{k−1})² > 0 for x ≠ 0,  λ_k = L/w_k.**

**Step 3: the pivots satisfy a one-line recursion.** Q_m is tridiagonal. Its LDL pivots are ψ_k + ρ²λ_{k+1} − 1 (k < m) and ψ_m − 1 (last), where

  ψ₁ = λ₁ − 1,  ψ_k = F(λ_k, ψ_{k−1}) := λ_k − 1 − (ρλ_k − 1)²/(ρ²λ_k − 1 + ψ_{k−1}).

The w_k, and so the ψ_k, do not depend on n. So **C₀(n) ≻ 0 for every n ⟺ ψ_k > 1 for every k ≥ 1** (interior pivots are then automatically positive). F is increasing in ψ, and in λ: with s = ρ²λ − 1 + ψ > 0, ∂F/∂λ = (ψ − 1 + ρ)²/s² ≥ 0.

**Step 4: induction with a floor γ ≥ 1.** If ψ₁ ≥ γ and F(λ*, γ) ≥ γ, where λ* ≤ λ_k for every k ≥ 2, then ψ_k ≥ γ for every k, by monotonicity. Two bounds on τ suffice. First, τ_k < τ_∞ = ∫h = 1/(2 ln 2), because the trapezoid rule underestimates a strictly concave function. Second, τ_{k−1} ≥ τ₁ for k ≥ 2.

- *b = 3, 4: γ = 1.* Here F(λ, 1) = 2b − 1 − b²/λ, so the step needs λ* ≥ b²/(2(b − 1)), with λ* = L/(τ_∞ − τ₁/b²). b = 3: ψ₁ = 1.589, λ* = 2.426 ≥ 2.25, F = 1.290. b = 4: ψ₁ = 2.050, λ* = 2.940 ≥ 2.667, F = 1.557.
- *b ≥ 5: γ = μ − 2, μ = L/τ_∞ ≤ λ_k for all k.* Then ψ₁ ≥ μ − 1 ≥ γ ≥ 1 (μ ≥ 3.22 at b = 5). The step needs (1 − μρ)² ≤ μ(1 + ρ²) − 3. At b = 5, 6, 7 this reads 0.127 ≤ 0.348, 0.162 ≤ 0.683, 0.197 ≤ 0.971. For b ≥ 8, μ ≥ 3·2 ln 2 = 4.16, so the right side is ≥ 1 ≥ (1 − μρ)², since 0 ≤ μρ ≤ 2.

So ψ_k ≥ 1 for all k, with strict last pivot, at every b ≥ 3. ∎ The limits: ψ_∞ = 1.428 (b=3), 1.895 (4), 2.276 (5), 8.095 (100). `c0_proof.py` checks the reduction (the signature of C₀ equals the pivot signs at b = 2, 3, 4, 5, 7 and n = 2, 3, 5, 8) and prints every constant above in 30-digit arithmetic.

## 2. Base 2: exactly one negative direction

At b = 2: L = 1, τ₁ = ½, so ψ₁ = 1 exactly. C₀(2) is singular and positive semidefinite, matching the memo. ψ₂ = 3 − 4/λ₂ = 0.8774, so the last pivot at n = 3 is −0.1226 (det C₀(3) = −0.0153). For k ≥ 3, τ₃ − τ_∞/4 ≤ w_k ≤ τ_∞ − τ₂/4, so λ_k ∈ [1.794, 1.916].

- Upper induction: F(1.916, 0.95) = 0.912 ≤ 0.95, so ψ_k ≤ 0.95 < 1 for every k ≥ 2.
- Lower induction: F(1.794, 0.7) = 0.722 ≥ 0.7, so ψ_k ≥ 0.7, and every interior pivot is ≥ 0.7 + 1/(4τ_∞) − 1 = 0.047 > 0.

By Sylvester's law of inertia, C₀(n) has exactly one negative eigenvalue for every n ≥ 3. ψ_k → 0.8286. ∎

## 3. The Gaussian process (flat model of the translation part)

Let φ run over b-adic frequencies in ℚ/ℤ, and put g_φ(k) = −b^k·Σ_{d<b^k} h(d/b^k)·e(−φd). PR 35 showed that g_φ is ≥ 0 and nondecreasing in k for φ ≠ 0. Let W_φ (φ ≠ 0) be independent complex Brownian motions, with W_{−φ} = conj W_φ, and ξ⁰ ~ N(0, C₀) independent of them. Define

  **X_{k,t} = ξ⁰_k + Σ_{φ ≠ 0, b^k·φ ∈ ℤ} e(−φt)·b^(−k)·W_φ(g_φ(k)).**

Then E[X_{k,t} X_{l,u}] = K((k,t),(l,u)) exactly (`flat_model.py`: error ≤ 5e-15 at (b,n) = (3,3), (3,4), (5,2); it reproduces the base-2 matrix too, which is why ξ⁰ cannot exist there).

- *What the pieces are.* The level k runs from fine (k = 0, all of E) to coarse. A frequency φ with denominator b^m appears once the window is at least m digits deep. Along the levels it performs a random walk with independent increments of variance g_φ(k) − g_φ(k−1), rescaled by b^(−k). So the nonzero-frequency part is a **branching-free tree of random walks, one per character of ℤ/b^k**.
- *The zero-frequency part.* Write ξ⁰_0 = √(nL)·N and ξ⁰_k = ((n − k)/n)·ξ⁰_0 + R_k. Then §1 says that, in law, **√L·(Brownian bridge at n − k) = b^(−k)·W(b^(2k)τ_k) + R_k, with R independent of W**. In words: the information of the digit chain (bridge) contains the carry process (an Ornstein–Uhlenbeck-like process clocked by the average carry entropy) as an independent summand. The remainder S = L·G − B′ has eigenvalues 0.039, …, 9.11 at b = 3, n = 8. At b = 2 it has a negative one, −0.032 at n = 4.

## 4. Why the base-2 failure is a carry phenomenon

The induction in §1 starts from ψ₁ = L/τ₁ − 1, and ψ₁ ≥ 1 ⟺ **τ₁ ≤ ½·log₂ b**. The left side is the average over shifts t of the entropy of the carry [d + t ≥ b] out of one uniform digit d. The right side is half the entropy of the digit. The ratio τ₁/log₂ b is ½ at b = 2, then 0.386, 0.328, 0.292, 0.248, 0.205, 0.108 at b = 3, 4, 5, 7, 11, 101. So **2 is the unique base where the first carry is as large as the budget allows**. The deeper levels then cost a little more (ψ₂ = 0.877), and the matrix fails.

Concretely, at p = 2 the carry from adding 1 to a digit x is x itself: the first Witt carry polynomial is S₁(x, y) = (x² + y² − (x + y)²)/2 = −xy ≡ xy mod 2. So a half-block shift is an XOR with the next digit. That is the four-variable superadditivity witness of memo §5.7: the top bits of E + 1 and E + 3 are independent and together give the top two digits. At p ≥ 3 the carry [d + t ≥ p] has entropy h(t/p) < log₂ p and is never independent of the digit window, so no such witness exists. The theorem shows no other witness exists either. **(proof for the statements, interpretation for the Witt reading)**

## 5. The low-digit obstruction

Let D = E mod b^k, Z = Z_{k,0}, Z′ = Z_{k,t} (t ≢ 0). Z′ = Z + carry(D) is uniform and independent of D, and each of (D, Z), (D, Z′) determines E. A Gram realisation with ⟨x_V, x_W⟩ = I(V; W) has ‖x_E − x_D − x_Z‖² = H(E) + H(D) + H(Z) − 2H(D) − 2H(Z) + 0 = 0, so x_E = x_D + x_Z = x_D + x_{Z′}. Then I(Z; Z′) = H(Z), which is false. The Gram matrix is therefore not positive at any base (`flat_model.py`: min eigenvalue −0.233, −0.231, −0.215, −0.255 at b = 3, 5, 7, 2). This is the information-theoretic face of Sernau's non-cancellation 𝓘(E + D) ∔ 𝓘(D) = 𝓘(E) ∔ 𝓘(D) with 𝓘(E + D) ≠ 𝓘(E): a cone in which ∔ does not cancel cannot be a linear space. **(proof, checked)**

## 6. What this means for the Definition's clauses

Clause numbering as in the progress summary (Dec 25, six clauses). **(interpretation, resting on §1–§5)**

- **Layer clause (entropy layer, c ≠ 0).** The layer must be a genuinely curved (CAT(0)) cone, not a Hilbert space. This is forced by *completion* alone, at every prime: any variable together with two different completions to the same uniform variable. Carries add curvature only at 2. So the right wording is "a non-cancellative cone"; positive curvature defects are not needed to describe carries at p ≥ 3.
- **Pairing clause (≤ mutual information).** "At most" stays the right wording (PR 35: the abc proof uses only the one-sided law). There is now a consistency result for equality. On the translation part at a prime p ≥ 3, meaning all shifted top-digit windows of one residue with the low digits quotiented out, s = I is realised by an explicit Gaussian process. That is the flattest possible model, zero curvature. At p = 2 equality on this family forces curvature from depth 3 (mod 8). The smallest open flat-triangle case (top two digits of E and of E + 1, E mod 8) is exactly in this 2-adic regime. So an eventual counterexample to s = I is most likely to be 2-adic, and a proof of s = I at odd p could start from the Gaussian process of §3.
- **Carries clause (Frobenius-lift classes; first carry ↔ entropy mod p).** The quantity that decides flatness is the average first-carry entropy τ₁ against the digit entropy. At p = 2, and only there, the first Witt carry S₁ = xy turns a shift into an XOR, so the carry is a full digit. This is the real-place shadow of the clause's statement that the first carry is a derivation-like class: at 2 the class is "as large as a digit". The precise link to Kontsevich–Leinster entropy mod p is **not** established. The natural test is whether the zero-frequency kernel B′ (clock r_k = p^(2k)τ_k) reduces mod p to the 1½-log of the carry distribution. Its probabilities t/p^k are not p-integral, so this needs a reformulation (e.g. counts instead of probabilities). Left open.
- **Grading/lift clause (cheapest lift along t = ℓ).** The base-2 exception matches the project's other 2-adic exceptions (bijection dead at ℓ = 2, depth 4; det₃ in characteristic 2). In each, 2 is where a Witt carry becomes linear. **(interpretation)**

## 7. Open

1. s = I on the carry family in Sernau's model itself: does his 𝓘 realise the Gaussian process of §3 at odd p (PreservesInner for the translation family)?
2. The 2-adic flat-triangle case: since the MI values are not Euclidean there, test whether they are CAT(0)-embeddable on the full mod-8 carry family (Toyoda six-point tests passed on smaller sets).
3. The mod-p reduction of the clock τ_k (§6, carries clause).
4. Lean: §1 is finite linear algebra plus two inequalities on τ. Formalising needs bounds on trapezoid sums of h, which is doable but was not attempted.

## 8. Files

- `c0_proof.py`, `c0_proof-out.txt`: the reduction check, ψ tables, the proof certificate for b ≥ 3 and the base-2 inductions (mpmath, < 1 s).
- `flat_model.py`, `flat_model-out.txt`: the Gaussian process covariance against K, the remainder S, and the low-digit Gram matrices (numpy, < 1 s).
