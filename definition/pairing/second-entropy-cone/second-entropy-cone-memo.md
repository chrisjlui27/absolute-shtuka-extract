# Second entropy cone for the carry pairing — memo (Dec 25)

Question: the value of s = ⟪𝓘(Z), 𝓘(Z′)⟫ for Z, Z′ = top two binary digits of E and E+1 (E uniform mod 8). Known before: s ∈ [2/3, 1] bit, I(Z;Z′) = 1 bit. Brief: build an explicit second entropy cone where s is computable, or compute Sernau's normalising factor; carry both readings (s = 1 flat, s < 1) until one closes. Units below are bits (L = log 2).

## Verdict

**s is still not decided**, but the question is now smaller and sharper:

1. **Normalising factor cannot decide s.** In Sernau's Gaussian model the factor c = √log2/‖F(coin)‖ multiplies the whole filtration map (x ↦ J.filtration(c•x), OfLogVolume.lean lines 202–229). Pairings scale by c², norms by c², so s/H is independent of c. Computing c gives nothing about s.
2. **No second cone found; seven candidate classes ruled out** (list below). Each fails a specific axiom; the obstacles are XOR non-cancellation and point_add.
3. **New reduction (Lean, compiled): 2q ≤ s ≤ 2 − 2q**, where q is the pairing of a much smaller "MUX pair" (one bit m = MUX(c₁; c₂, c₃) against (c₁, c₂), three fair bits, I = ½ bit). Known q ∈ [0.3101, 0.5]. So a **flat MUX pair (q = ½) forces a flat carry triangle (s = 1)**, and **bottom s = 2/3 forces q ≤ 1/3**.
4. **Correction to the carry-triangle memo (PR 46 thread):** it said the 12 matchings of type {2,1,1} have forced pairing 1.5 ("Sernau's square argument"). That is not established. The exchange (Latin-table) argument gives only t ≥ H + H′ − log|G| = 1; now t ∈ [1.31, 1.5] with t ≥ 1 + q. The consequences that used t = 1.5 are withdrawn (see §4). The incidence-complex failure noted there still stands, via Theorem A (lower bound 1.2 > 1).
5. Both readings survive every finite test we have (linear program over 840 frames, 50 spherical-triangle types, 7,840 four-point Cauchy–Schwarz patterns).

## 1. Normalising factor

GaussianModel builds a rank module of dimension 1 with the action on subspaces of powers; the law of F(x) is never computed. normalizingFactor is a single positive real applied to every point. A global homothety of a CAT(0) cone is an automorphism up to scale, so all angle data (cosines, hence s/‖𝓘Z‖‖𝓘Z′‖) are factor-free. Settled.

## 2. No-go catalogue for a second cone (hand arguments)

| Candidate | Fails |
|---|---|
| von Neumann algebra / orthocomplemented lattice models | force cancellation; XOR triple gives a contradiction |
| L²(Θ) direct integrals over star or tree spaces | XOR orthogonality (centred points on independent variables must be orthogonal) |
| Regular-representation building (Sym-equivariant) | point_add: weights combine by min, not additively |
| Linear (degree-1) model | additive but only AGL-equivariant, not LocalPerm |
| Free gluing of frames Φ ∪_{F(C)} gΦ (Reshetnyak) | gives exactly the bottom s = 2/3 but is not a model (fails point equivariance across gluings) |
| Finite-rank buildings | impossible: an entropy cone has infinitely many mutually orthogonal sites |
| Indicator models (modular lattice, 𝓘 = 1_S) | would force s = 1 (dimension count 2 + 2 − 3), but Sernau's points are Gaussian-shaped, not indicators; no indicator model satisfies the entropy norm |

Weighted products of cones stay cones (convexity of achievable values, earlier memo), so a single second cone with s ≠ Sernau's s would show model dependence. None found.

## 3. The MUX reduction (Lean: `MuxReduction.lean`)

Pairs used (all values have equal pairing in every cone under outcome permutations, LocalPerm):

- q: (m, (c₁,c₂)), m = MUX(c₁; c₂, c₃), I = ½. Bounds [0.3101, 0.5].
- t: {2,1,1} matching pair ((c₁,c₂), (c₁,m)), I = 1.5. Bounds [1.31, 1.5].
- s: carry pair, I = 1. Bounds [2/3, 1].

Steps (each one use of superadditivity ⟪z,x⟫ + ⟪z,y⟫ ≤ ⟪z, x∔y⟫):

- **s ≥ 2q.** 𝓘(Z) = 𝓘(e₂) ∔ 𝓘(e₁⊕e₂) (independent halves, `info_pair`), and both (e₂, Z′) and (e₁⊕e₂, Z′) are MUX pairs.
- **s + 2t ≤ 4.** A frame (three independent fair bits c₀,c₁,c₂ generating E) has matchings (cᵢ,cⱼ) summing to 2𝓘(E) (frame additivity). 48 frames have one matching of carry type against Z′ and two of type {2,1,1}. ⟪𝓘Z′, 2𝓘E⟫ = 2H(Z′) = 4.
- **t ≥ 1 + q.** 𝓘(c₁,m) = 𝓘(c₁) ∔ 𝓘(m), c₁ is a function of the other leg (pairs to H(c₁) = 1), (m, other leg) is a MUX pair.
- Together: **2q ≤ s ≤ 2 − 2q**; q = ½ ⇒ s = 1.
- **Bottom ⇒ q ≤ 1/3.** If 𝓘Z ∔ 𝓘Z′ = (4/3)𝓘E (equivalent to s = 2/3, `carry_bottom_iff`), pair with 𝓘(e₂): 1 + q ≤ (4/3)·1.

Lean status: `definition/pairing/PairingBound/MuxReduction.lean` proves the cone-level steps (`two_mul_le_of_split`, `add_two_mul_le_of_frame`, `le_of_split_mux`, `mux_squeeze`, `carry_flat_of_mux_flat`, `mux_le_of_bottom`) in any `CatZeroCone`, axioms propext, Classical.choice, Quot.sound only (axioms-output.txt). The information-theoretic identifications enter as hypotheses; they are checked exhaustively over all outcome permutations of ZMod 8 by `scripts/witnesses.py` (output in witnesses.out), and follow from `info_pair`, LocalPerm equivariance and `norm_infoComp_sq`. Encoding those identifications as Lean terms on `infoComp` families is the remaining Lean step; it is routine but not done.

## 4. Pair hierarchy and other relations

Open pairs (bits): r = BSC(¼) bit pair [0.10418, 0.1887]; q = MUX [0.3101, 0.5]; t = {2,1,1} [1.31, 1.5]; u = 6-cycle {3,1} pair, I = 1.25, [0.909, 1.25]; s = carry [2/3, 1].

Proved by the same means (hand + LP, no value of t assumed): q ≥ 2r (so s ≥ 4r; r flat would give s ≥ 0.755), s = 1 ⇒ t = 1 + q, q + t ≤ 2, 2s + t ≤ 4, s + t ≤ 3, s + t − q ≤ 2, u ≤ 1 + q/2, u + s ≤ 2 + q, q ≤ (1+r)/2, t + u ≤ 8/3 at the bottom, bottom ⇒ r ≤ 1/6.

Withdrawn (used t = 1.5): u ≥ 1, s ≤ q + ½, q ≥ 1 − √((1−r)/2). Replaced by u ≥ 2t − 2, s ≤ q + 2 − t, q ≥ r.

Exchange/Latin tables (`run_latin.py`): Latin tables exist for {2,1,1} and {2,2} (lower bound H + H′ − log|G|), none for carry, {3,1}, the MUX bit pair or the BSC bit pair.

## 5. Feasibility (`scripts/full5.py`)

All pass LP + link triangles + four-point horizontal Cauchy–Schwarz:

| point (r, q, u, s, t) | reading |
|---|---|
| (0.1887, 0.5, 1.25, 1, 1.5) | everything flat |
| (0.105, 0.32, 0.95, 2/3, 1.32), (0.12, 0.33, 1.0, 2/3, 1.35) | bottom |
| (0.10418, 0.3101, 0.90909, 2/3, 1.3101) | all lower floors |
| (0.12, 0.35, 1.1, 1, 1.35), (0.15, 0.42, 1.2, 1, 1.42) | s = 1 with q < ½ |

So finite tests do not decide s, and s = 1 does not force q = ½.

## 6. What would close it

- Decide q for the MUX pair (8 outcomes, one bit against two bits): q = ½ closes s = 1; q > 1/3 kills the bottom. It is the smallest open pair that controls s from both sides.
- Or a second cone: the obstacle is building a LocalPerm-equivariant, point_add-respecting cone in which XOR triples do not cancel. Every candidate above breaks one of the two.

## Files

- `MuxReduction.lean` (copy of the repo file), `axioms-output.txt`.
- `scripts/`: witnesses.py/.out (identifications), frames.py, lp2.py, link_triangles.py, quad.py, full5.py (+ json/npy data), run_latin.py. numpy + scipy; each under a minute except quad.py.
