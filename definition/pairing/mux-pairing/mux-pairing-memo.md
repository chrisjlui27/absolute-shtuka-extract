# The MUX pair's pairing q — memo (Dec 25)

Question (from the second-entropy-cone thread, PR 53): pin down q = ⟪𝓘(m), 𝓘(c₀, c₁)⟫, where c₀ c₁ c₂ are three fair bits and m = MUX(c₀; c₁, c₂) (c₁ if c₀ = 0, else c₂). Mutual information ½ bit; known q ∈ [0.3101, 0.5] bit. PR 53 showed 2q ≤ s ≤ 2 − 2q for the carry pairing s, so q = ½ would give a flat carry triangle (s = 1) and the bottom s = 2/3 needs q ≤ 1/3. Also asked: prove in Lean the information facts PR 53 took as hypotheses. Units are bits unless Lean (nats, L = log 2).

## Verdict

1. **Lean: done.** The squeeze is now a theorem of every entropy cone, with no hypotheses: `MuxIdentities.mux_squeeze : 2q ≤ s ∧ s ≤ 2 log 2 − 2q`, plus `carry_flat_of_mux_flat` (q = ½ log 2 ⇒ s = log 2), `q_le_of_bottom` (s = ⅔ log 2 ⇒ q ≤ ⅓ log 2), `log_two_add_q_le_tee` (t ≥ log 2 + q), `s_add_two_mul_tee_le` (s + 2t ≤ 4 log 2), `q_le_half`. Compiled against Sernau @6b1a33c, axioms propext, Classical.choice, Quot.sound only.
2. **q is still not decided.** No route reaches it from either side. Every route the brief listed fails at a specific, now identified point (§2). The lower bound 0.3101 is the best that metric arguments give on the 8-outcome space (computed, §2.1); the upper bound ½ is Theorem B.
3. **Why no lower bound beyond 0.3101 can come from decompositions, at any number of copies.** The MUX pair has maximal correlation 1/√2 < 1, so by Witsenhausen's theorem m^n and (c₀,c₁)^n share no common bits, even approximately. A superadditivity lower bound needs exactly such shared bits. So any proof of q = ½ must be metric (a short path in the cone), not combinatorial, and must use something beyond the 8-outcome angle closure.
4. Both readings stay open: s = 1 needs q = ½; s < 1 is consistent with q anywhere in [0.3101, 0.5].

## 1. What is compiled (`definition/pairing/PairingBound/MuxIdentities.lean`)

Variables live on E uniform mod 8 (families on `ZMod 8`, `infoComp`). New general lemmas, usable for any pair of maps on a finite set:

| lemma | statement |
|---|---|
| `infoComp_congr` | two maps with the same fibres have the same information family |
| `pairing_eq_of_perm` | an outcome permutation carrying the fibres of (κ, κ′) to those of (l, l′) keeps the pairing (this is the LocalPerm step PR 53 assumed) |
| `infoComp_pair_of_balanced` | if (u, v) is balanced (independent uniform), 𝓘(u, v) = 𝓘(u) ∔ 𝓘(v) |
| `inner_eq_zero_of_balanced` | then ⟪𝓘(u), 𝓘(v)⟫ = 0 |
| `pairing_of_factorsThrough` | if κ′ is a function of κ, the pairing is H(κ′) |

The identifications of PR 53, each now a theorem:

| PR 53 hypothesis | Lean |
|---|---|
| 𝓘(Z) = 𝓘(e₂) ∔ 𝓘(e₁ ⊕ e₂) | `x_split` |
| (Z′, e₂) and (Z′, e₁ ⊕ e₂) are MUX pairs | `pairing_z_b2`, `pairing_z_xr` (explicit permutations) |
| frame: three matchings add to 2𝓘(E) | `frame_sum` (regrouping ∔ by splitting, since ∔ is not associative) |
| one matching is a carry pair, two are {2,1,1} pairs | `pairing_z_m01`, `pairing_z_m12`, `pairing_z_m02` |
| 𝓘(c₀, m) = 𝓘(c₀) ∔ 𝓘(m), ⟪𝓘(c₀,c₁), 𝓘(c₀)⟫ = log 2 | `selMux_split`, `pairing_sel_c0` |
| ⟪𝓘(Z′), 𝓘(E)⟫ = 2 log 2 | `inner_z_one` |
| H(m), H(c₀,c₁), H(m,c₀,c₁) = 1, 2, 2.5 bits | `entropy_mux`, `entropy_sel`, `entropy_mux_sel` |

The permutations come from `scripts/perms.py`; Lean checks each fibre condition by `decide`. Build: `lake build PairingBound CheckPairing` (18,346 jobs, a few minutes after `lake exe cache get`); axiom report in `check-output.txt`.

## 2. Routes to q, and where each stops

### 2.1 Metric (angles), the only source of lower bounds
Alexandrov angles at the apex of the cone satisfy the triangle inequality, and nested pairs have exact angles (cos = √(H(A)/H(B))). Theorem A is the two-step path m → (m, c₀, c₁) → (c₀, c₁). I ran the full closure over all 4,140 partitions of the 8 outcomes: shortest angle paths through nested pairs, alternated with superadditivity over all 4,235 independent splits, to a fixpoint (`angles.py`, `angles2.py`). **Result: q ≥ 0.31010, exactly Theorem A.** No path through any other variable on the 8 outcomes does better.

### 2.2 Symmetry of the MUX
The stabiliser of (c₀, c₁) contains the flip of c₂ on {c₀ = 1}; it carries 𝓘(m) to 𝓘(m ⊕ c₀), another MUX bit. Since (m, m ⊕ c₀) and (m, c₀) generate the same variable, 𝓘(m) ∔ 𝓘(m ⊕ c₀) = 𝓘(c₀, m), which gives t ≥ 2q, weaker than the compiled t ≥ 1 + q. The (c₀,c₁) side gives q ≥ 2r (r = BSC(¼) pair). Symmetries only identify pairs; they cannot produce the reverse of superadditivity.

### 2.3 Exchange / absorption (Latin tables)
Sernau's exchange inequality gives s ≥ H + H′ − log|Γ| from a table bijective in both arguments. On the 8 outcomes it gives 0 (log|Γ| = 3 = H + H′). On n-copy type classes, where the bound would tend to ½, I searched small classes (`muxlatin.py`): tables exist only when one leg determines the outcome (nested, already flat); for the two non-nested classes tested ({A,B,C,D}, |Γ| = 24, and {A,C,D}, |Γ| = 6) there is none. Unlike the carry's 8-cycle, the MUX graph does have 4-cycles, so the old "no 4-cycle" obstruction does not apply; but the search finds no table anyway.

### 2.4 Tensor powers and typicality (the coding-lemma route)
PR 40's coding lemma turned typicality into the upper bound s ≤ I. The mirror argument for a lower bound would split 𝓘(m^n) into an independent sum whose first part is a function of (c₀,c₁)^n. That part is a common function of both sides up to o(n) entropy. The maximal correlation of the MUX pair is 1/√2 (E[f(m) | Y] keeps half the variance), so by Witsenhausen no such part exists with positive rate. Typicality can only feed Theorem A, whose ratio is the same at every n.

### 2.5 Family calculus
Sernau's calculus evaluates pairings on group-quotient pairs, where I equals the Gács–Körner common information. The MUX pair has GK = 0 and I = ½, so it is outside the calculus, as the carry pair is.

### 2.6 Sernau's model
The model's law is never computed (`OfLogVolume`: the log volume comes from an existence argument, and the normalising factor is uncomputed). The opposite-point criterion is the same as the one found for the carry on Dec 24: the axioms force ⟪𝓘(m), 𝓘⁻(c₀,c₁)⟫ ≤ −½ (hand proof: pair 𝓘⁻ with 𝓘(m) ∔ 𝓘(W), W = (c₀, c₁ if c₀ = 1), which is independent of m), so q = ½ follows if (c₀, c₁) splits 𝓘(m); nothing in the axioms gives that splitting for a point not on (c₀, c₁).

## 3. What would close it

- A metric argument using variables outside the 8 outcomes (fresh sites, far translates, the projection P_(c₀,c₁) 𝓘(m)) that beats the 8-outcome angle closure. The next computable test is the angle closure over 2 copies with a restricted variable family.
- Or a second cone where q < ½ (model dependence). Seven classes already failed (PR 53).

## Files

- `MuxIdentities.lean` (copy of the repo file), `check-output.txt` (axiom report of the whole PairingBound library).
- `scripts/`: `perms.py` (+ `perms_base.py`; permutations used in Lean), `angles.py`, `angles2.py` (angle closure, ~20 s), `muxlatin.py` + `latin.py` (table search, ~1 min), with `-out.txt` files. Python 3 + numpy.
