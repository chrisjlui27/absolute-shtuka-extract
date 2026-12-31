# Step 7 round 15: the lattice properties of Φ' proved directly (no transfer from the release Φ)

*Dec 31 2026. Lean: `own-abc/OwnAbc/S07R15Lattice/` in /home/user/absolute-shtuka-extract (not committed).
Written incrementally; the status line is the latest.*

**Status (done for this round).** The seven lattice properties of `phiLat` are proved directly from the formula
(`Lattice.lean`, 8,614 lines = round 14 Level0 + Density chain + the round-15 part; compiles with `lake env lean`, 0 errors,
only deprecation warnings in copied code). Every new theorem: 0 release theorems cited under the strict `#r15_direct2`,
0 beyond vocabulary; axioms propext, Classical.choice, Quot.sound only. Audit: `audit-output.txt` in the folder.
Consumers re-measured: `phi_subLeDist_5/7` 1,115 → **991**, `_14` 839 → 839 (unchanged, see flag 2),
`phi_isAdmissibleEqRange` 884 → **500**. `pairEq`/`cofLim`: proved in our formula form, but no size gain (flag 3).

## 1. Plain math (numbered; Lean names; ours in `S07R15Lattice/Lattice.lean`)

Notation as round 8: L = `submonoidEnd_2 Λ M`, generators g_i = gen_f(𝔟) (i = (f, 𝔟), 𝔟 of finite degree),
w_i(z) = w_f(𝔟)(s, z) = 𝔟.weight(toZeroMatrix(down_f s), p^f z)/p^f (`submonoidEndSupportMonomial`),
Φ'(z, x) = inf_i [w_i(z) + |z|·√rd(x, g_i)] (`phiLat`), Φ'_cone = integrated degree of Φ' (`phiCone`).
Two tools from round 8 are used throughout: (a) Φ' is |z|√rd-Lipschitz with no hypothesis (`phiLat_lip`);
(b) given the compatibility `GenCompat` (= `subLeGen`, ours since round 13), Φ'(g_i) = w_i (`phiLat_gen`).
From (a)+(b): **(c) along generators g_n → x, w_n(z) → Φ'(z, x)** [`phi_tendsto_of`; release
`GenCondition_4.tendstoGtAtTop_5`]. Every property of Φ' that holds on generators and is closed under such limits
therefore holds for Φ' — that is the whole method; the release does exactly this for its `choose`, but routes it through
`genCondition_6` (the `choose_spec`), which is why each transferred leaf cost the 845 of `genLeMul`.

**1.0 Bookkeeping (definitions only, 0 hypotheses).** `filt_ext_of` (an L²-filtration is its step function),
`smulStep15_of` ((t•x)_a = x_{a/t}, release `stepBoundInProof`), `const_shift_of` (const c = 0 shifted by c, release
`natAbsEqConst`), `smul_const_of` (t•const c = const(tc)), `intDegOfLat_of` (∫-degree of the one-step filtration 1_S is
χ(S) when χ(⊥)=0, release `stepIocEq`), `w0_of` (level-0 weight = family weight, `matrixIdentity_801`),
`wZero_of`.

**1.1 Zero data, no hypothesis at all** [`latZero_of` ← `latZero_tr` / release `submonoidEnd_2.isConstructibleMemAsIdeal`;
`zeroData_of` ← `zeroData_tr` / `valueEqZero_29`]. The family weight at z = 0 is the limit of the jet sequence
(⟨Z_q 0, 1_S⟩ − ⟨Z_q 0, 1_S⟩)/q ≡ 0, so it is 0 by definition (`famZero_of`, release `isConstructibleMemAsIdeal` /
`valueEqZero_313` went through the q-limit theorem `tendstoGtMatrix_3`); p^f·0 = 0 and |0| = 0, so every McShane term
is 0 and Φ'(0, ·) ≡ 0 (also when there is no generator: the real inf of nothing is 0). Integrating, Φ'_cone(0, ·) ≡ 0.
The release needed `genLeMul` (density + uniqueness) for this; for the explicit formula it is literally 0 = 0.

**1.2 Values at ⊤ and ⊥** [`top_of` ← `top_tr` / `submonoidEndIdentity_2`; `bot_of` ← `bot_tr` / `submonoidEndEqZero`].
⊤ (⊥) is the level-0 generator of the constant family ⊤ (⊥) (`genTop_of`, `genBot_of`: fibres of a constant family,
`ConstFib`, and ⊤/⊥ of L are the constant functions, `TopBotFib`); so Φ'(⊤) = w_0(const ⊤) = (const ⊤).weight(z) =
∫ a dμ_z and Φ'(⊥) = 0 by round 14's `ConstW` (ours there as `constW_of`). Needs the compatibility (b).

**1.3 One-step filtrations** [`latEval_of` ← `latEval_tr` / `submonoidEndIdentity`]: Φ'_cone(z, 1_x) = Φ'(z, x), from
1.0 (`intDegOfLat_of`) and Φ'(⊥) = 0 (1.2).

**1.4 Constants** [`latConst_of` ← `latConst_tr` / `natAbsEqConst` + `natAbsEqAdd_2` + `isConstructibleMemAsIdeal`]:
Φ'(const c, x) = c·val x. On a generator: p^f·const c = const(p^f c), the family weight of const b is b·rk 𝔟
(`famConst_of` = `famShift_of` + `famZero_of`), so w_f(𝔟)(const c) = c·rk 𝔟 = c·val(gen_f 𝔟) (`wConst_of`, `GenVal`).
Both sides are rd-continuous (|val a − val b| ≤ rd(a, b), `val_lip_of`, class fields only), so (c) + density of
generators (`LatDense`) gives it everywhere. **Shift** [`famShift_of` ← release `SaturatedFamily.natAbsEqAdd_2`]: the jet
sequence of z.shift a is m_q(z) + a·rk 𝔟·q (`JetShiftW`, release `matrixIdentity_352`), so the limit shifts by a·rk 𝔟.

**1.5 Monotonicity in the data** [`monoZ_of` ← `monoZ_tr` / `submonoidEnd_2.subBound_11` = `GenCondition_4.monotoneGtAdd`]:
for y ≤ x and z ≤ z' (stepwise), Φ'(z,x) − Φ'(z,y) ≤ Φ'(z',x) − Φ'(z',y).
(i) comparable approximation [`pairLe_of`, release `tendstoBound_24`]: approximate x, y by g_𝔞, g_𝔟 at one level
(`PairDense` = `genBound_4`); replace 𝔟 by 𝔠 = 𝔞 ∧ 𝔟: gen(𝔠) = g_𝔞 ⊓ g_𝔟 (`GenMeet`), 𝔠 ≤ 𝔞 (`MeetLe`), and
rd(y, g_𝔞 ⊓ g_𝔟) = rd(x ⊓ y, g_𝔞 ⊓ g_𝔟) ≤ rd(x, g_𝔞) + rd(y, g_𝔟) (`meet_rd_of`, Birkhoff's quadrilateral, class fields);
(ii) on generators [`wMono_of` ← `famMono_of`, release `subBound_38` ← `SaturatedFamily.subBound_11`]: for 𝔠 ≤ 𝔞 the
increment w(𝔞) − w(𝔠) is monotone in the data — the jet increments are (`JetInc`, release `matrixBound_94`: layer cake
+ modularity of the rank), and dilation by p^f keeps z ≤ z'; take q → ∞ (`FamQLim`);
(iii) pass to the limit with (c).

## 2. Hypotheses left (all explicit; Lean names)

| hypothesis | release leaf | what it is |
|---|---|---|
| `GenCompat` (∀ s z) | `subLeGen` | ours since round 13 (`compat_r13`) |
| `LatDense`, `PairDense` | `genBound_4` | ours since round 14 (`genBound4_of`, density) |
| `FamQLim` | `SaturatedFamily.tendstoGtMatrix_3` | ours since round 13 (`famQLim_r13`) |
| `JetInc` | `SaturatedFamily.matrixBound_94` | jet increments monotone (layer cake + modularity) |
| `JetShiftW` | `SaturatedFamily.matrixIdentity_352` | jets of shifted data (jet rank `mulIdentity_17` + L² shift) |
| `ConstW` | `constEqMatrix_2` at ⊤, ⊥ | ours since round 14 (`constW_of`) |
| `ConstFin`, `ConstFib`, `TopBotFib`, `MeetFin`, `GenMeet`, `MeetLe`, `GenVal`, `ToZeroDet` | `constEqZero`, `constEqS`, `submonoidEndEqTop/Bot`, `degreeOfLeN`, `genIdentity_2`, `infLe…`, `genIdentity_7`, `matrixNeZero_4` | structural (inside the vocabulary); several ours in rounds 12–14 |



**1.6 Pairing / cofinal limit** [`pairEq_of` ← `matrixIdentity_123`; `cofLim_of` ← `tendstoGtMatrix`; with `upDown_of`,
`downUp_of`]. Given the cone-pairing cofinal limit (`ConePairCof`, release `submonoidEnd.tendstoGtMatrix`) and the fibre
limit (`FibLim`, release `tendstoGtMatrix_7`), the pairing identity and the cofinal limit follow by sandwiching the
up/down sequences. Both proofs are 0 cited / 0 beyond, but the two hypotheses carry all the weight (see flag 3).

## 3. Status table (closure = repository theorems in the closure; "beyond" = beyond the 479-theorem vocabulary of Φ')

| piece | before (r8 transfer) | now | Lean (ours, `S07R15Lattice`) | size now (beyond) |
|---|---|---|---|---|
| monoZ | `monoZ_tr` 844 | direct | `monoZ_of` → `monoZ_r15` (`monoZ_r15rel`: r14 density) | 521 (42) / 522 |
| latZero | `latZero_tr` 845 | direct, **no hypothesis** | `latZero_of` → `latZero_r15` | 479 (0) |
| zeroData | `zeroData_tr` 846 | direct, **no hypothesis** | `zeroData_of` → `zeroData_r15` | 479 (0) |
| latEval | `latEval_tr` 853 | direct | `latEval_of` → `latEval_r15` | 556 (77) |
| top | `top_tr` 850 | direct | `top_of` → `top_r15` | 556 (77) |
| bot | `bot_tr` 850 | direct | `bot_of` → `bot_r15` | 556 (77) |
| latConst | `latConst_tr` 853 | direct | `latConst_of` → `latConst_r15` (`latConst_r15rel`) | 562 (83) / 563 |
| (common r8 root `latEq_r13`) | 834 | not used by the seven | — | — |
| jet increments | `SaturatedFamily.subBound_11` 639 | imported hyp | `jetInc_imported` (`JetInc`) | 299 (40) |
| jet shift | `SaturatedFamily.natAbsEqAdd_2` 639 | imported hyp | `jetShiftW_imported` (`JetShiftW`) | 404 (146) |
| zero family weight | `isConstructibleMemAsIdeal` 637 | ours, no hyp | `famZero_of` | 258 (0) |
| pairEq | `matrixIdentity_123` 755 | ours modulo 2 hyps | `pairEq_of` → `pairEq_r15` | 755 (no gain) |
| cofLim | `tendstoGtMatrix` 733 | ours modulo 2 hyps | `cofLim_of` → `cofLim_r15` | 732 |
| ConePairCof | `submonoidEnd.tendstoGtMatrix` 720 | open (hyp) | `conePairCof_imported` | 720 (245) |
| FibLim | `tendstoGtMatrix_7` 428 | open (hyp; jet Gram agent) | `fibLim_imported` | 428 |
| **phi_subLeDist_5** | 1,115 (release 1,152) | seven only: 1,073; full: **991** | `phi_subLeDist_5_r15a` / `phi_subLeDist_5_r15` | 991 |
| **phi_subLeDist_7** | 1,115 (release 1,154) | 1,073 → **991** | `phi_subLeDist_7_r15a` / `_r15` | 991 (512 beyond) |
| **phi_subLeDist_14** | 839 (release 958) | **839** | `phi_subLeDist_14_r15` | 839 |
| **phi_isAdmissibleEqRange** | 884 (~500 announced; release 886) | **500** | `phi_isAdmissibleEqRange_r15` (r14 density) | 500 |

## 4. Corrections / flags

1. **Corrections to round 8.** The seven properties did not need `genLeMul` (density + uniqueness of the release Φ) at
all: latZero and zeroData are definitional for the explicit formula (0 = 0; round 8's "845" was entirely the cost of
reaching the release `choose`). The other five need only compatibility on generators + density + jet facts. The
round-8 claim that the lattice properties "are the expensive part" of the consumers is wrong: after replacing them,
`phi_subLeDist_7` still sits at 991 with 512 beyond vocabulary.
2. **What now dominates the consumers (`#r15_beyond phi_subLeDist_7_r15`, 512 beyond).** Leaves outside vocabulary:
`satSuper_r14` 350 (own part 46), `finUpper_r14` 318 (own 39), `conePairCof` 249 (own 6), `satMixed` 134, `satLeft` 128,
`rescale` 90, `jetShiftW` 78, `constW` 75, `densePairs` 64, `fibLim` 57, `evLip` 51, `jetInc` 37, rest ≤ 31. So the
bulk is the level-0 sandwich (satSuper/finUpper = jet Gram / asymptotic fibre, the other agent's territory) and the
generic cone-pairing limit, **not the lattice properties**. `phi_subLeDist_14` does not use the seven at all (its 839 is
pairEq + rescale + satMixed), hence no movement.
3. **pairEq/cofLim give no gain by themselves**: our proofs are hypothesis-free modulo `ConePairCof` (720) and `FibLim`
(428), which are exactly the content of `matrixIdentity_123`; plugging the release leaves reproduces 755/732. Gain
there needs `ConePairCof` proved (see residue R1).
4. Round 14's density versions plug in cleanly (`pairDense_r14` ← `genBound4_r14`, `evDense_r14`, `densePairs_r14`):
`phi_isAdmissibleEqRange` 884 → 500 is confirmed, and monoZ/latConst with r14 density cost +1 (522/563).

## 5. Ranked residue (smallest sub-lemmas first)

1. **`JetShiftW` (146 beyond)**: m_q(z.shift a) = m_q(z) + a·rk·q. Sub-lemmas: `L2Filtration.matrixIdentity_33`
(conePairing (x.shift c) y = conePairing x y + c·y.firstMoment), `matrixIdentityEq` ((ofLat S).firstMoment = val S),
`natAbsIdentity_11` (jet of a shift = shift of the jet; rfl-level via `stepIdentity_13`), plus `JetRank`
(val of the jet module = q·rk). All short; expected to take `jetShiftW` to ~0 beyond.
2. **`JetInc` (40 beyond)**: from round 13's `jetIntForm_of` + `jetMono13_of` and the pointwise modular inequality
val(S⊓P′) − val(S⊓P) ≤ val(T⊓P′) − val(T⊓P) for S ≤ T, P ≤ P′ (class fields), with `piSubspace` monotone
(`iInf_mono` / `(gc_of _).monotone_u`).
3. **`ConstW` (143 beyond, source of the 77 in top/bot/latEval)**: round 14's `constW_of` reduces it to
`constEqMatrix_2` at ⊤/⊥; next layer is the jet of a constant family (val of a constant jet = q·val S).
4. **`ConePairCof` (245 beyond)**: one layer down via generic `L2Filtration.tendstoGtMatrix_8` +
`submonoidEnd_2.tendstoGt_2`; needs finite-range density and Lipschitz of the pairing on the cone — long.
5. `FibLim`, `satSuper_r14`, `finUpper_r14`: jet Gram / asymptotic fibre — the concurrent agent's territory; not touched.
