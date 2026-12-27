import OwnAbc.Audit
import P.AbcPolynomialMethod.MultiPrimeLifting.MaxConditionCardConditionCondition

/-!
# Step 7, part C (iii): the exceptional-prime calculus (Markov over primes, union bound, pigeonhole, divisors)

Human proof §7.1 (Lemmas 7.1.2, 7.1.3) and the pigeonhole of 7.3.1. In the release these are seven of the sixteen
components of `ExplicitBounds.maxConditionCardCondition`, which `zModMembership_8` (the choice of `p`) destructures.
The vocabulary: for the window prime set `W = S.idealNeZero`, `S.PrimesCardCondition_2 m q` says
"`q P` holds for every `P ∈ W` outside an exceptional set `B` with `|B| ≤ m`".

All proofs below are ours (Mathlib only, plus the release's definitions).

1. `mono` (`PrimesCondition_5`): enlarge `m`, weaken `q`: keep `B`.
2. `and2` (`PrimesCondition_7`): exceptional sets add: `B ∪ B'`, `|B ∪ B'| ≤ |B| + |B'|`.
3. `andFin` (`PrimesCardCondition_9`): a finite family: `⋃ B_i`, `|⋃ B_i| ≤ Σ |B_i| ≤ |s| m`.
4. `pigeon` (`PrimesCardCondition_8`): if `m < |W|` then `W ⊄ B`, so some `P ∈ W \ B` satisfies `q`.
5. `all` (`PrimesCondition_6`): `B = ∅`.
6. `markov` (`PrimesLogCondition_10`, Lemma 7.1.2): `B = {P ∈ W : f P > ε}`; then
   `|B| · ε/2 ≤ Σ_{P∈B} f P log P ≤ T` because `log P ≥ log 2 > 1/2`, so `|B| ≤ 2T/ε`.
7. `divisors` (`ExpIsUnitCondition_2`, Lemma 7.1.3): `B = {P ∈ W : P ∣ u}`; distinct primes dividing `u` have
   product `≤ |u| ≤ e^T`, each is `≥ 2`, so `2^|B| ≤ e^T`, `|B| ≤ T / log 2 ≤ 2T`; outside `B`, `u` is prime to
   `P`, hence a unit mod `P^n`.
-/

open ArithmeticProofFramework ExplicitBounds

namespace OwnAbc.S07Degree.PrimeSets

theorem mono : PrimesCondition_5 := by
  intro A d n S m m' q q' h hm hq
  obtain ⟨B, hB, hBq⟩ := h
  exact ⟨B, le_trans hB hm, fun P hP hPB => hq P hP (hBq P hP hPB)⟩

theorem and2 : PrimesCondition_7 := by
  intro A d n S m m' q q' h h'
  obtain ⟨B, hB, hBq⟩ := h
  obtain ⟨B', hB', hBq'⟩ := h'
  refine ⟨B ∪ B', ?_, fun P hP hPB => ⟨hBq P hP fun h => hPB (Finset.mem_union_left _ h),
    hBq' P hP fun h => hPB (Finset.mem_union_right _ h)⟩⟩
  have : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le B B'
  linarith

theorem andFin : PrimesCardCondition_9 := by
  intro A d n S ι s m r h
  classical
  choose! B hB hBr using h
  refine ⟨s.biUnion B, ?_, fun P hP hPB i hi => hBr i hi P hP fun h => hPB (Finset.mem_biUnion.2 ⟨i, hi, h⟩)⟩
  have h1 : ((s.biUnion B).card : ℝ) ≤ ∑ i ∈ s, ((B i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
  have h2 : ∑ i ∈ s, ((B i).card : ℝ) ≤ ∑ _i ∈ s, m := Finset.sum_le_sum hB
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  linarith

theorem pigeon : PrimesCardCondition_8 := by
  intro A d n S m q h hm
  obtain ⟨B, hB, hBq⟩ := h
  have hlt : B.card < S.idealNeZero.card := by
    have : (B.card : ℝ) < S.idealNeZero.card := lt_of_le_of_lt hB hm
    exact_mod_cast this
  obtain ⟨P, hP, hPB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨P, hP, hBq P hP hPB⟩

theorem all : PrimesCondition_6 := by
  intro A d n S q h
  exact ⟨∅, by simp, fun P hP _ => h P hP⟩

/-- `log P > 1/2` for every prime. -/
theorem half_lt_log (P : Nat.Primes) : (1 / 2 : ℝ) < Real.log (P : ℕ) := by
  have h2 : (2 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.two_le
  have hl : Real.log 2 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_le_log (by norm_num) h2
  have := Real.log_two_gt_d9
  linarith

theorem markov : PrimesLogCondition_10 := by
  intro A d n S f T ε hf hε hT
  classical
  set B := S.idealNeZero.filter fun P => ε < f P
  refine ⟨B, ?_, fun P hP hPB => ?_⟩
  · have hsum : ∑ P ∈ B, f P * Real.log (P : ℕ) ≤ T := hT B
    have hlow : ∑ P ∈ B, ε / 2 ≤ ∑ P ∈ B, f P * Real.log (P : ℕ) := by
      refine Finset.sum_le_sum fun P hP => ?_
      have hfP : ε < f P := (Finset.mem_filter.1 hP).2
      have hl := half_lt_log P
      nlinarith
    rw [Finset.sum_const, nsmul_eq_mul] at hlow
    rw [le_div_iff₀ hε]
    linarith
  · by_contra hc
    exact hPB (Finset.mem_filter.2 ⟨hP, lt_of_not_ge hc⟩)

/-- `2^(number of distinct prime factors of N) ≤ N` for `N ≠ 0`. -/
theorem two_pow_card_primeFactors_le {N : ℕ} (hN : N ≠ 0) : 2 ^ N.primeFactors.card ≤ N := by
  have h1 : 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  exact le_trans h1 (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd N))

theorem divisors : ExpIsUnitCondition_2 := by
  intro A d n S u T hu hT
  classical
  set B := S.idealNeZero.filter fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ u
  refine ⟨B, ?_, fun P hP hPB => ?_⟩
  · -- `|B| ≤ ω(|u|)` and `2^ω(|u|) ≤ |u| ≤ e^T`.
    have hN : u.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hu
    have hBω : B.card ≤ u.natAbs.primeFactors.card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) (fun P hP => ?_) ?_
      · have hd := (Finset.mem_filter.1 hP).2
        exact Nat.mem_primeFactors.2 ⟨P.2, Int.natCast_dvd.1 hd, hN⟩
      · intro P _ P' _ h
        exact Subtype.ext h
    have hpow : (2 : ℝ) ^ B.card ≤ |(u : ℝ)| := by
      have h1 : 2 ^ B.card ≤ u.natAbs := le_trans (Nat.pow_le_pow_right (by norm_num) hBω)
        (two_pow_card_primeFactors_le hN)
      have h2 : ((2 ^ B.card : ℕ) : ℝ) ≤ (u.natAbs : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_natAbs] at h2
      push_cast at h2
      simpa [Int.cast_abs] using h2
    have hlog : (B.card : ℝ) * Real.log 2 ≤ T := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ B.card := by positivity
      have := Real.log_le_log hpos (le_trans hpow hT)
      rw [Real.log_pow, Real.log_exp] at this
      exact this
    have hl2 := Real.log_two_gt_d9
    have hc0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
    nlinarith
  · have hnd : ¬ ((P : ℕ) : ℤ) ∣ u := fun h => hPB (Finset.mem_filter.2 ⟨hP, h⟩)
    refine ⟨hnd, ?_⟩
    have hpr : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp P.2
    have hcop : IsCoprime ((P : ℕ) : ℤ) u := (Irreducible.coprime_iff_not_dvd hpr.irreducible).2 hnd
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    push_cast
    exact hcop.pow_left

end OwnAbc.S07Degree.PrimeSets
/-! ## Check (counts only; `#audit_ours` lists names) -/

open Lean Meta Elab Command in
/-- Number of repository theorems in the closure (same filter as `#audit_ours`). -/
def OwnAbc.S07Degree.repoThms (env : Environment) (c : Name) : NameSet := Id.run do
  let cl := OwnAbc.Audit.closure env c
  let mut out : NameSet := {}
  for n in cl do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless OwnAbc.Audit.isRepoModule mod do continue
    if let some (.thmInfo _) := env.find? n then
      -- projections of Prop-valued structures are field accessors (vocabulary), not proofs
      unless n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
          env.isProjectionFn n do
        out := out.insert n
  return out

open Lean Meta Elab Command in
elab "#audit_count " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let s := OwnAbc.S07Degree.repoThms env c
    logInfo m!"{c}: {s.size} repository theorems"

open Lean Meta Elab Command in
/-- Repository theorems reachable from the *statement* of `c` alone (its type's constants): the vocabulary. -/
def OwnAbc.S07Degree.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  let mut seen : NameSet := {}
  let mut stack : Array Name := ci.type.getUsedConstants
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for d in ci.type.getUsedConstants do
        unless seen.contains d do stack := stack.push d
      if let some v := ci.value? (allowOpaque := true) then
        for d in v.getUsedConstants do
          unless seen.contains d do stack := stack.push d
      -- a structure in the statement brings its fields' types: push the constructors
      if let .inductInfo iv := ci then
        for d in iv.ctors do
          unless seen.contains d do stack := stack.push d
  let mut out : NameSet := {}
  for n in seen do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless OwnAbc.Audit.isRepoModule mod do continue
    if let some (.thmInfo _) := env.find? n then
      -- projections of Prop-valued structures are field accessors (vocabulary), not proofs
      unless n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
          env.isProjectionFn n do
        out := out.insert n
  return out

open Lean Meta Elab Command in
/-- `#audit_proof c`: repository theorems in the closure of `c` that its statement's vocabulary does not already
reach. "Ours" in the strict sense of the brief, corrected for release definitions whose bodies use theorems. -/
elab "#audit_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07Degree.repoThms env c
    let sb := OwnAbc.S07Degree.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 60}"

open Lean Meta Elab Command in
/-- Which projections of a structure occur in the closure of `c`. -/
elab "#fields_read " c:ident s:ident : command => do
  let env ← getEnv
  let cc ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  let sn ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo s
  let cl := OwnAbc.Audit.closure env cc
  let some info := getStructureInfo? env sn | throwError "not a structure"
  let mut out : Array String := #[]
  for f in info.fieldNames do
    let pn := sn ++ f
    out := out.push s!"{f}: {if cl.contains pn then "READ" else "-"}"
  let rec_ := cl.contains (sn ++ `rec) || cl.contains (sn ++ `casesOn)
  logInfo m!"{cc} / {sn}: {", ".intercalate out.toList}; rec/casesOn in closure: {rec_}"


#audit_ours OwnAbc.S07Degree.PrimeSets.mono
#audit_ours OwnAbc.S07Degree.PrimeSets.and2
#audit_ours OwnAbc.S07Degree.PrimeSets.andFin
#audit_ours OwnAbc.S07Degree.PrimeSets.pigeon
#audit_ours OwnAbc.S07Degree.PrimeSets.all
#audit_ours OwnAbc.S07Degree.PrimeSets.markov
#audit_ours OwnAbc.S07Degree.PrimeSets.divisors
#audit_proof OwnAbc.S07Degree.PrimeSets.markov OwnAbc.S07Degree.PrimeSets.divisors
#audit_proof ExplicitBounds.filterNotLt ExplicitBounds.filterPrimes_4 ExplicitBounds.maxConditionCardCondition
#print axioms OwnAbc.S07Degree.PrimeSets.markov
#print axioms OwnAbc.S07Degree.PrimeSets.divisors
