import Theorems.Abc
import Lean
open Lean Elab Command

def usedClosure (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      if let some ci := env.find? n then
        for m in ci.getUsedConstantsAsSet.toList do
          unless seen.contains m do todo := m :: todo
  return seen

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `current

/-- members of `cl` that transitively use some target (memoised DFS) -/
partial def dependsOn (env : Environment) (targets : NameSet) (n : Name)
    (memo : Std.HashMap Name Bool) : Bool × Std.HashMap Name Bool :=
  match memo[n]? with
  | some b => (b, memo)
  | none =>
    if targets.contains n then (true, memo.insert n true) else
    match env.find? n with
    | none => (false, memo.insert n false)
    | some ci => Id.run do
      let mut memo := memo.insert n false
      let mut res := false
      for m in ci.getUsedConstantsAsSet.toList do
        let (b, memo') := dependsOn env targets m memo
        memo := memo'
        if b then res := true; break
      -- note: early `false` insert is safe as the constant graph is acyclic
      return (res, memo.insert n res)

def depSet (env : Environment) (cl : NameSet) (targets : List Name) : NameSet := Id.run do
  let t : NameSet := targets.foldl (·.insert ·) {}
  let mut memo : Std.HashMap Name Bool := {}
  let mut out : NameSet := {}
  for n in cl.toList do
    let (b, memo') := dependsOn env t n memo
    memo := memo'
    if b then out := out.insert n
  return out

def typeMentions (env : Environment) (n : Name) (pred : Name → Bool) : Bool :=
  match env.find? n with
  | some ci => ci.type.getUsedConstantsAsSet.toList.any pred
  | none => false

def findSuffix (env : Environment) (cl : NameSet) (s : String) : List Name :=
  cl.toList.filter fun n => n.toString.endsWith s && !n.isInternalDetail

elab "#consume" : command => do
  let env ← getEnv
  let cl := usedClosure env [``Theorems.abc_explicit]
  logInfo m!"closure size {cl.size}"
  let pats := ["GaussianModel.norm_sq_eq", "AdelicModel.dist_truncate_sq_le",
    "AdelicModel.lattice_step_mem_uIcc", "AdelicModel.η_infKer_add_le", "AdelicModel.η_smul",
    "AdelicModel.nonempty", "GaussianModel.filtration_smul", "GaussianModel.filtration_ofCoeffs_add",
    "exists_isTeichmullerAction", "pow_eq_zero_of_add_eq_one", "exists_ringHom_teichmuller",
    "reflection_mem_hom", "translation_div_mem", "measurePairing", "exists_jetDuality",
    "hasseDeriv_moment", "WittJet.hasseDeriv", "hasseDeriv_mul_of_mem_supported",
    "hasseDeriv_mul_pow_char_pow_of_lt", "jet_elimination", "exists_vanishingChain",
    "coneAdd_comm", "exists_distributionModel", "torus_mem_moving", "eventually_hasStandardDigit",
    "norm_info_sq", "norm_one_sq", "EntropyCone.norm_point_sq", "exists_heightScales",
    "liouville_inequality_filtration", "eventually_mem_pointIdeal", "JetDuality.le_relVal",
    "exists_imitatesDifferential", "mul_absLogHeight₁_lt_mul_logRadical_add", "filtration_add_mul_coneAdd",
    "exists_sqrt_entropy_add_sub_le", "WittVector.teichmuller"]
  let mut found : Std.HashMap String (List Name) := {}
  for s in pats do
    let l := findSuffix env cl s
    found := found.insert s l
    logInfo m!"[in closure] {s}: {l}"
  let get (s : String) : List Name := (found[s]?).getD []
  let layerFields := ["GaussianModel.norm_sq_eq", "AdelicModel.dist_truncate_sq_le",
    "exists_isTeichmullerAction", "AdelicModel.η_infKer_add_le", "AdelicModel.nonempty",
    "pow_eq_zero_of_add_eq_one", "WittJet.hasseDeriv", "translation_div_mem", "reflection_mem_hom"]
  let probes := ["exists_isTeichmullerAction", "pow_eq_zero_of_add_eq_one", "exists_distributionModel",
    "translation_div_mem", "exists_jetDuality", "eventually_hasStandardDigit", "exists_heightScales",
    "liouville_inequality_filtration", "eventually_mem_pointIdeal", "jet_elimination",
    "exists_vanishingChain", "exists_imitatesDifferential", "mul_absLogHeight₁_lt_mul_logRadical_add",
    "norm_info_sq", "filtration_add_mul_coneAdd"]
  for f in layerFields do
    let tg := get f
    if tg.isEmpty then continue
    let ds := depSet env cl tg
    let mut line := s!"[uses {f}] {ds.size} closure consts; "
    for pr in probes do
      for n in get pr do
        line := line ++ s!"{n}:{ds.contains n} "
    logInfo line
    -- per top folder counts
    let mut cnt : Std.HashMap String Nat := {}
    for n in ds.toList do
      let m := (moduleOf env n).toString
      let key := ".".intercalate ((m.splitOn ".").take 3)
      cnt := cnt.insert key (cnt.getD key 0 + 1)
    let arr := cnt.toList.toArray.qsort (fun a b => a.1 < b.1)
    logInfo m!"   by folder: {arr.toList}"
  -- frontier: depend on the model's existence, statement free of model types
  let modelTy (n : Name) : Bool :=
    let s := n.toString
    s.startsWith "GaussianModel" || s.startsWith "AdelicModel" || s.startsWith "RankModule" ||
    s.startsWith "ValuedModule" || s.startsWith "RealFiltration" || s.startsWith "ModP." ||
    s.startsWith "Gaussian." || s.startsWith "LocalComparison" || s.startsWith "FiltrationCone" ||
    s.startsWith "CatZero" || s.startsWith "PartitionProfile" || s.startsWith "WittVanishing.HeightScales" ||
    s.startsWith "WittVanishing.JetScales"
  let ex := depSet env cl (get "AdelicModel.nonempty")
  let rec isFree (n : Name) (fuel : Nat) : Bool := !typeMentions env n modelTy
  let front := ex.toList.filter fun n =>
    !n.isInternalDetail && (match env.find? n with | some (.thmInfo _) => true | _ => false) &&
    isFree n 0
  logInfo m!"[frontier] {front.length} theorems use AdelicModel.nonempty with no model type in the statement (direct mention only)"
  let fr := front.map fun n => s!"{moduleOf env n} :: {n}"
  logInfo m!"{(fr.toArray.qsort (· < ·)).toList}"

#consume
