import Lean
open Lean Meta Elab Command

/-- Transitive constant closure of `root` (types and values), with a parent map for paths. -/
def closureOf (env : Environment) (root : Name) : Std.HashMap Name Name := Id.run do
  let mut parent : Std.HashMap Name Name := {}
  parent := parent.insert root root
  let mut stack := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    match env.find? n with
    | none => pure ()
    | some ci =>
      let v : Option Expr := match ci with
        | .thmInfo t => some t.value
        | .defnInfo d => some d.value
        | .opaqueInfo o => some o.value
        | _ => none
      let extra : Array Name := match ci with
        | .inductInfo i => i.ctors.toArray
        | .ctorInfo c => #[c.induct]
        | .recInfo r => r.all.toArray
        | _ => #[]
      let used := ci.type.getUsedConstants ++ (v.map (·.getUsedConstants)).getD #[] ++ extra
      for m in used do
        if !parent.contains m then
          parent := parent.insert m n
          stack := stack.push m
  return parent

def pathTo (parent : Std.HashMap Name Name) (n : Name) : List Name := Id.run do
  let mut out := [n]
  let mut cur := n
  for _ in [0:400] do
    match parent.get? cur with
    | some p => if p == cur then break else out := p :: out; cur := p
    | none => break
  return out

def modOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `_current

elab "#depreport " root:ident file:str targets:str* : command => do
  let env ← getEnv
  let root := root.getId
  let parent := closureOf env root
  let mut lines : Array String := #[s!"root {root}: closure {parent.size} constants"]
  -- modules touched at declaration level
  let mut mods : Std.HashSet Name := {}
  for (n, _) in parent.toList do
    mods := mods.insert (modOf env n)
  let modList := mods.toList.map toString |>.toArray.qsort (· < ·)
  lines := lines.push s!"modules touched at decl level: {modList.size}"
  for t in targets do
    let s := t.getString
    let hits := parent.toList.filter (fun (n, _) => (toString n).endsWith s || (toString n).endsWith ("." ++ s))
    lines := lines.push s!"--- target {s}: {hits.length} hit(s)"
    for (n, _) in hits.take 3 do
      let p := pathTo parent n
      lines := lines.push s!"  {n} [{modOf env n}] path length {p.length}"
      for q in p do
        lines := lines.push s!"     {q}   [{modOf env q}]"
  IO.FS.writeFile file.getString (String.intercalate "\n" lines.toList ++ "\n")
  IO.FS.writeFile (file.getString ++ ".modules") (String.intercalate "\n" modList.toList ++ "\n")
  IO.FS.writeFile (file.getString ++ ".consts") (String.intercalate "\n" (parent.toList.map (fun (n,_) => s!"{n}\t{modOf env n}")) ++ "\n")
  logInfo m!"{lines.size} lines written"
