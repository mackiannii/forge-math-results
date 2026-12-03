module

public import Lean

@[expose] public section

open Lean

/-!
Cross-environment Challenge vs. Solution comparator & transitive axiom audit.

Usage:
  lean --run scripts/check_comparator.lean <path/to/comparator.json>

Loads `challenge_module` and `solution_module` into two completely separate Lean
environments, verifies that every theorem listed in `theorem_names` exists in both
environments with structurally identical universe parameters and types (and that every
local constant referenced by the statement has matching type and value in both
environments), and verifies that the transitive axiom set of every target theorem in
`solution_module` is a subset of `permitted_axioms` with zero `sorryAx`.
-/

structure ComparatorConfig where
  challenge_module : String
  solution_module : String
  theorem_names : List String
  permitted_axioms : List String
  deriving FromJson

def parseName (s : String) : Name :=
  s.splitOn "." |>.foldl (fun acc part => Name.str acc part) Name.anonymous

partial def collectConstants (e : Expr) (acc : NameSet := {}) : NameSet :=
  match e with
  | .const n _ => acc.insert n
  | .app f a => collectConstants a (collectConstants f acc)
  | .lam _ t b _ => collectConstants b (collectConstants t acc)
  | .forallE _ t b _ => collectConstants b (collectConstants t acc)
  | .letE _ t v b _ => collectConstants b (collectConstants v (collectConstants t acc))
  | .mdata _ b => collectConstants b acc
  | .proj _ _ b => collectConstants b acc
  | _ => acc

partial def collectTransitiveAxioms (env : Environment) (roots : List Name) : NameSet :=
  Id.run do
    let mut visited : NameSet := {}
    let mut axioms : NameSet := {}
    let mut stack : List Name := roots
    while !stack.isEmpty do
      let n :: rest := stack | break
      stack := rest
      if visited.contains n then
        continue
      visited := visited.insert n
      match env.find? n with
      | none => pure ()
      | some ci =>
        match ci with
        | .axiomInfo _ => axioms := axioms.insert n
        | .thmInfo val =>
          let deps := collectConstants val.value (collectConstants val.type)
          for d in deps.toList do
            if !visited.contains d then stack := d :: stack
        | .defnInfo val =>
          let deps := collectConstants val.value (collectConstants val.type)
          for d in deps.toList do
            if !visited.contains d then stack := d :: stack
        | .opaqueInfo val =>
          let deps := collectConstants val.value (collectConstants val.type)
          for d in deps.toList do
            if !visited.contains d then stack := d :: stack
        | .recInfo val =>
          let deps := collectConstants val.type
          for d in deps.toList do
            if !visited.contains d then stack := d :: stack
        | .inductInfo val =>
          let deps := collectConstants val.type
          for d in deps.toList do
            if !visited.contains d then stack := d :: stack
        | .ctorInfo val =>
          let deps := collectConstants val.type
          for d in deps.toList do
            if !visited.contains d then stack := d :: stack
        | .quotInfo val =>
          let deps := collectConstants val.type
          for d in deps.toList do
            if !visited.contains d then stack := d :: stack
    return axioms

partial def checkLocalDefsMatch (envC envS : Environment) (modCIdx : ModuleIdx)
    (roots : List Name) : Except String Unit := do
  let mut visited : NameSet := {}
  let mut stack : List Name := roots
  while !stack.isEmpty do
    let n :: rest := stack | break
    stack := rest
    if visited.contains n then
      continue
    visited := visited.insert n
    match envC.getModuleIdxFor? n with
    | some idx =>
      if idx == modCIdx then
        let some ciC := envC.find? n
          | throw s!"Missing constant `{n}` in Challenge environment"
        let some ciS := envS.find? n
          | throw s!"Definition `{n}` from Challenge is missing in Solution environment"
        if ciC.levelParams != ciS.levelParams then
          throw s!"Universe parameter mismatch for `{n}`"
        if ciC.type != ciS.type then
          throw s!"Type mismatch for local definition `{n}` between Challenge and Solution"
        match ciC, ciS with
        | .defnInfo dC, .defnInfo dS =>
          if dC.value != dS.value then
            throw s!"Value mismatch for local definition `{n}` between Challenge and Solution"
          let deps := collectConstants dC.value (collectConstants dC.type)
          for d in deps.toList do
            if !visited.contains d then stack := d :: stack
        | _, _ =>
          let deps := collectConstants ciC.type
          for d in deps.toList do
            if !visited.contains d then stack := d :: stack
    | none => pure ()

def main (args : List String) : IO UInt32 := do
  let [cfgPath] := args
    | IO.eprintln "Usage: lean --run check_comparator.lean <comparator.json>"
      return (2 : UInt32)
  let raw ← IO.FS.readFile cfgPath
  let j ← match Json.parse raw with
    | .ok v => pure v
    | .error e => IO.eprintln s!"JSON parse error: {e}"; return (2 : UInt32)
  let cfg : ComparatorConfig ← match (fromJson? j : Except String ComparatorConfig) with
    | .ok c => pure c
    | .error e => IO.eprintln s!"Config decode error: {e}"; return (2 : UInt32)

  initSearchPath (← findSysroot)
  let modC := parseName cfg.challenge_module
  let modS := parseName cfg.solution_module
  let envC ← importModules #[{ module := modC }] {}
  let envS ← importModules #[{ module := modS }] {}

  let some modCIdx := envC.getModuleIdx? modC
    | IO.eprintln s!"Could not locate module index for {cfg.challenge_module}"
      return (1 : UInt32)
  let permitted : NameSet := cfg.permitted_axioms.foldl (fun s a => s.insert (parseName a)) {}

  for thmStr in cfg.theorem_names do
    let thm := parseName thmStr
    let some ciC := envC.find? thm
      | IO.eprintln s!"FAIL: theorem `{thmStr}` not found in {cfg.challenge_module}"
        return (1 : UInt32)
    let some ciS := envS.find? thm
      | IO.eprintln s!"FAIL: theorem `{thmStr}` not found in {cfg.solution_module}"
        return (1 : UInt32)
    if ciC.levelParams != ciS.levelParams then
      IO.eprintln s!"FAIL: level parameter mismatch on `{thmStr}`"
      return (1 : UInt32)
    if ciC.type != ciS.type then
      IO.eprintln s!"FAIL: exact statement type mismatch on `{thmStr}` between {cfg.challenge_module} and {cfg.solution_module}"
      return (1 : UInt32)
    -- Verify every Challenge-local definition referenced in the statement matches identically in Solution
    let stmtDeps := (collectConstants ciC.type).toList
    match checkLocalDefsMatch envC envS modCIdx stmtDeps with
    | .error e =>
      IO.eprintln s!"FAIL: {e}"
      return (1 : UInt32)
    | .ok () => pure ()

    -- Ensure Solution actually provides a theorem/definition (not an axiom!)
    match ciS with
    | .axiomInfo _ =>
      IO.eprintln s!"FAIL: `{thmStr}` in {cfg.solution_module} is declared as an axiom!"
      return (1 : UInt32)
    | _ => pure ()

    -- Audit transitive axioms of Solution theorem
    let axs := collectTransitiveAxioms envS [thm]
    let axList := axs.toList.map toString
    let illegal := axs.toList.filter (fun a => !permitted.contains a)
    if !illegal.isEmpty then
      IO.eprintln s!"FAIL: `{thmStr}` uses disallowed axioms: {illegal.map toString}"
      return (1 : UInt32)
    IO.println s!"OK: {thmStr} | statement_match=EXACT | axioms={axList}"

  IO.println s!"COMPARATOR_AUDIT_PASS: {cfg.theorem_names.length} theorem(s) verified between {cfg.challenge_module} and {cfg.solution_module}."
  return (0 : UInt32)
