import Lean
open Lean

/-!
# The spec dependency graph of lean-zip

Run from `SRC/LEAN` after `lake build`:

    lake env lean --run ../TOOLS/SpecGraph.lean json > SPEC/dependencies.json
    lake env lean --run ../TOOLS/SpecGraph.lean md   > SPEC/DEPENDENCIES.md

There is an edge `A → B` when the proof of spec A uses the proof of spec B, directly or
through helper lemmas that are not themselves specs. The graph is built from the elaborated
proofs (the constants each proof term uses), not from text search.

A spec is PRIMARY when no other spec's proof uses it (a root, or isolated), SECONDARY otherwise.

lean-zip's proofs live in the `Zip` library next to the code, and each `ZipProofs.<name>` is the
spec-typed entry point to one of them (`theorem x : ZipSpec.x := @Zip.….original`). So the
original theorem counts as the proof of the spec too: a spec whose proof uses
`Zip.Native.Inflate.inflate_ok_iff_reference` uses the spec `inflate_matches_reference`. A merged
spec (`And.intro @a (And.intro @b @c)`) owns each of its original theorems in the same way.
-/

/-- Root module of the proofs and the spec namespace. -/
def proofRoot : Name := `PROOF.ZipProofs
def specNs : Name := `ZipSpec
/-- The modules that belong to this project (the root package's libraries). -/
def ourModules : List Name := [`Zip, `SPEC, `PROOF]

def ours (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => match env.allImportedModuleNames[i.toNat]? with
    | some m => ourModules.any (·.isPrefixOf m)
    | none => false
  | none => false

/-- The constant a proof term is, under its `fun` binders: `fun x y => c x y` or `@c` gives `c`. -/
partial def headConst? : Expr → Option Name
  | .lam _ _ b _ => headConst? b
  | .mdata _ e => headConst? e
  | e => match e.getAppFn with
    | .const c _ => some c
    | _ => none

/-- The constants a declaration's type and value use. (`ConstantInfo.getUsedConstants` is gone
    from Lean 4.35; `Expr.getUsedConstants` is still there.) -/
def usedConsts (ci : ConstantInfo) : List Name :=
  (ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]).toList

/-- The original theorems a spec proof wraps: `@c` gives `[c]`, and a conjunction
    `And.intro @a (And.intro @b @c)` (a merged spec) gives `[a, b, c]`. -/
partial def wrapped (e : Expr) : List Name :=
  match e with
  | .lam _ _ b _ => wrapped b
  | .mdata _ e => wrapped e
  | _ =>
    let args := e.getAppArgs
    if e.isAppOfArity ``And.intro 4 then wrapped args[2]! ++ wrapped args[3]!
    else (headConst? e).toList

structure Graph where
  /-- spec ↦ its `ZipProofs` theorem -/
  proofOf : Std.HashMap Name Name := {}
  /-- proof constant (the `ZipProofs` theorem, or the original it wraps) ↦ spec -/
  specOf : Std.HashMap Name Name := {}

def specProofs (env : Environment) : Graph := Id.run do
  let mut g : Graph := {}
  for (n, ci) in env.constants.toList do
    if let .thmInfo t := ci then
      if let .const s _ := t.type then
        if specNs.isPrefixOf s && ours env n then
          g := { g with proofOf := g.proofOf.insert s n, specOf := g.specOf.insert n s }
          for c in wrapped t.value do
            if c != n && ours env c then
              if let some (.thmInfo _) := env.find? c then
                g := { g with specOf := g.specOf.insert c s }
  return g

/-- The specs (other than `self`) whose proofs the proof `start` of spec `self` uses. -/
partial def usedSpecs (env : Environment) (g : Graph) (self start : Name) : Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := (env.find? start).map usedConsts |>.getD []
  let mut out := #[]
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c || !ours env c then continue
    seen := seen.insert c
    match g.specOf.get? c with
    | some s =>
      if s != self then
        unless out.contains s do out := out.push s   -- another spec's proof: an edge, stop here
        continue
    | none => pure ()
    if let some ci := env.find? c then
      todo := usedConsts ci ++ todo   -- a helper (or our own original): look inside
  return out

def short (n : Name) : String := (n.replacePrefix specNs .anonymous).toString

def jsonList (xs : Array String) : String :=
  "[" ++ ", ".intercalate (xs.toList.map (fun x => s!"\"{x}\"")) ++ "]"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := proofRoot }] {} 0
  let g := specProofs env
  let specs := g.proofOf.toArray.map (·.1) |>.qsort (·.toString < ·.toString)
  let mut uses : Std.HashMap Name (Array Name) := {}
  for s in specs do
    let deps := usedSpecs env g s (g.proofOf.get! s)
    uses := uses.insert s (deps.qsort (·.toString < ·.toString))
  let usedBy (s : Name) : Array Name := specs.filter (fun a => (uses.getD a #[]).contains s)
  let kind (s : Name) : String := if (usedBy s).isEmpty then "PRIMARY" else "SECONDARY"
  let module (s : Name) : String :=
    match env.getModuleIdxFor? s with
    | some i => (env.allImportedModuleNames[i.toNat]?.map toString).getD ""
    | none => ""
  match args with
  | ["md"] =>
    IO.println "# Spec dependencies\n"
    IO.println "Generated by `SRC/TOOLS/SpecGraph.lean` from the elaborated proofs (run it from `SRC/LEAN`:"
    IO.println "`lake env lean --run ../TOOLS/SpecGraph.lean md`). `A` uses `B` when the proof of `A` relies on"
    IO.println "the proof of `B`, directly or through helper lemmas. PRIMARY = used by no other spec.\n"
    IO.println "| Spec | Kind | Uses | Used by | Original theorem(s) |"
    IO.println "|---|---|---|---|---|"
    for s in specs do
      let u := (uses.getD s #[]).map short
      let b := (usedBy s).map short
      let origs := match env.find? (g.proofOf.get! s) with
        | some (.thmInfo t) => wrapped t.value
        | _ => []
      let cell (xs : Array String) := if xs.isEmpty then "—" else ", ".intercalate (xs.toList.map (s!"`{·}`"))
      IO.println s!"| `{short s}` | {kind s} | {cell u} | {cell b} | {cell (origs.toArray.map toString)} |"
  | _ =>
    let rows := specs.map fun s =>
      let u := (uses.getD s #[]).map short
      let b := (usedBy s).map short
      s!"  \"{short s}\": \{\"kind\": \"{kind s}\", \"spec_module\": \"{module s}\", \"proof\": \"{g.proofOf.get! s}\", \"uses\": {jsonList u}, \"used_by\": {jsonList b}}"
    IO.println ("{\n" ++ ",\n".intercalate rows.toList ++ "\n}")
