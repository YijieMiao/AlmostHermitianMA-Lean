import Lean
import Lean.Replay

/-!
Replay the MAKH modules in dependency order with one kernel environment.
The initial environment contains only external dependencies. Each subsequent
module may use declarations already replayed. The input is the full compiled
module data, including private and generated declarations.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let input ← importModules #[{ module := `MAKH.OneChart }] {} 0
  let external := input.header.moduleNames.filterMap fun m =>
    if (`MAKH).isPrefixOf m then none else some ({ module := m } : Import)
  let base ← importModules external {} 0
  if base.header.moduleNames.any ((`MAKH).isPrefixOf ·) then
    throw <| IO.userError "Project module found in the initial environment"
  let mut kernel := base.toKernelEnv
  let mut repeated := 0
  let mut nRuntime := 0
  let mut nModules := 0
  let mut nDecls := 0
  for idx in [:input.header.moduleNames.size] do
    let mod := input.header.moduleNames[idx]!
    unless (`MAKH).isPrefixOf mod do continue
    let data := input.header.moduleData[idx]!
    let mut batch : Std.HashMap Name ConstantInfo := {}
    let mut runtime := 0
    for c in data.constants do
      -- Kernel.Environment.replay excludes partial and unsafe constants.
      -- Account explicitly for the compiler's one partial recursion helper.
      if c.isPartial && !c.isUnsafe && c.name == `MAKH.KahlerMass.primitive._unsafe_rec then
        runtime := runtime + 1
        IO.println s!"runtime {mod} {c.name}"
        continue
      if c.isUnsafe || c.isPartial then
        throw <| IO.userError s!"Unsupported declaration {c.name}"
      if let .axiomInfo _ := c then
        throw <| IO.userError s!"Unexpected axiom {c.name}"
      if let some prev := kernel.find? c.name then
        -- The same simp or equation lemma can be generated in several modules.
        -- Check its type and replay this proof under a fresh name as well.
        let .thmInfo t := c | throw <| IO.userError s!"Non-theorem collision {c.name}"
        unless prev.isTheorem && prev.type == t.type && prev.levelParams == t.levelParams do
          throw <| IO.userError s!"Incompatible theorem types {c.name}"
        if c.getUsedConstantsAsSet.contains c.name then
          throw <| IO.userError s!"Self reference in {c.name}"
        let k := Name.num `MAKHReplayCopy repeated
        if (kernel.find? k).isSome || batch.contains k then
          throw <| IO.userError s!"Name already in use {k}"
        batch := batch.insert k (.thmInfo { t with name := k })
        repeated := repeated + 1
      else
        batch := batch.insert c.name c
    unless batch.size + runtime = data.constants.size do
      throw <| IO.userError s!"Wrong batch size for {mod}"
    kernel ← kernel.replay batch
    for (k, _) in batch do
      unless (kernel.find? k).isSome do
        throw <| IO.userError s!"Missing after replay {k}"
    nModules := nModules + 1
    nRuntime := nRuntime + runtime
    nDecls := nDecls + batch.size
    IO.println s!"replayed {mod} {batch.size}"
  unless (kernel.find? `MAKH.KahlerMass.primitive).isSome do
    throw <| IO.userError "Missing mathematical definition of primitive"
  IO.println s!"Compiler runtime entries outside kernel replay {nRuntime}"
  IO.println s!"Repeated theorem proofs rechecked under fresh names {repeated}"
  IO.println s!"Accepted {nModules} modules including the root, {nDecls} declarations"
