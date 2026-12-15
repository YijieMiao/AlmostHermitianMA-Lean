-- Deliberately a standalone, non-module driver. A regular import here loads
-- private declaration data, including proof terms of unreferenced helpers.
import Paper
import Lean

open Lean

private def declKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .inductInfo _ => "inductive"

run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut rejected : Array Name := #[]
  -- Select by the source module. Some generated declarations have names
  -- outside the MAKH namespace, and private names start with _private.
  for idx in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[idx]!
    if (`MAKH).isPrefixOf mod || (`DiniEndpoint).isPrefixOf mod || (`Paper).isPrefixOf mod || (`Geometry).isPrefixOf mod then
      let data := env.header.moduleData[idx]!
      IO.println s!"MODULE\t{mod}\t{data.constants.size}"
      for c in data.constants do
        let n := c.name
        unless (env.checked.get.find? n).isSome do
          throwError "Missing declaration in kernel environment: {n}"
        if let .axiomInfo _ := c then
          throwError "Unexpected axiom declaration: {n}"
        if c.isUnsafe || c.isPartial then
          throwError "Unexpected runtime declaration: {n}"
        let axioms ← Lean.collectAxioms n
        let ok := axioms.all (fun a => allowed.contains a)
        if !ok then rejected := rejected.push n
        let loc ← findDeclarationRanges? n
        let line := (loc.map (·.selectionRange.pos.line)).getD 0
        let row := Json.mkObj [
          ("module", toJson mod.toString),
          ("declaration", toJson n.toString),
          ("kind", toJson (declKind c)),
          ("line", toJson line),
          ("private", toJson (isPrivateName n)),
          ("internal", toJson n.isInternal),
          ("uses", toJson (c.getUsedConstantsAsSet.toList.map (·.toString))),
          ("axioms", toJson (axioms.map (·.toString))),
          ("ok", toJson ok)]
        IO.println s!"DECL\t{row.compress}"
  unless rejected.isEmpty do
    throwError "Non-whitelisted axiom dependencies: {rejected}"
