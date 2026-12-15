import Paper
import Lean

/-! Report references in declaration values only. A reference in a type
alone is insufficient to establish that an estimate was used. -/
open Lean
run_cmd do
  let env ← getEnv
  for idx in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[idx]!
    unless (`MAKH).isPrefixOf mod || (`DiniEndpoint).isPrefixOf mod || (`Paper).isPrefixOf mod || (`Geometry).isPrefixOf mod do continue
    for c in env.header.moduleData[idx]!.constants do
      let some value := c.value? (allowOpaque := true) | continue
      let refs := value.getUsedConstantsAsSet.toList.filter fun n =>
        (`MAKH).isPrefixOf n || isPrivateName n || (`DiniEndpoint).isPrefixOf n
      IO.println (Json.mkObj [("id", toJson c.name.toString), ("module", toJson mod.toString),
        ("valueUses",toJson (refs.map (·.toString)))]).compress
