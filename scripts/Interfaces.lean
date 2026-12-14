import MAKH.OneChart
import Lean

open Lean Meta
set_option pp.deepTerms true
set_option maxHeartbeats 4000000
set_option pp.maxSteps 1000000

-- Kernel-checked types, including implicit parameters and instances.
run_meta do
  let env ← getEnv
  for i in [:env.header.moduleNames.size] do
    let name := env.header.moduleNames[i]!
    if Name.isPrefixOf `MAKH name then
      for c in env.header.moduleData[i]!.constants do
        if !(isPrivateName c.name) then
          let some loc ← findDeclarationRanges? c.name | continue
          let type ← ppExpr c.type
          let args ← forallTelescope c.type fun xs _ => do
            let mut out := #[]
            for x in xs do
              let d ← x.fvarId!.getDecl
              let t ← ppExpr d.type
              let k := if d.binderInfo.isInstImplicit then "instance" else
                if d.binderInfo.isImplicit then "implicit" else
                if d.binderInfo.isStrictImplicit then "strict" else "explicit"
              out := out.push (Json.mkObj [("name",toJson d.userName.toString),
                ("kind",toJson k),("type",toJson t.pretty),("prop",toJson (← isProp d.type))])
            pure out
          let row := Json.mkObj [("decl",toJson c.name.toString), ("type",toJson type.pretty),
            ("module",toJson name.toString), ("line",toJson loc.selectionRange.pos.line),
            ("start",toJson loc.range.pos.line), ("end",toJson loc.range.endPos.line),
            ("binders",Json.arr args)]
          IO.println row.compress
