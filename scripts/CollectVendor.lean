-- Deliberately a standalone, non-module driver. A regular import here loads
-- private declaration data, including proof terms of unreferenced helpers.
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled
import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov
import TauCeti.Analysis.PDE.Regularity.KrylovSafonov.WeakHarnack
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Parallel
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Variation
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Variation
import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Basic
import TauCeti.Geometry.Manifold.Riemannian.IndexForm.Basic
import TauCeti.Analysis.Convex.Alexandrov
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bound
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Chart
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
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
    if (`TauCeti).isPrefixOf mod then
      let data := env.header.moduleData[idx]!
      IO.println s!"MODULE\t{mod}\t{data.constants.size}"
      for c in data.constants do
        let n := c.name
        unless (env.checked.get.find? n).isSome do
          throwError "Missing declaration in kernel environment: {n}"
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
          ("axioms", toJson (axioms.map (·.toString))),
          ("ok", toJson ok)]
        IO.println s!"DECL\t{row.compress}"
  unless rejected.isEmpty do
    throwError "Non-whitelisted axiom dependencies: {rejected}"
