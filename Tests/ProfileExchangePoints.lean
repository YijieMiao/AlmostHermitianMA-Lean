module
import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open Metric Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal RealInnerProductSpace
namespace MAKH.Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {h : ℝ → E} {x y q B ρ K : ℝ} {a : E} {G : E → E}


variable [CompleteSpace E]

example (hq : 0 < q) (hB : 0 ≤ B) (hgap : 2 * K ≤ q * (1+B))
    (hc : Continuous G)
    (hg : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K * ‖u - v‖)
    (hh : Integrable h intervalLaw) (hb : ∀ᵐ t ∂intervalLaw, ‖h t‖ ≤ ρ)
    (hR : Integrable (fun t => residual G q B a t (h t)) intervalLaw)
    (hv : Stationary intervalLaw ρ h (fun t => residual G q B a t (h t)))
    (hx : ProfilePoint h x) (hy : ProfilePoint h y) :
    0 ≤ ⟪residual G q B a x (h x) - residual G q B a y (h y), h x - h y⟫ ∧
    ‖h x - h y‖ ≤ 2 * B / (1+B) * ‖a‖ * |x-y| :=
  MAKH.Profile.exchange_points hq hB hgap hc hg hh hb hR hv hx hy

assert_no_sorry MAKH.Profile.exchange_points
#print axioms MAKH.Profile.exchange_points

end MAKH.Profile
