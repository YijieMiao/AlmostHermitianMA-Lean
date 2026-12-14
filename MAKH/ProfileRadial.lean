module

public import MAKH.ProfileScale
public import MAKH.ProfileLaw
public import MAKH.ProfileResidual

@[expose] public section

/-! From closeness to a line to the scale derivative bound (3.16). -/
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Real InnerProductSpace
namespace MAKH.Profile

/-- The dependence on the radius, the Hamiltonian scale and the
individual function drops out after division by the positive increment. -/
def radialConstant (B K V H : ℝ) : ℝ := 2*B*H*V + (2*B+K+2)*H^2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {h : ℝ → E} {U : E → ℝ} {G : E → E} {ℓ a : E} {ρ K V H B p L r ε : ℝ}

theorem radial_estimate (hp : 0 < p) (hp' : p ≤ 2) (hL : 0 < L) (hr : 0 < r)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hV : 0 ≤ V) (hH : 0 ≤ H)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hh : MemLp h 2 intervalLaw) (hm : (∫ z, h z ∂intervalLaw) = 0)
    (hi : Integrable (fun z ↦ U (h z)) intervalLaw)
    (hs : cost intervalLaw id B h = r^2)
    (hD : (∫ z, U (h z) ∂intervalLaw) - U 0 = L*r^2)
    (hDU : ∀ v, ‖v‖ ≤ ρ → HasFDerivAt U (innerSL ℝ (G v)) v)
    (hg : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K*L * ‖u - v‖)
    (hb : ∀ z ∈ Icc (-1:ℝ) 1, ‖h z‖ ≤ ρ)
    (he : ∀ z ∈ Icc (-1:ℝ) 1, G (h z) = ℓ + (p*L) • ((1+B) • h z - B • (z • a)))
    (hc : ∀ z ∈ Icc (-1:ℝ) 1, DifferentiableAt ℝ h z)
    (hd : ∀ z ∈ Icc (-1:ℝ) 1, ‖deriv h z‖ ≤ V*r)
    (hline : ∀ z ∈ Icc (-1:ℝ) 1, ‖h z - z • a‖ ≤ H*r*ε) :
    2 - p ≤ 2 * radialConstant B K V H * ε := by
  apply average_residual (ℓ := ℓ) hp hL hB hr hh hm hi hs hD
  filter_upwards [intervalLaw_bound] with z hz
  have ht := radialResidual_bound (mul_pos hp hL).le hB (mul_nonneg hK hL.le) hDU
    hg hb he hc hd hline z (abs_le.mp hz)
  refine (le_abs_self _).trans (ht.trans ?_)
  calc
    _ ≤ 2*L*B*(H*r*ε)*(V*r) + (2*L*B+K*L+2*L)*(H*r*ε)^2 := by gcongr
    _ = 2*B*H*V*(L*r^2)*ε + (2*B+K+2)*H^2*(L*r^2)*ε^2 := by ring
    _ ≤ 2*B*H*V*(L*r^2)*ε + (2*B+K+2)*H^2*(L*r^2)*ε := by
      gcongr
      exact pow_le_of_le_one hε hε' (by decide)
    _ = _ := by unfold radialConstant; ring

end MAKH.Profile
