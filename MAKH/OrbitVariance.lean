module
public import MAKH.OrbitThreshold
public import MAKH.ProfileMax

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Real InnerProductSpace ContDiff
namespace MAKH.Profile

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι]

/-- Standard deviation of the Hessian of the unweighted exponential pullback,
measured in Hilbert-Schmidt norm on the base tangent space. -/
def fiberSpread (e : OrthonormalBasis ι ℝ V) (U : V → ℝ) (h : ℝ → V) : ℝ :=
  let S := fderiv ℝ (orbitGrad U)
  √(∫ z, ∑ i, ‖(S (h z) - ∫ y, S (h y) ∂intervalLaw) (e i)‖^2 ∂intervalLaw)

theorem fiberSpread_congr (e : OrthonormalBasis ι ℝ V) (U : V → ℝ) {h g : ℝ → V}
    (he : h =ᵐ[intervalLaw] g) : fiberSpread e U h = fiberSpread e U g := by
  unfold fiberSpread
  dsimp only
  rw [integral_congr_ae (show (fun t => fderiv ℝ (orbitGrad U) (h t)) =ᵐ[intervalLaw]
    (fun t => fderiv ℝ (orbitGrad U) (g t)) from he.mono fun _ ht => congrArg _ ht)]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with z hz
  simp only [hz]

set_option maxHeartbeats 800000 in
theorem scale_at_peak [MeasurableSpace V] [BorelSpace V]
    (e : OrthonormalBasis ι ℝ V) {U : V → ℝ} {θ : ℝ → ℝ} {h : ℝ → V}
    {ρ L r C B S M D ε : ℝ}
    (hU : ContDiff ℝ ∞ U) (hρ : 0 < ρ) (hL : 0 < L) (hr : 0 < r)
    (hC : 0 ≤ C) (hB : 8*C+4 < B) (hp : 1 ≤ 2-θ r) (hp' : 0 < θ r)
    (hθ : ContinuousOn θ (Ioi 0)) (hi : IntegrableOn (fun t => θ t/t) (Ioc 0 S))
    (hrs : r < S) (hH : ∀ v, ‖v‖ ≤ ρ → ‖Jet.d2 U v‖ ≤ (4*C)*L)
    (hh : AEStronglyMeasurable h intervalLaw) (hz : (∫ t, h t ∂intervalLaw) = 0)
    (hb : ∀ᵐ t ∂intervalLaw, ‖h t‖ ≤ ρ) (hcost : cost intervalLaw id B h = r^2)
    (hval : (∫ t, U (h t) ∂intervalLaw) - U 0 = L*r^2)
    (hpen : M * penalty θ (r^2) = L*r^2) (hsmall : 2*r/√(1/3) ≤ ρ/2)
    (hmax : ∀ u : ℝ → V, AEStronglyMeasurable u intervalLaw → (∫ t, u t ∂intervalLaw) = 0 →
      (∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) →
      (∫ t, U (u t) ∂intervalLaw) - U 0 ≤ M*penalty θ (cost intervalLaw id B u))
    (hD : 0 ≤ D) (hε : ε ≤ 1) (hε0 : 0 ≤ ε) (hvar : fiberSpread e U h ≤ D*L*ε) :
    θ r ≤ 2 * maxConstant B (4*C) D * ε := by
  have hBn : 0 ≤ B := by linarith only [hC,hB]
  have hgap : 2 * (4*C*L) ≤ (2-θ r)*L*(1+B) := by
    linarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ L*(1+B) by positivity),
      mul_lt_mul_of_pos_right hB hL,hL]
  have hA := penalty_derivative hθ hi (show r ∈ Ioo 0 S from ⟨hr,hrs⟩) hpen
  rw [← hcost] at hA
  calc
    θ r = 2 - (2-θ r) := by ring
    _ ≤ _ := by
      refine max_scale (G:=orbitGrad U) (U:=U) e hρ hp (by linarith) hL hr hBn
        (by positivity) hD hε0 hε hgap hU.continuous (orbitGrad_smooth hU).continuous
        (fun v _ => orbitGrad_hasFDeriv hU v) (fun _ _ => (orbitGrad_smooth hU).contDiffAt)
        (orbit_grad_lip hU hH) hh hz hb hcost hval hsmall hA ?_ hvar
      intro u hu hzu hbu
      rw [hcost,hpen]
      linarith only [hval,hmax u hu.aestronglyMeasurable hzu hbu]

end MAKH.Profile
