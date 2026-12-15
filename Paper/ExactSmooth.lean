module
public import Geometry.Section42

/-! Smoothness of the shifted Rayleigh quotient throughout the normal
frame ball. The fibre differentiation is carried out at every (z,0)
in a single domain, with no dependence of the radius on the order. -/

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter Topology
open scoped ContDiff Manifold
namespace MAKH.AB.Largest
open MAKH.OrbitCenter MAKH.Profile
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 4096

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]
  {v : M → ℝ} {x : M} {δ : ℝ} {F : Frame (I:=I) x}

theorem moving_smooth_at (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hf : SmoothFrame δ F)
    (z : TangentSpace I x) (hz : ‖z‖ < δ) :
    ContDiffAt ℝ ∞ (moving v F) z := by
  let f (a : TangentSpace I x) :=
    tangentPotential I v (fun _ => 1) (riemannianExp I M x a) ∘ F a
  have h : ContDiffAt ℝ ∞ (Function.uncurry f) (z,0) := by
    have hy := endpoint_smooth hf hv z hz 0
    exact (hy.sub ((base_smooth hv x).contDiffAt.comp (z,0) contDiffAt_fst)).div_const 1
  have hh := smooth_partial_derivative (f:=fun a => fderiv ℝ (f a))
    (smooth_partial_derivative (f:=f) h)
  exact hh.comp (f:=fun a : TangentSpace I x => (a,(0:TangentSpace I x)))
    z (contDiffAt_id.prodMk contDiffAt_const)

theorem Spectrum.support_on_frame_ball {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : Spectrum (moving v F 0) ι)
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hf : SmoothFrame δ F) :
    ContDiffOn ℝ ∞ (d.support (moving v F)) (ball 0 δ) := by
  intro z hz
  have hA := moving_smooth_at hv hf z (by simpa using hz)
  let D := d.correction (fderiv ℝ (moving v F) 0)
  have h := (D.contDiff (n:=∞)).contDiffAt (x:=z)
  have hw := (contDiffAt_const (c:=d.e d.k)).add h
  exact ((((hA.clm_apply hw).clm_apply hw).sub (h.norm_sq ℝ)).div
    (contDiffAt_const.add (h.norm_sq ℝ))
    (show 1 + ‖D z‖^2 ≠ (0:ℝ) by positivity)).contDiffWithinAt

end MAKH.AB.Largest
