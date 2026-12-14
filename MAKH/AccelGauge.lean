module
public import MAKH.AccelActual
public import MAKH.OrbitCenterFrame
@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.Accel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
open MAKH.GeoPath
set_option maxHeartbeats 1250000

open MAKH.OrbitCenter
open scoped RealInnerProductSpace

def gauge (x : M) (F : Frame (I:=I₀) x) (X : TangentSpace I₀ x)
    (P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t))
    (t : ℝ) : TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x :=
  LinearMap.toContinuousLinearMap ((F (t • X)).symm.toLinearEquiv.toLinearMap.comp (P t))

variable {δ : ℝ}

theorem gauge_apply (x : M) (F : Frame (I:=I₀) x) (X : TangentSpace I₀ x)
    (P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t))
    (t : ℝ) (Z : TangentSpace I₀ x) :
    F (t • X) (gauge x F X P t Z) = P t Z :=
  (F (t • X)).apply_symm_apply _

theorem gauge_zero (x : M) {F : Frame (I:=I₀) x} (hf : Centered F)
    {X : TangentSpace I₀ x}
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t)}
    (hp : Radial (x:=x) X P) :
    gauge x F X P 0 = ContinuousLinearMap.id ℝ _ := by
  ext Z
  have h0 (U : TangentSpace I₀ x) : F 0 U = U := by
    have h := congrArg (fun z : TangentBundle I₀ M => (show E from z.2)) (hf U)
    exact h
  have h := gauge_apply x F X P 0 Z
  rw [zero_smul,h0,hp.1] at h
  exact h

theorem moving_frame_smooth (x : M) {F : Frame (I:=I₀) x} (hf : SmoothFrame δ F)
    (hδ : 0 < δ) (X Z : TangentSpace I₀ x) :
    ContMDiffAt 𝓘(ℝ) (I₀).tangent ∞ (fun t : ℝ =>
      (⟨maximalGeodesic I₀ M x X t,F (t • X) Z⟩ : TangentBundle I₀ M)) 0 := by
  let c := fun t : ℝ => (t • X,Z)
  have hc : ContDiff ℝ ∞ c := by unfold c;fun_prop
  have h := (hf.2 (c 0).1 (by simpa [c] using hδ) Z).comp 0 hc.contDiffAt.contMDiffAt
  apply h.congr_of_eventuallyEq
  filter_upwards with t
  unfold OrbitCenter.lift
  simp only [Function.comp_apply,c]
  rw [← riemannianExp_smul]

theorem gauge_inner (x : M) (F : Frame (I:=I₀) x) (X : TangentSpace I₀ x)
    (P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t))
    (Z W : TangentSpace I₀ x) (t : ℝ) :
    ⟪Z,gauge x F X P t W⟫ = inner ℝ
      (show TangentSpace I₀ (maximalGeodesic I₀ M x X t) from F (t • X) Z) (P t W) := by
  rw [← (F (t • X)).inner_map_map,gauge_apply]
  rw [← riemannianExp_smul]
  
theorem gauge_smooth (x : M) {F : Frame (I:=I₀) x} (hf : SmoothFrame δ F)
    (hδ : 0 < δ) {X : TangentSpace I₀ x}
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t)}
    (hp : Radial (x:=x) X P) :
    ContDiffAt ℝ ∞ (gauge x F X P) 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I₀ x)
  have hcol (W : TangentSpace I₀ x) :
      ContDiffAt ℝ ∞ (fun t => gauge x F X P t W) 0 := by
    have hi (Z : TangentSpace I₀ x) :
        ContDiffAt ℝ ∞ (fun t => ⟪Z,gauge x F X P t W⟫) 0 := by
      simp_rw [gauge_inner]
      let V : ∀ t, TangentSpace I₀ (maximalGeodesic I₀ M x X t) := fun t => F (t • X) Z
      have h := ContMDiffAt.inner_bundle (F:=E) (E:=TangentSpace I₀)
        (b:=maximalGeodesic I₀ M x X) (v:=V) (w:=fun t => P t W)
        (moving_frame_smooth x hf hδ X Z) (hp.2.self_of_nhds W).1
      exact h.contDiffAt
    have he : (fun t => gauge x F X P t W) =
        fun t => ∑ i, ⟪b i,gauge x F X P t W⟫ • b i := by
      funext t;rw [b.sum_repr']
    rw [he]
    apply ContDiffAt.sum
    intro i _
    exact (hi (b i)).smul contDiffAt_const
  have he : gauge x F X P = fun t => ∑ i,
      (innerSL ℝ (b i)).smulRight (gauge x F X P t (b i)) := by
    funext t
    apply ContinuousLinearMap.ext
    intro W
    conv_lhs => arg 2; rw [← b.sum_repr' W]
    simp [map_sum]
  rw [he]
  apply ContDiffAt.sum
  intro i _
  exact ((ContinuousLinearMap.smulRightL ℝ _ _ (innerSL ℝ (b i))).contDiff.contDiffAt.comp 0 (hcol (b i)))

end MAKH.Accel
