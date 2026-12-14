module
public import MAKH.AccelSlope
public import MAKH.AccelGaugeJet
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

open MAKH.OrbitCenter (Frame SmoothFrame)
variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]

omit [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] in
/-- The true radial endpoint, expressed exactly in the moving frame. -/
theorem path_identity (x : M) (F : Frame (I:=I₀) x)
    (X : TangentSpace I₀ x)
    (P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t))
    (φ : M → ℝ) (v H : TangentSpace I₀ x) :
    φ ∘ endpoint x X P v H =
      OrbitCenter.endpoint φ F ∘ (fun t : ℝ => (t • X,gauge x F X P t (v+t • H))) := by
  funext t
  unfold endpoint OrbitCenter.endpoint
  simp only [Function.comp_apply]
  rw [gauge_apply,← riemannianExp_smul]
  
/-- Exact second-order discrepancy. The last summand is a vertical
first derivative evaluated on the second jet of the change of frame. -/
theorem endpoint_second (x : M) {δ : ℝ} {F : Frame (I:=I₀) x}
    (hf : SmoothFrame δ F) (hδ : 0 < δ) {X : TangentSpace I₀ x}
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t)}
    (hp : Radial (x:=x) X P) {φ : M → ℝ} (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ)
    (v H : TangentSpace I₀ x) :
    let U := OrbitCenter.endpoint φ F
    let A := deriv (gauge x F X P) 0
    let D := deriv (deriv (gauge x F X P)) 0
    let Y := (X,tilt A v H)
    HasDerivAt (deriv (φ ∘ endpoint x X P v H))
      (fderiv ℝ (fderiv ℝ U) (0,v) Y Y + fderiv ℝ U (0,v) (0,extra A D v H)) 0 := by
  intro U A D Y
  let c := fun t : ℝ => (t • X,gauge x F X P t (v+t • H))
  have h0 := gauge_zero x hf.1 hp
  have he : c 0 = (0,v) := by simp [c,h0]
  obtain ⟨hd,h1,h2⟩ := tilted_jet (gauge_smooth x hf hδ hp) h0 X v H
  have hu : ContDiffAt ℝ ∞ U (c 0) := by
    rw [he]
    exact OrbitCenter.endpoint_smooth hf hφ _ (by simpa using hδ) _
  have ha := second_chain hu hd h1 h2
  rw [he] at ha
  rw [path_identity x F X P]
  exact ha

omit [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] in
theorem scalar_acceleration {φ : M → ℝ} (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ)
    {γ : ℝ → M} (hγ : ContMDiffAt 𝓘(ℝ) I₀ ∞ γ 0) :
    let V := curveVelocity I₀ γ 0
    deriv (deriv (φ ∘ γ)) 0 = hessian I₀ φ (γ 0) V V +
      mvfderiv I₀ φ (γ 0) (acceleration (leviCivitaConnection I₀ M) γ 0) := by
  let V := curveVelocity I₀ γ
  let W := fun t ↦ mgradient I₀ φ (γ t)
  have hd := hγ.mdifferentiableAt (by simp)
  have hvel : MDifferentiableAt 𝓘(ℝ) (I₀).tangent (fun s ↦ TotalSpace.mk' E (γ s) (V s)) 0 := by
    have hh : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I₀ ∞ (fun z : ℝ × ℝ ↦ γ z.2) (0,0) :=
      hγ.comp (0,0) contDiff_snd.contDiffAt.contMDiffAt
    exact ((hh.contMDiffAt_curveVelocity_snd (f:=fun _ => γ) (m:=1) (by simp)).comp 0
      (contDiff_prodMk_right (0:ℝ)).contMDiff.contMDiffAt).mdifferentiableAt one_ne_zero
  have hw := mdifferentiable_mgradient hφ
  have hW : MDifferentiableAt 𝓘(ℝ) (I₀).tangent
      (fun t ↦ TotalSpace.mk' E (γ t) (W t)) 0 := (hw _).comp 0 hd
  have he : deriv (φ ∘ γ) =ᶠ[𝓝 0] (fun t ↦ inner ℝ (W t) (V t)) := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp
      (hγ.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp))] with t ht
    unfold W V
    rw [inner_mgradient]
    exact (hasDerivAt_comp_curve (hφ.contMDiffAt.mdifferentiableAt (by norm_num))
      (hasMFDerivAt_curveVelocity (ht.mdifferentiableAt one_ne_zero))).deriv
  have hm := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I₀) (γ 0)
  have hdd := (isMetricCompatible_leviCivitaConnection (I:=I₀) (M:=M)).hasDerivAt_inner_alongCurve
    hd (differentiableAt_sectionCoord γ W hW hm)
      (differentiableAt_sectionCoord γ V hvel hm)
  have hp : alongCurve (leviCivitaConnection I₀ M) γ W 0 =
      leviCivitaConnection I₀ M (mgradient I₀ φ) (γ 0) (V 0) :=
    alongCurve_pullback _ γ (mgradient I₀ φ) (hasMFDerivAt_curveVelocity hd) (hw _)
  rw [hp,← hessian_def] at hdd
  change deriv (deriv (φ ∘ γ)) 0 = _
  rw [he.deriv_eq,hdd.deriv]
  unfold W V
  rw [inner_mgradient,acceleration_def]

end MAKH.Accel
