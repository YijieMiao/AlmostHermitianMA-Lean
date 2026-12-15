module
public import DiniEndpoint.ABDiskContact
public import DiniEndpoint.ABAUXStationary
public import DiniEndpoint.ABAUXTilt
public import DiniEndpoint.ABAUXScaled
public import DiniEndpoint.ABLiftSum
public import DiniEndpoint.ABDetLiftLocal
public import DiniEndpoint.ABDetLiftEnd
public import MAKH.CTWRealSolve
/-! Construction of the horizontal comparison from the prescribed background. -/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath Intrinsic
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M]
  {n p N : ℕ} {J : EndField E M} {ωg χ : TwoField E M}
  {u v w o F : M → ℝ} {f : ℝ → M → ℝ} {V : ℕ → M → ℝ}
  {P K κ A C R T H D G B μ β ρ t L U Q : ℝ} {Ω : ℝ → ℝ}
local notation "I₀" => 𝓘(ℝ,E)

variable {x : M} {X z : TangentSpace 𝓘(ℝ,E) x} {m : ℝ} {hw : IsPositiveForm J ωg}
open OrbitCenter


open Lift
open scoped RealInnerProductSpace
local notation "Tx" => TangentSpace I₀ x
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4800000

omit [ConnectedSpace M] in
theorem graph_remainder (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = ⟪X,Y⟫)
    {e : AtlasFrame I₀ M} {r : ℝ}
    (h : Patch J R r C x e) (hr : 0 < r) (hC : 1 ≤ C)
    (P : DiagonalGauge n J ωg v F x) (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v) (z : Tx) :
    ∃ B : ℝ, ∀ᶠ t : ℝ in 𝓝 0,
      |P.lift (t • tilt e R x z) (OrbitCenter.endpoint (I:=I₀) (x:=x) v (based e x)) (t • z) -
      P.atTrace (based e x) v (t • z) - t*linearPart R e P z| ≤ B*t^2 := by
  obtain ⟨A,hq,ha⟩ := self_local (base_smooth hv x)
  have ht : Tendsto (fun t : ℝ => t • z) (𝓝 0) (𝓝 0) := by
    have hh : Continuous (fun t : ℝ => t • z) := by fun_prop
    simpa using hh.continuousAt (x:=(0:ℝ)) |>.tendsto
  refine ⟨(3*C+2*C ^ 2)*A*‖z‖^2*P.mass,?_⟩
  filter_upwards [ht.eventually ha,ht.eventually (Metric.ball_mem_nhds (0:Tx) hr)] with t hh hz
  have hs := h.trace_bound hC hd hJ hw hg P hv hv (mem_ball_zero_iff.mp hz) hq hh.1 hh.2
  rw [tilt_scale,linearPart_scale,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hs
  convert hs using 1
  ring

theorem graph_bounds (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = ⟪X,Y⟫)
    (G H : ℝ) (hG : 0 < G) (_hH : 2 ≤ H) :
    ∃ r R : ℝ, 0 < r ∧ 1 ≤ R ∧ GraphBounds n hw G H r R := by
  obtain ⟨u,b,hu,hs⟩ := CTW.smooth_exists hd hn hJ hw hw hg 0 contMDiff_const
  have hi := initial_volume (G:=fun _ => 0) hu hs (by intro y; simp)
  obtain ⟨R,r,C,hr,hC,h⟩ := uniform_patch hd hJ hg hi
  obtain ⟨r₀,B,hr₀,hB,h₀⟩ := patch_tilt J R hr hC
  let D := max (H+1) (B*(2+G))
  let W := max B (max (2*C) ((3*C+2*C ^ 2)*D))
  have hb : B ≤ W := le_max_left _ _
  have hc : 2*C ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have hd' : (3*C+2*C ^ 2)*D ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  have hD : 2+G ≤ D := (le_mul_of_one_le_left (by positivity) hB).trans (le_max_right _ _)
  refine ⟨min r₀ r,W,lt_min hr₀ hr,hB.trans hb,?_⟩
  intro x
  obtain ⟨e,he⟩ := h x
  refine ⟨based e x,⟨he.smooth.1,fun z hz => he.smooth.2 z (lt_min_iff.mp hz).2⟩,?_⟩
  intro z hz
  obtain ⟨⟨P₀,hP₀⟩,h₂⟩ := h₀ x e he z hz
  refine ⟨⟨P₀,?_,?_⟩,tilt e R x z,(he.tilt_bound hr hC z).trans (by gcongr),?_⟩
  · intro X hX w hw' A hA ha
    exact (hP₀.1 X hX w hw' A hA ha).trans (by gcongr)
  · intro v w hv hw' A hA ha X Y hX
    exact (hP₀.2 v w hv hw' A hA ha X Y hX).trans (by gcongr)
  intro p o F u v w f Ω T B' K P κ A C' D' t μ β ρ L U Q X hp hparams hsmall a b P'
  have hK : 0 < K := by linarith [hp.original.size]
  have hv := hp.jets.smooth
  have hw' := hp.nextJets.smooth
  have hq : ‖fderiv ℝ (base (I:=I₀) v x) 0‖ ≤ D*K := by
    rw [show fderiv ℝ (base (I:=I₀) v x) 0 = mvfderiv I₀ v x by
      ext X; exact (central_jet hv x X).1]
    exact ((hp.jets.full hp.original.positive hp.original.order hG x).1).trans
      (mul_le_mul_of_nonneg_right hD hK.le)
  have hw₁ : ‖fderiv ℝ (base (I:=I₀) w x) z - fderiv ℝ (base (I:=I₀) v x) 0‖ ≤ D*K*‖z‖ :=
    (hp.stationary hparams hsmall).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hK.le) (norm_nonneg _))
  have hw₂ : ‖Jet.d2 (base (I:=I₀) w x) z‖ ≤ D*K := by
    apply (h₂ w hw' ((2+G)*K) (by positivity)
      (hp.nextJets.full hp.original.positive hp.original.order hG)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hK.le
  have hz' := (lt_min_iff.mp hz).2
  have hw₃ := he.trace_bound hC hd hJ hw hg P' hv hw' hz' hq hw₁ hw₂
  rw [← mul_assoc (3*C+2*C ^ 2) D K] at hw₃
  have hs' := hw₃.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd' hK.le) (sq_nonneg _))
    P'.mass_ge_zero)
  obtain ⟨_,ht⟩ := graph_remainder hd hJ hw hg he hr hC P' hv z
  have ha : ContMDiff I₀ 𝓘(ℝ) ∞ a :=
    (hp.reg.smooth t ⟨hp.positive,by linarith [hp.positive,hp.top]⟩).add
      ((hv.sub hp.priorJets.smooth).div_const t)
  exact P'.lift_end hd hJ hw hg hp.current ha hp.next hr he.smooth he.complex hz' hs' ht

end MAKH.AB.Auxiliary
