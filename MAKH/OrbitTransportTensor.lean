module

public import MAKH.OrbitTransportFamily

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.Orbit
open MAKH.GeoPath MAKH.Intrinsic Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1600000

variable {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
  {φ F : M → ℝ} {b : ℝ}
open Strong Chart

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

theorem potential_pair_local (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ) (p : M) (q : E × E × E)
    (hq : q.1 ∈ (extChartAt I₀ p).target) :
    ContinuousAt (fun v : E × E × E =>
      localForm (inFrame J p) (inFrameForm ωg p) (localPotential E φ p) v.1 v.2.1 v.2.2) q := by
  have ho : IsOpen (extChartAt I₀ p).target := by simpa [mfld_simps] using (chartAt E p).open_target
  have hj : ContDiffAt ℝ 1 (inFrame J p) q.1 :=
    (ho.contDiffOn_iff.mp (hJ.1 p) hq).of_le (by simp)
  have hu : ContDiffAt ℝ 2 (localPotential E φ p) q.1 :=
    ho.contDiffOn_iff.mp (potential_smoothOn hφ p (by simp [mfld_simps])) hq
  have hdc : ContDiffAt ℝ 1 (dc (inFrame J p) (localPotential E φ p)) q.1 :=
    ((hu.fderiv_right (m := 1) le_rfl).clm_comp hj).neg
  have hD : ContinuousAt (fderiv ℝ (dc (inFrame J p) (localPotential E φ p)) ∘ Prod.fst) q :=
    (hdc.fderiv_right (m := 0) (by simp)).continuousAt.comp continuousAt_fst
  have hf : ContinuousAt (inFrame J p ∘ Prod.fst) q := hj.continuousAt.comp continuousAt_fst
  have hω : ContinuousAt (inFrameForm ωg p ∘ Prod.fst) q :=
    (ho.contDiffOn_iff.mp (hw.1 p) hq).continuousAt.comp continuousAt_fst
  have hX : ContinuousAt (fun v : E × E × E => v.2.1) q := continuousAt_snd.fst
  have hY : ContinuousAt (fun v : E × E × E => v.2.2) q := continuousAt_snd.snd
  have hU := hf.clm_apply hX
  have hV := hf.clm_apply hY
  simp only [localForm_apply, complexHessian, type11, ddc]
  exact ((hω.clm_apply hX).clm_apply hY).add
    ((((((hD.clm_apply hX).clm_apply hY).sub ((hD.clm_apply hY).clm_apply hX)).add
      (((hD.clm_apply hU).clm_apply hV).sub ((hD.clm_apply hV).clm_apply hU))).div_const
        2).div_const 2)

theorem potential_pair_change (hJ : IsComplexField J)
    (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ) (p : M) {y : M} (hy : y ∈ (extChartAt I₀ p).source)
    (X Y : TangentSpace I₀ y) :
    let τ := trivializationAt E (TangentSpace I₀) p
    localForm (inFrame J p) (inFrameForm ωg p) (localPotential E φ p)
      (extChartAt I₀ p y) (τ (⟨y,X⟩ : TangentBundle I₀ M)).2
        (τ (⟨y,Y⟩ : TangentBundle I₀ M)).2 =
    potentialForm φ (inFrame J) (atCenter ωg) y X Y := by
  intro τ
  let z := extChartAt I₀ p y
  let q := (extChartAt I₀ p).symm z
  have hz := (extChartAt I₀ p).map_source hy
  have ht : y ∈ τ.baseSet := by simpa [τ] using hy
  have he (V : TangentSpace I₀ y) :
      fderiv ℝ (changeChart E p q) z (τ (⟨y,V⟩ : TangentBundle I₀ M)).2 = V := by
    rw [change_center_fderiv p z hz]
    have hr := chart_recovers p hy V
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ ht] at hr
    exact hr
  have hh := change_potential p q hz (mem_chart_source E q) hφ hJ ωg
    (τ (⟨y,X⟩ : TangentBundle I₀ M)).2 (τ (⟨y,Y⟩ : TangentBundle I₀ M)).2
  erw [he X,he Y] at hh
  apply hh.trans
  change potentialForm φ (inFrame J) (atCenter ωg) q X Y = _
  rw [show q = y from (extChartAt I₀ p).left_inv hy]

/-- Continuity of the full real form along any continuous pair in the
tangent bundle. In particular the chart centre may vary with the endpoint. -/
theorem potential_pair_cont (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ) {s : Set ℝ} {y : ℝ → M}
    {X Y : ∀ z, TangentSpace I₀ (y z)}
    (hX : ContinuousOn (fun z => (⟨y z,X z⟩ : TangentBundle I₀ M)) s)
    (hY : ContinuousOn (fun z => (⟨y z,Y z⟩ : TangentBundle I₀ M)) s) :
    ContinuousOn (fun z => potentialForm φ (inFrame J) (atCenter ωg) (y z) (X z) (Y z)) s := by
  intro a ha
  let p := y a
  let τ := trivializationAt E (TangentSpace I₀) p
  have hx := hX a ha
  have hy := hY a ha
  rw [FiberBundle.continuousWithinAt_totalSpace] at hx hy
  have hc : ContinuousWithinAt y s a := hx.1
  let c := fun z => (extChartAt I₀ p (y z),(τ (⟨y z,X z⟩ : TangentBundle I₀ M)).2,
    (τ (⟨y z,Y z⟩ : TangentBundle I₀ M)).2)
  have hc' : ContinuousWithinAt c s a :=
    ((continuousAt_extChartAt p).comp_continuousWithinAt hc).prodMk (hx.2.prodMk hy.2)
  have h := (potential_pair_local hJ hw hφ p (c a) (mem_extChartAt_target p)).comp_continuousWithinAt hc'
  refine h.congr_of_eventuallyEq_of_mem ?_ ha
  have ho : IsOpen (extChartAt I₀ p).source := by simpa [mfld_simps] using (chartAt E p).open_source
  filter_upwards [hc (ho.mem_nhds (mem_extChartAt_source p))] with z hz
  exact (potential_pair_change hJ hφ p hz (X z) (Y z)).symm

end MAKH.Orbit

