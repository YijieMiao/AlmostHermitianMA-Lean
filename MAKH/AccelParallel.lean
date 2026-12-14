module
public import MAKH.AccelActual
public import MAKH.AccelLocal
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

def ChartBound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    (p : M) (A : ℝ) (y : M) : Prop :=
  y ∈ (extChartAt 𝓘(ℝ,E) p).source ∧
  ‖(trivializationAt E (TangentSpace 𝓘(ℝ,E)) p).continuousLinearMapAt ℝ y‖ ≤ A ∧
  ‖(trivializationAt E (TangentSpace 𝓘(ℝ,E)) p).symmL ℝ y‖ ≤ A ∧
  ‖localConnection E p y‖ ≤ A

theorem chart_bound (p : M) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ y in 𝓝 p, ChartBound E p A y := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=E)
    (V:=fun x : M ↦ TangentSpace I₀ x)
  obtain ⟨A,hA,h⟩ := coord_bounds (E:=E) p
  obtain ⟨B,_,hb⟩ := eventually_norm_symmL_trivializationAt_lt E (fun x : M ↦ TangentSpace I₀ x) p
  refine ⟨max A B,lt_max_of_lt_left hA,?_⟩
  filter_upwards [h,hb] with x hx hy
  exact ⟨hx.1,hx.2.1.trans (le_max_left _ _),hy.le.trans (le_max_right _ _),
    hx.2.2.trans (le_max_left _ _)⟩

theorem reverse_bound {p y : M} {A : ℝ} (hb : ChartBound E p A y)
    (Z : TangentSpace I₀ y) :
    ‖Z‖ ≤ A * ‖(trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ y Z‖ := by
  let e := trivializationAt E (TangentSpace I₀) p
  have ht : y ∈ e.baseSet := by simpa [e] using hb.1
  have h := (e.symmL ℝ y).le_opNorm (e.continuousLinearMapAt ℝ y Z)
  rw [e.symmL_continuousLinearMapAt ht] at h
  exact h.trans (mul_le_mul_of_nonneg_right hb.2.2.1 (norm_nonneg _))

theorem coord_transport {p x : M} {A : ℝ} (hA : 0 < A)
    (v : TangentSpace I₀ x)
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x v t)}
    (hc : Transport (I:=I₀) (x:=x) (maximalGeodesic I₀ M x v) P)
    (h0 : ∀ Z, P 0 Z = Z)
    (hi : Icc (0:ℝ) 1 ⊆ geodesicInterval I₀ M x v)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ChartBound E p A (maximalGeodesic I₀ M x v t))
    (Z : TangentSpace I₀ x) :
    let e := trivializationAt E (TangentSpace I₀) p
    ‖e.continuousLinearMapAt ℝ (maximalGeodesic I₀ M x v 1) (P 1 Z) -
        e.continuousLinearMapAt ℝ x Z‖ ≤ A^3 * ‖v‖ * ‖Z‖ := by
  intro e
  let γ := maximalGeodesic I₀ M x v
  let W := fun t => P t Z
  let w := sectionCoord ℝ (F:=E) (V:=TangentSpace I₀) γ W p
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt w (deriv w t) t ∧ ‖deriv w t‖ ≤ A^3 * ‖v‖ * ‖Z‖ := by
    obtain ⟨hs,hT,_,hΓ⟩ := hb t ht
    have hγ : MDifferentiableAt 𝓘(ℝ) I₀ γ t :=
      ((isGeodesicCurveOnFrom_maximalGeodesic x v).isGeodesicCurveOn.contMDiffAt_infty
        (isOpen_geodesicInterval.mem_nhds (hi ht))).mdifferentiableAt (by simp)
    obtain ⟨hW,hz⟩ := (hc t ht).2 Z
    have hd := parallel_coord_deriv p hs hγ W (hW.mdifferentiableAt (by simp)) hz
    have hc' := base_coord_deriv p hs hγ
    refine ⟨hd.differentiableAt.hasDerivAt,?_⟩
    unfold w
    rw [hd.deriv,hc'.deriv,sectionCoord_apply,norm_neg]
    have ht' (Y : TangentSpace I₀ (γ t)) :
        ‖e.continuousLinearMapAt ℝ (γ t) Y‖ ≤ A * ‖Y‖ :=
      ((e.continuousLinearMapAt ℝ (γ t)).le_opNorm Y).trans
        (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
    refine ((localConnection E p (γ t)).le_opNorm₂ _ _).trans ?_
    apply le_trans (mul_le_mul (mul_le_mul hΓ (ht' _) (norm_nonneg _) hA.le)
      (ht' _) (norm_nonneg _) (by positivity))
    have hspeed : ‖curveVelocity I₀ γ t‖ = ‖v‖ := norm_curveVelocity_maximalGeodesic (hi ht)
    rw [hspeed,show ‖W t‖ = ‖Z‖ from hc.norm ht Z]
    ring_nf
    exact le_rfl
  have hu := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (h t ht).1.hasDerivWithinAt) (fun t ht => (h t ht).2)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hstart {y : M} (Y : TangentSpace I₀ y) (hy : y = x) (he : Y = Z) :
      e.continuousLinearMapAt ℝ y Y = e.continuousLinearMapAt ℝ x Z := by
    subst y;rw [he]
  have hw0 : w 0 = e.continuousLinearMapAt ℝ x Z := by
    unfold w;rw [sectionCoord_apply]
    exact hstart _ (maximalGeodesic_zero _ _) (h0 Z)
  rw [hw0,sub_zero,norm_one,mul_one] at hu
  unfold w at hu
  rw [sectionCoord_apply] at hu
  exact hu

end MAKH.Accel
