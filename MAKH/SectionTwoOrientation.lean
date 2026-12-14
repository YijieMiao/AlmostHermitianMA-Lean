module

public import MAKH.SectionTwoNormalization
public import MAKH.KahlerMassBalance

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti TauCeti.Manifold Set Filter MeasureTheory Module
open MAKH.AH MAKH.Intrinsic MAKH.ExteriorForms MAKH.Abp
open _root_.Riemannian.Tensor
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.KahlerMass
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 780000

/-- A positive form contributes exactly its absolute coordinate coefficient.
The Jacobian calculation adapts Tau Ceti, Positivity.lean, Apache 2.0,
Copyright (c) 2026 The Tau Ceti contributors. -/
theorem signed_form_absolute {k : ℕ} [NeZero k]
    (l : TauCeti.Manifold.OrientationLift I₀ M (Fin k)) (φ : RoughForm I₀ M ℝ k)
    (hφ : ∀ x (c : Module.Basis (Fin k) ℝ (TangentSpace I₀ x)),
      c.orientation = l.orientationAt x → 0 ≤ φ x c)
    (b : Module.Basis (Fin k) ℝ E) {a x : M} (hx : x ∈ (extChartAt I₀ a).source) :
    (Orientation.signBasis l.modelOrientation b : ℝ) *
      φ.signedInChartAt b a (fun z ↦ l.signAt a z) (extChartAt I₀ a x) =
    |φ.inChartAt a (extChartAt I₀ a x) b| := by
  let c : Module.Basis (Fin k) ℝ (TangentSpace I₀ x) := b.adjustToOrientation (l.orientationAt x)
  have hc : c.orientation = l.orientationAt x := b.orientation_adjustToOrientation _
  have ha : x ∈ (chartAt E a).source := by rwa [extChartAt_source] at hx
  let D := fderivWithin ℝ (extChartAt I₀ x ∘ (extChartAt I₀ a).symm)
    (range (I₀ : E → E)) (extChartAt I₀ a x)
  have hD : 0 < (l.signAt a x : ℝ) * (l.signAt x x : ℝ) * D.toLinearMap.det := by
    rw [l.signAt_of_mem ha, l.signAt_of_mem (mem_chart_source E x)]
    exact l.compatible a x x ha (mem_chart_source E x)
  have he := φ.inChartAt_apply_basis_eq_det_mul b ((extChartAt I₀ a).map_source hx)
    (x := x) (by rw [(extChartAt I₀ a).left_inv hx]; exact mem_extChartAt_source x)
  rw [(extChartAt I₀ a).left_inv hx, RoughForm.inChartAt_chart_apply φ x
    (mem_extChartAt_source x)] at he
  simp only [tangentCoordChange_self (mem_extChartAt_source x)] at he
  have hs : (Orientation.signBasis (l.orientationAt x) b : ℝ) * φ x b = |c.det b| * φ x c := by
    have h := (φ x).toAlternatingMap.signBasis_mul_apply_eq_abs_det_mul c b
    rw [hc] at h
    exact h
  rw [l.signBasis_orientationAt b x, Units.val_mul, Int.cast_mul] at hs
  have hsq : (l.signAt x x : ℝ) * l.signAt x x = 1 := by
    exact_mod_cast Int.isUnit_mul_self (l.signAt x x).isUnit
  have hnn : 0 ≤ (Orientation.signBasis l.modelOrientation b : ℝ) *
      φ.signedInChartAt b a (fun z ↦ l.signAt a z) (extChartAt I₀ a x) := by
    refine le_trans (mul_nonneg hD.le (mul_nonneg (abs_nonneg (c.det b)) (hφ x c hc))) (le_of_eq ?_)
    rw [RoughForm.signedInChartAt_apply_of_mem_source _ _ _ _ hx, he, ← hs]
    linear_combination
      ((Orientation.signBasis l.modelOrientation b : ℝ) * l.signAt a x * D.toLinearMap.det *
        φ x b) * hsq
  have hunit (s : ℤˣ) : |(s : ℝ)| = 1 := by
    exact_mod_cast Int.isUnit_iff_abs_eq.mp s.isUnit
  rw [← abs_of_nonneg hnn, RoughForm.signedInChartAt_apply_of_mem_source _ _ _ _ hx,
    abs_mul,abs_mul,hunit,hunit,one_mul,one_mul]

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    {J : EndField E M} {ωg : TwoField E M} {n : ℕ}

theorem topForm_coeff (hd : finrank ℝ E = 2*n) (hw : IsPositiveForm J ωg)
    (f : M → ℝ) (a x : M) (hx : x ∈ (extChartAt I₀ a).source) :
    let σ := finCongr hd
    let b := (finBasis ℝ E).reindex σ
    let φ : RoughForm I₀ M ℝ (2*n) := fun y => f y • ((back hw).wedgePow n).1 y
    φ.inChartAt a (extChartAt I₀ a x) b =
      f x * wedgeEval (fun i => chartLocalFrame (I:=I₀) a (σ.symm i) x)
        (realWedge (ωg x) (hw.2.1 x) ^ n) := by
  intro σ b φ
  have hform : ∀ X Y, background ωg x ![X,Y] = ωg x X Y :=
    fun X Y => alternating_apply (E:=E) (ωg x) (hw.2.1 x) ![X,Y]
  have he (i : Fin (2*n)) : tangentCoordChange I₀ a x x (b i) =
      chartLocalFrame (I:=I₀) a (σ.symm i) x := by
    have hx' : x ∈ (chartAt E a).source := by rwa [extChartAt_source] at hx
    rw [chartLocalFrame_eq_symmL,TangentBundle.symmL_trivializationAt_eq_core hx']
    simp only [b,Module.Basis.reindex_apply]
    rfl
  rw [RoughForm.inChartAt_chart_apply _ _ hx]
  simp only [he,φ,ContinuousAlternatingMap.smul_apply,smul_eq_mul,SmoothForm.wedgePow_apply]
  change f x * (background ωg x).wedgePow n _ = _
  rw [← forms_realWedge (hw.2.1 x) hform, forms_pow, forms_apply]

end MAKH.KahlerMass
