module

public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import MAKH.GeoPathParallel
public import MAKH.GeoPathJacobi
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bound

@[expose] public section

noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.GeoPath

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {r : ℝ}


/-- A uniform curvature constant requiring no choice of coordinates. -/
def CurvatureBound (I : ModelWithCorners ℝ E H) (M : Type*) [MetricSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (K : ℝ) : Prop :=
  ∀ x : M, ∀ u v w : TangentSpace I x,
    ‖(leviCivitaConnection I M).curvatureTensor x u v w‖ ≤ K * ‖u‖ * ‖v‖ * ‖w‖

omit [IsRiemannianManifold I M] [I.Boundaryless] in
theorem curvature_bound [CompactSpace M] : ∃ K : ℝ, 0 < K ∧ CurvatureBound I M K := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨K,hK⟩ := CovariantDerivative.exists_norm_curvatureTensor_le_of_isCompact
    (I:=I) (M:=M) (V:=fun x : M ↦ TangentSpace I x) (F:=E) (by exact leviCivitaConnection I M)
    (isCompact_univ (X:=M))
  refine ⟨max 1 K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x u v w ↦ ?_⟩
  exact (hK x (mem_univ _) u v w).trans (by gcongr; exact le_max_right _ _)

theorem slope_estimate {f g h : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (h2 : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (h t) t)
    (h3 : ∀ t ∈ Icc (0:ℝ) 1, |h t| ≤ C) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |g t - (f 1 - f 0)| ≤ C ∧
      |f t - ((1-t) * f 0 + t * f 1)| ≤ C := by
  have hfc : ContinuousOn f (Icc (0:ℝ) 1) :=
    fun s hs ↦ (h1 s hs).continuousAt.continuousWithinAt
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one hfc
    fun s hs ↦ h1 s (Ioo_subset_Icc_self hs)
  rw [sub_zero, div_one] at he
  have hb (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : |g s - (f 1 - f 0)| ≤ C := by
    rw [← he, ← Real.norm_eq_abs]
    have ha : ‖s-u‖ ≤ (1:ℝ) := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hs.1,hs.2,hu.1,hu.2]
    exact ((convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv ↦ (h2 v hv).hasDerivWithinAt)
      (fun v hv ↦ by simpa only [Real.norm_eq_abs] using h3 v hv)
      (Ioo_subset_Icc_self hu) hs).trans (mul_le_of_le_one_right hC ha)
  refine ⟨hb t ht,?_⟩
  have hs := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v hv ↦ ((h1 v hv).sub ((hasDerivAt_id' v).mul_const (f 1 - f 0))).hasDerivWithinAt)
    (C:=C) (fun v hv ↦ by simpa only [Real.norm_eq_abs,one_mul] using hb v hv)
    (left_mem_Icc.mpr zero_le_one) ht
  simp only [Real.norm_eq_abs, Pi.sub_apply,sub_zero, zero_mul,abs_of_nonneg ht.1] at hs
  rw [show f t - ((1-t)*f 0+t*f 1) = f t - t * (f 1 - f 0) - f 0 by ring]
  exact hs.trans (mul_le_of_le_one_right hC ht.2)

variable {γ : ℝ → M} {x : M}
  {P : ∀ t, TangentSpace I x →ₗ[ℝ] TangentSpace I (γ t)}
  {V : ∀ t, TangentSpace I (γ t)} {S : Set ℝ}

omit [IsRiemannianManifold I M] [I.Boundaryless] in
theorem projection_slope (hP : Transport (I:=I) (x:=x) γ P)
    (hS : IsOpen S) (hsub : Icc (0:ℝ) 1 ⊆ S) (hV : IsJacobiFieldOn I γ V S)
    {K d m : ℝ} (hc : CurvatureBound I M K) (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hvel : ∀ t ∈ Icc (0:ℝ) 1, ‖curveVelocity I γ t‖ = d)
    (hmax : ∀ t ∈ Icc (0:ℝ) 1, ‖V t‖ ≤ m)
    (Z : TangentSpace I x) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let f := fun s ↦ inner ℝ (V s) (P s Z)
    let g := fun s ↦ inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V S s) (P s Z)
    |g t - (f 1 - f 0)| ≤ K * d^2 * m * ‖Z‖ ∧
      |f t - ((1-t) * f 0 + t * f 1)| ≤ K * d^2 * m * ‖Z‖ := by
  intro f g
  let W := fun s ↦ P s Z
  let h := fun s ↦ -inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ s) (V s)
      (curveVelocity I γ s) (curveVelocity I γ s)) (W s)
  have hW (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      MDifferentiableWithinAt 𝓘(ℝ) I.tangent
        (fun v ↦ TotalSpace.mk' E (γ v) (W v)) S s :=
    (((hP s hs).2 Z).1.mdifferentiableAt (by simp)).mdifferentiableWithinAt
  apply slope_estimate (h:=h) (by positivity) _ _ _ ht
  · intro s hs
    have hs' := hsub hs
    have h₁ := (isMetricCompatible_leviCivitaConnection (I:=I) (M:=M))
      |>.hasDerivWithinAt_inner_alongCurveWithin (hV.isGeodesicCurveOn.mdifferentiableOn s hs')
        (hV.differentiableWithinAt_sectionCoord hs')
        (differentiableWithinAt_sectionCoord γ W (hW s hs)
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ s)))
    rw [alongCurveWithin_of_mem_nhds _ _ W (hS.mem_nhds hs')] at h₁
    have hz : alongCurve (leviCivitaConnection I M) γ W s = 0 := ((hP s hs).2 Z).2
    rw [hz, inner_zero_right, add_zero] at h₁
    exact h₁.hasDerivAt (hS.mem_nhds hs')
  · intro s hs
    have hs' := hsub hs
    have h₂ := hV.hasDerivWithinAt_inner_alongCurveWithin (W:=W) hs' (hW s hs)
    have hz : alongCurve (leviCivitaConnection I M) γ W s = 0 := ((hP s hs).2 Z).2
    rw [alongCurveWithin_of_mem_nhds _ _ W (hS.mem_nhds hs'), hz, inner_zero_right, zero_sub,
      curveVelocityWithin_of_mem_nhds (hS.mem_nhds hs')] at h₂
    exact h₂.hasDerivAt (hS.mem_nhds hs')
  · intro s hs
    obtain ⟨U,hU⟩ := (hP s hs).1
    unfold h W
    rw [abs_neg, hU]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [U.norm_map]
    refine mul_le_mul_of_nonneg_right ((hc _ _ _ _).trans ?_) (norm_nonneg _)
    rw [hvel s hs]
    have hd := (norm_nonneg (curveVelocity I γ s)).trans_eq (hvel s hs)
    calc
      _ ≤ K * m * d * d := by gcongr; exact hmax s hs
      _ = _ := by ring

end MAKH.GeoPath
