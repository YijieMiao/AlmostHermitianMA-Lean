module

public import DiniEndpoint.ABFirst
public import MAKH.MaxBaseMetric
public import MAKH.OrbitCenterUniform
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Geodesic tests for the discrete comparison

The same geodesic gives the first loss and the one-sided comparison.
The second derivative is the covariant Hessian at every time, with no
restriction involving a normal radius.
-/

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter Topology
open scoped ContDiff Manifold
namespace MAKH.AB

set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 140000
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]
  {u v w q : M → ℝ} {x : M}

theorem full_segment (z : TangentSpace I x) (t : ℝ) :
    t ∈ geodesicInterval I M x z := by
  rw [(isGeodesicallyCompleteAt_of_completeSpace (I:=I) x).geodesicInterval_eq_univ z]
  exact mem_univ _

theorem path_regular (hu : ContMDiff I 𝓘(ℝ) ∞ u) (z : TangentSpace I x) :
    ContDiff ℝ ∞ (u ∘ maximalGeodesic I M x z) := by
  have he : u ∘ maximalGeodesic I M x z =
      OrbitCenter.base (I:=I) u x ∘ (fun s : ℝ => s • z) := by
    ext s
    simp only [Function.comp_apply,OrbitCenter.base,riemannianExp_smul]
  rw [he]
  exact (OrbitCenter.base_smooth hu x).comp (by fun_prop)

theorem path_jet (hu : ContMDiff I 𝓘(ℝ) ∞ u) (z : TangentSpace I x) (t : ℝ) :
    let γ := maximalGeodesic I M x z
    let Z := curveVelocity I γ t
    ‖Z‖ = ‖z‖ ∧ deriv (u ∘ γ) t = mvfderiv I u (γ t) Z ∧
      deriv (deriv (u ∘ γ)) t = hessian I u (γ t) Z Z := by
  intro γ Z
  refine ⟨norm_curveVelocity_maximalGeodesic (full_segment z t),?_⟩
  have he : u ∘ maximalGeodesic I M (γ t) Z = fun s => (u ∘ γ) (t+s) := by
    funext s
    dsimp only [Function.comp_apply,γ,Z]
    rw [maximalGeodesic_add (full_segment z t) (full_segment z (t+s)),
      curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds (full_segment z t))]
  have hd := GeoPath.along_geodesic (hu.of_le (by simp)) Z
  rw [he,show deriv (fun s => (u ∘ γ) (t+s)) = fun s => deriv (u ∘ γ) (t+s)
    from funext (deriv_comp_const_add _ _),deriv_comp_const_add,add_zero] at hd
  simpa only [add_zero] using hd

/-- A constant upper bound on the second derivative only on the open
segment suffices for the sharp coefficient one half. -/
theorem upper_unit {f : ℝ → ℝ} {B : ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, deriv (deriv f) t ≤ B) :
    f 1 - f 0 ≤ deriv f 0 + B / 2 := by
  have hdf := (contDiff_infty_iff_deriv.mp hf).2
  have hd (t : ℝ) := ((contDiff_infty_iff_deriv.mp hf).1 t).hasDerivAt
  have hd' (t : ℝ) := ((contDiff_infty_iff_deriv.mp hdf).1 t).hasDerivAt
  have ha : AntitoneOn (fun t => deriv f t - B*t) (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (hdf.continuous.sub (continuous_const.mul continuous_id)).continuousOn
      (f':=fun t => deriv (deriv f) t - B) (fun t _ => ?_) ?_
    · exact ((hd' t).sub (by simpa using (hasDerivAt_id' t).const_mul B :
        HasDerivAt (fun s => B*s) B t)).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun t ht => sub_nonpos.mpr (h t ht)
  have hb : AntitoneOn (fun t => f t - deriv f 0*t - B/2*t^2) (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (hf.continuous.sub (continuous_const.mul continuous_id) |>.sub
        (continuous_const.mul (continuous_id.pow 2))).continuousOn
      (f':=fun t => deriv f t - deriv f 0 - B/2*(2*t)) (fun t _ => ?_) ?_
    · apply HasDerivAt.hasDerivWithinAt
      refine ((hd t).sub ?_).sub ?_
      · simpa using (hasDerivAt_id' t).const_mul (deriv f 0)
      · simpa using ((hasDerivAt_id' t).pow 2).const_mul (B/2)
    · rw [interior_Icc]
      intro t ht
      have hh := ha (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self ht) ht.1.le
      dsimp at hh
      linarith
  have hh := hb (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  dsimp at hh
  linarith

theorem geodesic_upper (hu : ContMDiff I 𝓘(ℝ) ∞ u) (z : TangentSpace I x) {B : ℝ}
    (h : ∀ y, dist x y ≤ ‖z‖ → ∀ X : TangentSpace I y,
      hessian I u y X X ≤ B * ‖X‖^2) :
    u (riemannianExp I M x z) - u x ≤ mvfderiv I u x z + B * ‖z‖^2 / 2 := by
  have hg := upper_unit (B:=B*‖z‖^2) (path_regular hu z) (by
    intro t ht
    obtain ⟨hz,_,he⟩ := path_jet hu z t
    rw [he,← hz]
    apply h
    rw [← riemannianExp_smul]
    refine (dist_riemannianExp_le x _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le)
  rw [(GeoPath.along_geodesic (hu.of_le (by simp)) z).1] at hg
  simpa only [Function.comp_apply,maximalGeodesic_zero,riemannianExp_def] using hg

end MAKH.AB
