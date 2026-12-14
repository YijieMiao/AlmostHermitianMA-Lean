module
public import MAKH.MaxBaseChange
public import MAKH.MaxBaseChain
public import MAKH.GeoPathHessian

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace ContDiff Manifold Classical
namespace MAKH.Profile
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]

variable {φ W : M → ℝ} {K L C D ρ : ℝ}

/-- The actual first and second derivatives at the origin of a tangent
space. In particular the extremal K agrees with the covariant definition. -/
theorem normal_jet (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hW : ContMDiff I 𝓘(ℝ) ∞ W) (hw : ∀ y, 0 < W y) (x : M) (X : TangentSpace I x) :
    fderiv ℝ (tangentPotential I φ W x) 0 X = mvfderiv I φ x X / W x ∧
    Jet.d2 (tangentPotential I φ W x) 0 X X = hessian I φ x X X / W x := by
  let f := tangentPotential I φ W x
  let u := φ ∘ maximalGeodesic I M x X
  have hf : ContDiffAt ℝ 2 f 0 := ((tangent_smooth hφ hW hw x).of_le (by simp)).contDiffAt
  have he : (fun t : ℝ => f (0 + t • X)) = fun t => (u t - φ x)/W x := by
    funext t
    simp only [zero_add,f,tangentPotential,riemannianExp_smul,u,Function.comp_apply]
  have hd : deriv (fun t : ℝ => f (0 + t • X)) 0 = fderiv ℝ f 0 X := by
    have hl : HasDerivAt (fun t : ℝ => 0 + t • X) X 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const X).const_add 0
    exact ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).deriv
  have hd' := Chart.deriv_deriv_line hf X
  rw [he] at hd hd'
  have hg := GeoPath.along_geodesic (hφ.of_le (by simp)) X
  have he' : deriv (fun t => (u t - φ x)/W x) = fun t => deriv u t / W x := by
    funext t
    rw [deriv_div_const,deriv_sub_const]
  rw [he'] at hd hd'
  rw [deriv_div_const] at hd'
  exact ⟨hd.symm.trans (congrArg (· / W x) hg.1),hd'.symm.trans (congrArg (· / W x) hg.2)⟩

set_option maxHeartbeats 1300000 in
theorem normal_bounds (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hW : ContMDiff I 𝓘(ℝ) ∞ W) (hw : ∀ y, 0 < W y)
    (h1 : ∀ y, ‖fderiv ℝ (tangentPotential I φ W y) 0‖ ≤ L)
    (h2 : ∀ y, ‖Jet.d2 (tangentPotential I φ W y) 0‖ ≤ C*K)
    (hL : L ≤ K) (hD : 0 ≤ D)
    {x : M} {v : TangentSpace I x} (hc : NormalChange (I:=I) D x v)
    (hcomp : W (riemannianExp I M x v) ≤ 2 * W x) :
    ‖fderiv ℝ (tangentPotential I φ W x) v‖ ≤ 2 * (L*D) ∧
      ‖Jet.d2 (tangentPotential I φ W x) v‖ ≤ (2*(D+C*D*D))*K := by
  let y := riemannianExp I M x v
  obtain ⟨e,j,Q,hQ,h0,hQ₁,hQ₂,he⟩ := hc
  let u := tangentPotential I φ W x
  let w := e.symm v
  let f := tangentPotential I φ W y ∘ j
  let g := u ∘ e
  let α := W y / W x
  let β := (φ y - φ x)/W x
  have ha : |α| ≤ 2 := by
    rw [abs_of_pos (show 0 < α from div_pos (hw _) (hw _))]
    exact (div_le_iff₀ (hw x)).mpr hcomp
  have ht : g =ᶠ[𝓝 w] fun t => α • (f ∘ Q) t + β := by
    filter_upwards [he] with t ht
    simp only [g,u,f,α,β,Function.comp_apply,tangentPotential,ht,y,smul_eq_mul]
    have hy : W (riemannianExp I M x v) ≠ 0 := (hw _).ne'
    have hx := (hw x).ne'
    field_simp
    ring
  have hy := tangent_smooth hφ hW hw y
  have hf : ContDiffAt ℝ 2 f (Q w) :=
    ((hy.comp (j.toContinuousLinearEquiv.contDiff)).of_le (by simp)).contDiffAt
  have hfn := frame_bounds j hy (Q w)
  rw [h0,map_zero] at hfn
  have hf1 : ‖fderiv ℝ f (Q w)‖ ≤ L := by rw [h0]; exact hfn.1.trans_le (h1 y)
  have hf2 : ‖Jet.d2 f (Q w)‖ ≤ C*K := by rw [h0]; exact hfn.2.trans_le (h2 y)
  obtain ⟨hg₁,hg₂⟩ := recenter_bounds hf (hQ.of_le (by simp)) hQ₁ hQ₂ hf1 hf2 ha ht
  have hgn := frame_bounds e (tangent_smooth hφ hW hw x) w
  rw [show e w = v from e.apply_symm_apply _] at hgn
  refine ⟨hgn.1.symm.trans_le hg₁,hgn.2.symm.trans_le (hg₂.trans ?_)⟩
  linarith only [mul_le_mul_of_nonneg_right hL hD]

end MAKH.Profile
