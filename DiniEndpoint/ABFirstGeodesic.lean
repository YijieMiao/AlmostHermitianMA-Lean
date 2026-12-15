module

public import DiniEndpoint.ABAttain

/-!
# First refinement on a fixed manifold

The bound on the second derivatives of the approximating functions
is one-sided. No convergence of those derivatives is used.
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

variable {K : ℝ} {p : ℕ} {Y : ℕ → ℕ → ℝ}

theorem gradient_test (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    {B η : ℝ} (hcl : ∀ y, |v y-u y| ≤ η)
    (hH : ∀ y (X : TangentSpace I y), hessian I v y X X ≤ B * ‖X‖^2)
    (hH' : ∀ y (X : TangentSpace I y), -(B * ‖X‖^2) ≤ hessian I u y X X)
    {s : ℝ} (hs : 0 < s) (X : TangentSpace I x) (hX : ‖X‖ = 1) :
    |mvfderiv I v x X - mvfderiv I u x X| ≤ 2*η/s+B*s := by
  have one (Z : TangentSpace I x) (hZ : ‖Z‖ = 1) :
      mvfderiv I u x Z - mvfderiv I v x Z ≤ 2*η/s+B*s := by
    have hv' := geodesic_upper hv (s • Z) (fun y _ => hH y)
    have hu' := geodesic_upper (u:=-u) hu.neg (s • Z) (B:=B) (by
      intro y _ T
      have ht := hessian_smul I (-1) (hu.of_le (by simp)) y T T
      simp only [neg_one_smul,neg_one_mul] at ht
      rw [ht]
      linarith only [hH' y T])
    have he : mvfderiv I (-u) x Z = -mvfderiv I u x Z := by
      rw [mvfderiv_neg]
      rfl
    simp only [map_smul,smul_eq_mul,he,norm_smul,hZ,mul_one,
      Real.norm_of_nonneg hs.le,Pi.neg_apply] at hv' hu'
    rw [← sub_le_iff_le_add,le_div_iff₀ hs]
    linarith only [hv',hu',(abs_le.mp (hcl x)).2,
      (abs_le.mp (hcl (riemannianExp I M x (s • Z)))).1]
  have hn := one (-X) (by simpa using hX)
  rw [map_neg,map_neg] at hn
  exact abs_le.mpr ⟨by linarith only [one X hX],by linarith only [hn]⟩

theorem first_gradients {U : ℕ → M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hs : ∀ᶠ N in atTop, ContMDiff I 𝓘(ℝ) ∞ (U N))
    (hc : TendstoUniformly U u atTop) {B : ℝ} (hB : 0 < B)
    (hlo : ∀ y (X : TangentSpace I y), -(B * ‖X‖^2) ≤ hessian I u y X X)
    (hhi : ∀ᶠ N in atTop, ∀ y (X : TangentSpace I y), hessian I (U N) y X X ≤ B * ‖X‖^2)
    (X : TangentSpace I x) (hX : ‖X‖ = 1) :
    Tendsto (fun N => mvfderiv I (U N) x X) atTop (𝓝 (mvfderiv I u x X)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let s := ε/(2*B)
  have hp : 0 < s := by unfold s; positivity
  filter_upwards [hs,hhi,Metric.tendstoUniformly_iff.mp hc (ε*s/8) (by positivity)]
    with N hN hn hc'
  rw [Real.dist_eq]
  refine (gradient_test hN hu (η:=ε*s/8) ?_ hn hlo hp X hX).trans_lt ?_
  · intro y
    have ht := (hc' y).le
    rw [dist_comm, Real.dist_eq] at ht
    exact ht
  · rw [show 2*(ε*s/8)/s = ε/4 by field_simp; ring,
      show B*s = ε/2 by dsimp [s]; field_simp]
    linarith

theorem first_from_geodesic {U Q : ℕ → M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hs : ∀ᶠ N in atTop, ContMDiff I 𝓘(ℝ) ∞ (U N))
    (hc : TendstoUniformly U u atTop) {B : ℝ} (hB : 0 < B)
    (hlo : ∀ y (X : TangentSpace I y), -(B * ‖X‖^2) ≤ hessian I u y X X)
    (hhi : ∀ᶠ N in atTop, ∀ y (X : TangentSpace I y), hessian I (U N) y X X ≤ B * ‖X‖^2)
    (hq : Continuous q) (ht : TendstoUniformly Q q atTop)
    (X : TangentSpace I x) (hX : ‖X‖ = 1)
    (hy : ∀ᶠ N in atTop, Y N 0 = score p K u q x X)
    (hmax : ∀ᶠ N in atTop, ∀ y (Z : TangentSpace I y), ‖Z‖ = 1 →
      score p K (U N) (Q N) y Z ≤ Y N 1) :
    FirstStep p Y := by
  let γ := maximalGeodesic I M x X
  let f := fun (w : M → ℝ) (s : ℝ) => deriv (w ∘ γ) s / K
  have reg {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) :
      Differentiable ℝ (deriv (w ∘ γ)) :=
    (contDiff_infty_iff_deriv.mp (path_regular hw X)).2.differentiable (by simp)
  refine ⟨1,hessian I u x X X/K,q x,f u,fun N => f (U N),fun N => Q N ∘ γ,
    one_pos,?_,hy,?_,?_,?_⟩
  · have h := ((reg hu 0).hasDerivAt.div_const K)
    rw [(GeoPath.along_geodesic (hu.of_le (by simp)) X).2] at h
    exact h
  · intro t _
    obtain ⟨ht',hd,_⟩ := path_jet hu X t
    have hlim := first_gradients hu hs hc hB hlo hhi _ (ht'.trans hX)
    unfold f
    rw [hd]
    refine (hlim.div_const K).congr' ?_
    filter_upwards [hs] with N hN
    exact congrArg (· / K) (path_jet hN X t).2.1.symm
  · intro ε hε
    obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp (hq.continuousAt (x:=x)) (ε/2)
      (half_pos hε)
    refine ⟨δ,hδ,?_⟩
    filter_upwards [Metric.tendstoUniformly_iff.mp ht (ε/2) (half_pos hε)] with N hn
    intro t h
    have hd : dist (γ t) x < δ := by
      unfold γ
      rw [dist_comm,← riemannianExp_smul]
      refine (dist_riemannianExp_le x _).trans_lt ?_
      rw [norm_smul,Real.norm_of_nonneg h.1.le,hX,mul_one]
      exact h.2
    exact (dist_triangle _ (q (γ t)) _).trans_lt
      (by rw [Function.comp_apply,dist_comm (Q N (γ t))]; linarith only [hn (γ t),hclose hd])
  · filter_upwards [hs,hmax] with N hN hm
    have h := (reg hN).div_const K
    refine ⟨h.continuous.continuousOn,h.differentiableOn,?_⟩
    intro t _
    obtain ⟨hn,_,hd⟩ := path_jet hN X t
    unfold f
    rw [deriv_div_const,hd]
    exact hm _ _ (hn.trans hX)

end MAKH.AB
