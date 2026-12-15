module
public import DiniEndpoint.ABAUXComparison
/-!
# Stability of the upper Hessian constraint under compactness

Only the finite coordinate cover in the compactness theorem is needed.
No uniform bounds on derivatives of the moving eigenvectors are used.
-/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath Intrinsic MAKH.Riemannian TraceForward
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {u : M → ℝ} {V : ℕ → M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)

private theorem one_chart (p : M) {K : Set E}
    (hK : IsCompact K) (hsub : K ⊆ (chartAt E p).target)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hs : ∀ i, ContMDiff I₀ 𝓘(ℝ) ∞ (V i))
    (h₁ : TendstoUniformlyOn (fun i => fderiv ℝ (localPotential E (V i) p))
      (fderiv ℝ (localPotential E u p)) atTop (interior K))
    (h₂ : TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (localPotential E (V i) p)))
      (fderiv ℝ (fderiv ℝ (localPotential E u p))) atTop (interior K))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ z ∈ interior K,
      ∀ X : TangentSpace I₀ ((extChartAt I₀ p).symm z), ‖X‖ = 1 →
        |hessian I₀ (V i) ((extChartAt I₀ p).symm z) X X -
          hessian I₀ u ((extChartAt I₀ p).symm z) X X| ≤ ε := by
  have ht : K ⊆ (extChartAt I₀ p).target := by simpa [mfld_simps] using hsub
  obtain ⟨C,hC,hc⟩ := chart_bounds p hK ht
  let δ := ε/(C*C+C*C*C)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h₁ δ hd,
    (Metric.tendstoUniformlyOn_iff (α:=E →L[ℝ] E →L[ℝ] ℝ)).mp h₂ δ hd] with i h₁' h₂' z hz X hX
  have hz' := ht (interior_subset hz)
  obtain ⟨Y,rfl⟩ := (chartTangent_invertible p hz').surjective X
  obtain ⟨hΓ,_,hw⟩ := hc z (interior_subset hz)
  have hy := hw Y hX
  let Γ := Chart.christoffel (chartMetric p) z
  let g := localPotential E (V i) p
  let f := localPotential E u p
  have hd1 : ‖fderiv ℝ g z-fderiv ℝ f z‖ ≤ δ := by
    rw [← dist_eq_norm_sub,dist_comm]
    exact (h₁' z hz).le
  have hd2 : ‖fderiv ℝ (fderiv ℝ g) z-fderiv ℝ (fderiv ℝ f) z‖ ≤ δ := by
    exact (dist_eq_norm_sub (fderiv ℝ (fderiv ℝ g) z) (fderiv ℝ (fderiv ℝ f) z)).symm.le.trans
      ((dist_comm _ _).le.trans (h₂' z hz).le)
  have hb : |fderiv ℝ (fderiv ℝ g) z Y Y - fderiv ℝ (fderiv ℝ f) z Y Y| ≤ δ*C*C := by
    rw [← Real.norm_eq_abs,← _root_.sub_apply,← _root_.sub_apply]
    exact ((fderiv ℝ (fderiv ℝ g) z - fderiv ℝ (fderiv ℝ f) z).le_opNorm₂ Y Y).trans
      (mul_le_mul (mul_le_mul hd2 hy (norm_nonneg _) hd.le) hy (norm_nonneg _) (by positivity))
  have ha : |fderiv ℝ g z (Γ Y Y) - fderiv ℝ f z (Γ Y Y)| ≤ δ*(C*C*C) := by
    rw [← Real.norm_eq_abs,← _root_.sub_apply]
    exact ((fderiv ℝ g z - fderiv ℝ f z).le_opNorm _).trans (mul_le_mul hd1
      ((Γ.le_opNorm₂ Y Y).trans (mul_le_mul
        (mul_le_mul hΓ hy (norm_nonneg _) hC.le) hy (norm_nonneg _) (by positivity)))
      (norm_nonneg _) hd.le)
  rw [← chart_hessian ((hs i).of_le (by simp)) p hz',
    ← chart_hessian (hu.of_le (by simp)) p hz',Chart.realHessian,Chart.realHessian,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add hb ha).trans_eq ?_)
  rw [mul_assoc,← mul_add]
  exact div_mul_cancel₀ _ (by positivity)

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [Nonempty M] [NeZero (finrank ℝ E)]

theorem top_limit {ι : Type*} [Finite ι] {p : ι → M} {K : ι → Set E}
    (hK : CoordinateCover p K) (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u)
    (hs : ∀ i, ContMDiff I₀ 𝓘(ℝ) ∞ (V i)) (hc : ChartConvergence p K V u) :
    Tendsto (fun i => topScale E (V i)) atTop (𝓝 (topScale E u)) := by
  obtain ⟨⟨x,X,hX,hx⟩,hm⟩ := top_attained hu
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h : ∀ᶠ i in atTop, ∀ y (Y : TangentSpace I₀ y), ‖Y‖ = 1 →
      |hessian I₀ (V i) y Y Y-hessian I₀ u y Y Y| ≤ ε/2 := by
    have h' := eventually_all.mpr (fun a => one_chart (p a) (hK.1 a) (hK.2.2.1 a)
      hu hs (hc.2 a).1 (hc.2 a).2 (half_pos hε))
    filter_upwards [h'] with i hi y
    obtain ⟨a,ha,hy⟩ := hK.2.2.2 y
    have hz := hi a _ hy
    rw [show (extChartAt I₀ (p a)).symm (chartAt E (p a) y) = y from
      (chartAt E (p a)).left_inv ha] at hz
    exact hz
  filter_upwards [h] with i hi
  obtain ⟨⟨y,Y,hY,hy⟩,hm'⟩ := top_attained (hs i)
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [hε,hx,hm' x X hX,(abs_le.mp (hi x X hX)).1],
    by linarith only [hε,hy,hm y Y hY,(abs_le.mp (hi y Y hY)).2]⟩

omit [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [Nonempty M] [NeZero (finrank ℝ E)] in
theorem top_translate (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (c : ℝ) :
    topScale E (fun x => u x-c) = topScale E u := by
  have h (y) (Y : TangentSpace I₀ y) :
      hessian I₀ (fun x => u x-c) y Y Y = hessian I₀ u y Y Y := by
    rw [← (along_geodesic ((hu.sub (contMDiff_const (c:=c))).of_le (by simp)) Y).2,
      ← (along_geodesic (hu.of_le (by simp)) Y).2]
    change deriv (deriv (fun t => (u ∘ maximalGeodesic I₀ M y Y) t-c)) 0 = _
    rw [deriv_sub_const_fun]
  unfold topScale hessianValues
  simp only [h]

end MAKH.AB.Auxiliary
