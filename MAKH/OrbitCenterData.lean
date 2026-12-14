module

public import MAKH.OrbitCenterMaximum

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace ContDiff Manifold Classical
namespace MAKH.OrbitCenter
open Profile Paired

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable [IsRiemannianManifold I M] [CompactSpace M]
  {φ w : M → ℝ} {θ : ℝ → ℝ} {x : M} {h : ℝ → TangentSpace I x}
  {m B r R ρ δ : ℝ} {F : Frame (I:=I) x}

/-- Smoothness of the actual quadratic gauge at every positive cost
radius, including its two signed logarithmic slopes p and q. -/
theorem quadratic_gauge (hr : r ∈ Ioo 0 R) (hs : ContDiffOn ℝ ∞ θ (Ioi 0))
    (hθ : Monotone θ) (hi : IntegrableOn (fun t => θ t / t) (Ioc 0 R)) :
    let ψ := gaugePsi θ 2
    let p := fun t => 2 - θ t
    let q := r * deriv p r
    ContDiffAt ℝ ∞ ψ r ∧ 0 < ψ r ∧ p r = r * deriv ψ r / ψ r ∧
      q + p r ^ 2 - p r = r ^ 2 * deriv (deriv ψ) r / ψ r ∧
      q = -r * deriv θ r ∧ q ≤ 0 := by
  intro ψ p q
  have hI : ContDiffOn ℝ ∞ (gaugeI θ) (Ioo 0 R) := by
    have he (t : ℝ) (ht : t ∈ Ioo 0 R) := gaugeI_hasDerivAt hs.continuousOn hi ht
    refine (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mpr
      ⟨fun t ht => (he t ht).differentiableAt.differentiableWithinAt,?_⟩
    exact ((hs.mono Ioo_subset_Ioi_self).div contDiffOn_id
      (fun _ h => h.1.ne')).congr (fun t ht => (he t ht).deriv)
  have hψ : ContDiffAt ℝ ∞ ψ r := isOpen_Ioo.contDiffOn_iff.mp
    ((contDiffOn_id.pow 2).mul hI.neg.exp) hr
  have hdiff := hs.differentiableOn (by simp)
  let P := fun t => t * deriv ψ t / ψ t
  have he : P =ᶠ[𝓝 r] p := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    simpa only [Nat.cast_ofNat] using (gauge_pq hdiff hθ hi 2 ht).1
  have hq := (gauge_pq hdiff hθ hi 2 hr).2
  change r^2 * deriv (deriv ψ) r / ψ r = r * deriv P r + P r ^ 2 - P r ∧
    r * deriv P r ≤ 0 at hq
  rw [he.deriv_eq,he.self_of_nhds] at hq
  refine ⟨hψ,gaugePsi_pos θ 2 hr.1,he.self_of_nhds.symm,hq.1.symm,?_,hq.2⟩
  have ht := hdiff.differentiableAt (Ioi_mem_nhds hr.1)
  unfold q p
  rw [(ht.hasDerivAt.const_sub 2).deriv, mul_neg, neg_mul]

/-- All entries of the variation data come from the actual geometry,
weight, gauge and profile. No extremality assumption is needed here. -/
theorem data (hF : SmoothFrame δ F) (hd : 0 < δ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    (hh : ContinuousOn h Paired.segment) (hb : ∀ z ∈ Paired.segment, ‖h z‖ ≤ δ/2)
    (hz : (∫ z,h z ∂intervalLaw) = 0) (hr : r ∈ Ioo 0 R)
    (hc : cost intervalLaw id B h = r^2) (hs : ContDiffOn ℝ ∞ θ (Ioi 0)) (hθ : Monotone θ)
    (hi : IntegrableOn (fun t => θ t/t) (Ioc 0 R)) :
    Data m δ B r (2-θ r) (r * deriv (fun t => 2 - θ t) r)
      (m * Real.exp (w x) * Real.exp (-gaugeI θ r))
      (base (I:=I) φ x) (base (I:=I) w x) (endpoint φ F) (gaugePsi θ 2) h := by
  obtain ⟨hψ,hpos,hp,hq,_,_⟩ := quadratic_gauge hr hs hθ hi
  refine ⟨hd,hh,hb,hz,hr.1,hc,((base_smooth hw x).contDiffAt).of_le (by simp),
    ((base_smooth hφ x).contDiffAt).of_le (by simp),?_,hψ.of_le (by simp),hpos,hp,hq,?_⟩
  · intro X hX v _
    exact (endpoint_smooth hF hφ X hX v).of_le (by simp)
  · rw [base_zero,gaugePsi]
    ring

end MAKH.OrbitCenter
