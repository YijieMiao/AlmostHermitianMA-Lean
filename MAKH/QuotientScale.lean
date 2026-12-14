module
public import MAKH.QuotientCore

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter Topology MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace Real
namespace MAKH.TwoPoint
open MAKH.Profile MAKH.GeoPath


/-- A concrete continuous positive nondecreasing extension of ψ₁.
No differentiated identity is used at the cutoff radius. -/
theorem cutoff_gauge {S : ℝ} {θ : ℝ → ℝ} (hS : 0 < S)
    (hc : ContinuousOn θ (Ioi 0)) (hi : IntegrableOn (fun t => θ t/t) (Ioc 0 S))
    (hθ : ∀ r ∈ Ioo 0 S, θ r ≤ 1) :
    let Ψ := cutoff (gaugePsi θ 1) S
    ContinuousOn Ψ (Ici 0) ∧ MonotoneOn Ψ (Ici 0) ∧ Ψ 0 = 0 ∧
      (∀ r, 0 < r → 0 < Ψ r) ∧ ∀ r ∈ Ioo 0 S, Ψ r = gaugePsi θ 1 r := by
  intro Ψ
  obtain ⟨h,h₀,_⟩ := gauge_bounds hS hi
  have hm : MonotoneOn (gaugePsi θ 1) (Icc 0 S) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) h
    · rw [interior_Icc]
      exact fun t ht => (gaugePsi_hasDerivAt hc hi _ ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(gaugePsi_hasDerivAt hc hi _ ht).deriv,Nat.cast_one]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr (hθ _ ht)) (gaugePsi_pos _ _ ht.1).le) ht.1.le
  have hv (r) (hr : r ∈ Ici (0:ℝ)) : min r S ∈ Icc 0 S := ⟨le_min hr hS.le,min_le_right _ _⟩
  refine ⟨h.comp ((continuous_id.min continuous_const).continuousOn) (fun _ hr => hv _ hr),
    fun _ hr _ ht hrt => hm (hv _ hr) (hv _ ht) (min_le_min_right _ hrt),
    by simp [Ψ,cutoff,min_eq_left hS.le,h₀],
    fun _ hr => gaugePsi_pos _ _ (lt_min hr hS),?_⟩
  exact fun _ hr => congrArg (gaugePsi θ 1) (min_eq_left hr.2.le)

theorem shrinking {X : Type*} [MetricSpace X] {φ W : ℕ → X → ℝ}
    {Ψ η : ℝ → ℝ} {m C : ℝ} (hm : 0 < m)
    (hw : ∀ i x, m ≤ W i x)
    (hC : ∀ i x y, φ i y - φ i x ≤ C)
    (hc : ∀ i x y, φ i y - φ i x ≤ η (dist x y))
    (hη : Tendsto η (𝓝[>] 0) (𝓝 0))
    (hΨ : MonotoneOn Ψ (Ici 0)) (hp : ∀ r, 0 < r → 0 < Ψ r)
    {x y : ℕ → X} (hxy : ∀ i, x i ≠ y i)
    (he : ∀ i, quotient (φ i) (W i) Ψ (x i) (y i) = optimalSlope (φ i) (W i) Ψ)
    (hL : Tendsto (fun i => optimalSlope (φ i) (W i) Ψ) atTop atTop) :
    Tendsto (fun i => dist (x i) (y i)) atTop (𝓝[>] 0) ∧
      Tendsto (fun i => φ i (y i)-φ i (x i)) atTop (𝓝 0) := by
  let L := fun i => optimalSlope (φ i) (W i) Ψ
  have hd i : 0 < dist (x i) (y i) := dist_pos.mpr (hxy i)
  have hD (i) : φ i (y i)-φ i (x i) = L i * (W i (x i) * Ψ (dist (x i) (y i))) :=
    (div_eq_iff (mul_pos (hm.trans_le (hw i _)) (hp _ (hd i))).ne').mp (he i)
  have ht : Tendsto (fun i => dist (x i) (y i)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr ?_,Eventually.of_forall hd⟩
    intro ε hε
    filter_upwards [hL.eventually (eventually_gt_atTop (C/(m*Ψ ε))),
      hL.eventually (eventually_gt_atTop 0)] with i h₁ h₂
    rw [Real.dist_eq,sub_zero,abs_of_pos (hd i)]
    by_contra! h
    have hlo := (div_lt_iff₀ (mul_pos hm (hp _ hε))).mp h₁
    have he' := mul_le_mul_of_nonneg_left
      (mul_le_mul (hw i (x i)) (hΨ hε.le (hd i).le h) (hp _ hε).le (hm.trans_le (hw i _)).le) h₂.le
    exact hlo.not_ge (he'.trans ((hD i).symm.trans_le (hC i _ _)))
  refine ⟨ht,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hη.comp ht)
    ?_ (Eventually.of_forall (fun i => hc i _ _))⟩
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with i h
  rw [hD]
  exact (mul_pos h (mul_pos (hm.trans_le (hw i _)) (hp _ (hd i)))).le

end MAKH.TwoPoint
