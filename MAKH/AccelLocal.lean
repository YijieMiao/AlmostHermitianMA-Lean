module
public import MAKH.AccelExp
public import MAKH.AccelBound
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

local notation "A(" p ")" => form (extChartAt I₀ p ∘ geom E p) (coeff E p)

variable [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]

/-- Uniform two-point error in one fixed chart, including change of centre.
The leading linear map is chosen before the tilting field H. -/
theorem in_chart (p : M) {B : ℝ} (hB : 0 < B) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ q ∈ closedBall (extChartAt I₀ p p) ρ, ∀ X : E, ‖X‖ ≤ B →
      ∃ D : E →L[ℝ] E, ‖D‖ ≤ C ∧ ∀ v H : E, ‖v‖ ≤ ρ → ‖H‖ ≤ B →
        geom E p (q,v) ∈ (extChartAt I₀ p).source ∧
        ‖A(p) ((q,v),X,H)‖ ≤ C * ‖v‖ ∧
        ‖A(p) ((q,v),X,H) - D v‖ ≤ C * (‖v‖+‖H‖) * ‖v‖ := by
  let a := extChartAt I₀ p
  let x := (a p,(0:E))
  have hq : x.1 ∈ a.target := mem_extChartAt_target p
  have h₀ : geom E p x ∈ a.source := by
    rw [show x = (a p,(0:E)) from rfl,geom_zero]; exact a.map_target hq
  have he : ∀ᶠ z in 𝓝 x, z.1 ∈ a.target ∧ geom E p z ∈ a.source :=
    (continuousAt_fst.eventually (extChartAt_target_mem_nhds' hq)).and
      ((geom_smooth p hq).continuousAt.eventually
        ((isOpen_extChartAt_source (I:=I₀) p).mem_nhds h₀))
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp he
  let ρ := r/2
  let K := closedBall x ρ
  let J := closedBall (0:E × E) B
  have ha (z) (hz : z ∈ K) : z.1 ∈ a.target ∧ geom E p z ∈ a.source :=
    hh (closedBall_subset_ball (half_lt_self hr) hz)
  have hK : IsCompact (K ×ˢ J) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hv : Convex ℝ (K ×ˢ J) := (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hs (z) (hz : z ∈ K ×ˢ J) : ContDiffAt ℝ ∞ (A(p)) z := by
    obtain ⟨hs,ht⟩ := ha _ hz.1
    exact form_smooth (exp_smooth p hs ht) (coeff_smooth p hs) (coeff_smooth p (a.map_source ht))
  obtain ⟨C,hC,h⟩ := mixed_taylor hK hv hs
  refine ⟨ρ,C,half_pos hr,hC,?_⟩
  intro q hq X hX
  have km (v : E) (h : ‖v‖ ≤ ρ) : (q,v) ∈ K := by
    rw [show K = closedBall (a p,(0:E)) ρ from rfl,mem_closedBall,dist_eq_norm]
    simp only [Prod.mk_sub_mk,Prod.norm_def,sub_zero,max_le_iff]
    exact ⟨by simpa [dist_eq_norm,a] using mem_closedBall.mp hq,h⟩
  have jm (H : E) (h : ‖H‖ ≤ B) : (X,H) ∈ J :=
    mem_closedBall_zero_iff.mpr (by rw [Prod.norm_def,max_le_iff]; exact ⟨hX,h⟩)
  let z := ((q,(0:E)),X,(0:E))
  have k₀ := km 0 (by simpa using (half_pos hr).le)
  have hz : z ∈ K ×ˢ J := ⟨k₀,jm 0 (by simpa using hB.le)⟩
  let L := fderiv ℝ (A(p)) z
  let D := (L.comp (ContinuousLinearMap.inl ℝ (E × E) (E × E))).comp
    (ContinuousLinearMap.inr ℝ E E)
  have normAux (v : E) : ‖(((0:E),v),(0:E × E))‖ = ‖v‖ := by
    simp [Prod.norm_def]
  refine ⟨D,ContinuousLinearMap.opNorm_le_bound _ hC.le (fun v => ?_),?_⟩
  · change ‖L ((0,v),0)‖ ≤ C * ‖v‖
    exact (L.le_opNorm _).trans (by rw [normAux];exact mul_le_mul_of_nonneg_right (h z hz z hz z hz).1 (norm_nonneg _))
  intro v H hv hH
  obtain ⟨_,h1,h2⟩ := h ((q,0),X,H) ⟨k₀,jm H hH⟩ ((q,v),X,H) ⟨km v hv,jm H hH⟩ z hz
  have hzero := acceleration_zero p (ha _ k₀).1 X H
  simp only [Prod.mk_sub_mk,sub_self,sub_zero,hzero] at h1 h2
  refine ⟨(ha _ (km v hv)).2,?_,?_⟩
  · simpa [Prod.norm_def] using h1
  · have hl : max ‖v‖ ‖H‖ ≤ ‖v‖+‖H‖ :=
      max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl hC.le) (norm_nonneg v))
    simpa [z,Prod.norm_def,D,L] using h2

end MAKH.Accel
