module
public import MAKH.QuotientCore

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter Topology MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace Real
namespace MAKH.TwoPoint
open MAKH.Profile MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
local notation "I₀" => 𝓘(ℝ,E)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2800000

private theorem line_remainder {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ v, ‖v‖ ≤ 1 → ‖Jet.d2 f v‖ ≤ C)
    (v : V) (hv : ‖v‖ ≤ 1) :
    |f v - fderiv ℝ f 0 v| ≤ C * ‖v‖^2 := by
  let g := fun t => f t - fderiv ℝ f 0 t
  let s := closedBall (0:V) ‖v‖
  have hd : ∀ t ∈ s, HasFDerivWithinAt g (fderiv ℝ f t - fderiv ℝ f 0) s t :=
    fun t _ => (((hf.differentiable (by simp) t).hasFDerivAt).sub
        (fderiv ℝ f 0).hasFDerivAt).hasFDerivWithinAt
  have hu (t) (ht : t ∈ s) : ‖fderiv ℝ f t - fderiv ℝ f 0‖ ≤ C*‖v‖ := by
    have hh := mem_closedBall_zero_iff.mp ht
    simpa only [sub_zero] using (orbit_deriv_lip hf hb t 0 (hh.trans hv)
      (by simp)).trans (mul_le_mul_of_nonneg_left (by simpa using hh : ‖t-0‖ ≤ ‖v‖) hC)
  have h := (convex_closedBall (0:V) ‖v‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hd hu (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.mpr le_rfl)
  simpa [g,h0,Real.norm_eq_abs,pow_two,mul_assoc] using h

private theorem norm_ray {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (f : V →L[ℝ] ℝ) (hf : 0 < ‖f‖) :
    ∃ v : V, ‖v‖ = 1 ∧ f v = ‖f‖ := by
  let y := (InnerProductSpace.toDual ℝ V).symm f
  have h : ‖y‖ = ‖f‖ := LinearIsometryEquiv.norm_map _ _
  refine ⟨‖f‖⁻¹ • y,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),h,inv_mul_cancel₀ hf.ne']
  · have he : f y = ‖f‖^2 := by
      rw [← h,← real_inner_self_eq_norm_sq]
      symm;exact InnerProductSpace.toDual_symm_apply
    rw [map_smul,smul_eq_mul,he]
    field_simp

private theorem scaled_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : ℝ} (ha : 0 < a) {f g : V →L[ℝ] ℝ} (h : ∀ v, f v = g v / a) :
    ‖f‖ = ‖g‖ / a := by
  have he : f = a⁻¹ • g := by ext v; simp only [h,div_eq_inv_mul,smul_apply,smul_eq_mul]
  rw [he,norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]

private theorem uniform_cap {S V : Type*} [TopologicalSpace S] [CompactSpace S]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (G : S → V → ℝ) (hc : Continuous (fun p : S × V => Jet.d2 (G p.1) p.2)) :
    ∃ B : ℝ, ∀ z v, ‖v‖ ≤ 1 → ‖Jet.d2 (G z) v‖ ≤ B := by
  have hK : IsCompact ((univ : Set S) ×ˢ closedBall (0:V) 1) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  have hS := isCompact_sphere (0:V) 1
  have hf : Continuous (fun p : (S × V) × V × V => Jet.d2 (G p.1.1) p.1.2 p.2.1 p.2.2) :=
    ((hc.comp continuous_fst).clm_apply (continuous_fst.comp continuous_snd)).clm_apply
      (continuous_snd.comp continuous_snd)
  obtain ⟨B,hB⟩ := (hK.prod (hS.prod hS)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B 0,?_⟩
  intro z v hv
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (le_max_right _ _)
  intro a ha
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (le_max_right _ _)
  intro b hb
  exact (hB ((z,v),a,b) ⟨⟨trivial,mem_closedBall_zero_iff.mpr hv⟩,mem_sphere_zero_iff_norm.mpr ha,
    mem_sphere_zero_iff_norm.mpr hb⟩).trans (le_max_left _ _)

/-- Uniform two-sided Taylor test for a fixed potential. The coefficient
of the linear term is the actual maximum of the weighted differential. -/
theorem diagonal_bound [Nonempty M] {φ W : M → ℝ}
    (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ)
    (hW : ContMDiff I₀ 𝓘(ℝ) ∞ W) (hw : ∀ x, 0 < W x) :
    ∃ A C δ : ℝ, 0 ≤ A ∧ 0 < C ∧ 0 < δ ∧
      IsGreatest (Set.range (fun x => ‖mvfderiv I₀ φ x‖ / W x)) A ∧
      (∀ x y, dist x y < δ →
        (φ y - φ x)/W x ≤ (A+C*dist x y)*dist x y) ∧
      (0 < A → ∀ r ∈ Ioo 0 δ, ∃ x y, dist x y = r ∧
        (A-C*r)*r ≤ (φ y-φ x)/W x) := by
  obtain ⟨S,hS,hs,e,_,_,_,hc,hc'⟩ := compact_frame_coordinates hφ hW hw
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : Nonempty S := hs.nonempty
  let U := tangentPotential I₀ φ W
  let G := fun z : S => U z.val.2 ∘ e z
  let f := fun z : S => ‖fderiv ℝ (G z) 0‖
  have hf : Continuous f := (hc.comp (continuous_id.prodMk continuous_const)).norm
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuousOn
  obtain ⟨B,hB⟩ := uniform_cap G hc'
  let A := f z
  let C := max B 1
  have hC : 0 < C := lt_max_of_lt_right zero_lt_one
  have hU := tangent_smooth hφ hW hw
  have hnorm (x) : ‖fderiv ℝ (U x) 0‖ = ‖mvfderiv I₀ φ x‖ / W x :=
    scaled_norm (hw x) (fun v => (normal_jet hφ hW hw x v).1)
  have hfr (u : S) : f u = ‖fderiv ℝ (U u.val.2) 0‖ := by
    simpa only [map_zero] using (frame_bounds (e u) (hU _) 0).1
  have ha (x) : ‖fderiv ℝ (U x) 0‖ ≤ A := by
    obtain ⟨u,rfl⟩ := hs x
    exact (hfr u).symm.trans_le (hz (mem_univ u))
  have hcap (x) (v : TangentSpace I₀ x) (hv : ‖v‖ ≤ 1) : ‖Jet.d2 (U x) v‖ ≤ C := by
    obtain ⟨u,rfl⟩ := hs x
    obtain ⟨a,rfl⟩ := (e u).surjective v
    rw [← (frame_bounds (e u) (hU _) a).2]
    exact (hB u a (by simpa using hv)).trans (le_max_left _ _)
  have htest (x) (v : TangentSpace I₀ x) (hv : ‖v‖ ≤ 1) :=
    line_remainder (f:=U x) (hU _) (by simp [U,tangentPotential]) hC.le (hcap x) v hv
  obtain ⟨ρ,hρ,hn,_⟩ := exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog (I:=I₀) (M:=M)
  refine ⟨A,C,min ρ 1,norm_nonneg _,hC,lt_min hρ zero_lt_one,?_,?_,?_⟩
  · exact ⟨⟨z.val.2,((hfr z).trans (hnorm _)).symm⟩,by
      rintro _ ⟨x,rfl⟩
      exact (hnorm x).symm.trans_le (ha x)⟩
  · intro x y hd
    obtain ⟨hdρ,hd₁⟩ := lt_min_iff.mp hd
    let v := riemannianLog I₀ M x (ball 0 ρ) y
    have hv : ‖v‖ = dist x y := log_dist hn hdρ
    have he : riemannianExp I₀ M x v = y :=
      riemannianExp_riemannianLog ((hn x).mem_image_riemannianExp_ball subset_rfl hdρ)
    have ht := (abs_le.mp (htest x v (hv.trans_le hd₁.le))).2
    have hl : fderiv ℝ (U x) 0 v ≤ A*‖v‖ :=
      (le_abs_self _).trans (((fderiv ℝ (U x) 0).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _)))
    rw [show U x v = (φ y-φ x)/W x by unfold U tangentPotential;rw [he],hv] at ht
    rw [hv] at hl
    linarith only [ht,hl]
  · intro hA r hr
    let x := z.val.2
    have ha' : ‖fderiv ℝ (U x) 0‖ = A := (hfr z).symm
    obtain ⟨v,hv,he⟩ := norm_ray _ (hA.trans_eq ha'.symm)
    obtain ⟨hrρ,hr₁⟩ := lt_min_iff.mp hr.2
    have hn' : ‖r • v‖ = r := by rw [norm_smul,Real.norm_of_nonneg hr.1.le,hv,mul_one]
    have hd : dist x (riemannianExp I₀ M x (r • v)) = r :=
      ((hn x).dist_riemannianExp_eq_of_mem_ball subset_rfl
        (mem_ball_zero_iff.mpr (hn'.trans_lt hrρ))).trans hn'
    refine ⟨x,_,hd,?_⟩
    have ht := (abs_le.mp (htest x (r • v) (hn'.trans_le hr₁.le))).1
    rw [map_smul,he,ha',smul_eq_mul,hn'] at ht
    change (A-C*r)*r ≤ U x (r • v)
    linarith only [ht]

end MAKH.TwoPoint
