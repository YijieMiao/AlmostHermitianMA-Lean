module
public import DiniEndpoint.ABAUXKernel
public import MAKH.MollifyMetric
public import MAKH.TraceForwardMetric
/-!
# Regularization on a coordinate neighborhood

The factor measuring distortion of the inverse chart enters in the radius
of the convolution. The error is measured at the original intrinsic scale.
-/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Metric Module TauCeti.Manifold
open MAKH.Riemannian MAKH.AH MAKH.GeoPath MAKH.TwoPoint MAKH.TraceForward
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency false

private theorem chart_jet_bound (p : M) {K : Set E} (hK : IsCompact K)
    (hsub : K ⊆ (extChartAt I₀ p).target) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ u : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ u →
      ∀ z ∈ K, ∀ (g : E → ℝ), localPotential E u p =ᶠ[𝓝 z] g →
      ∀ δ A : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ A →
        δ*‖fderiv ℝ g z‖ ≤ A → δ^2*‖fderiv ℝ (fderiv ℝ g) z‖ ≤ A →
        ∀ X : TangentSpace I₀ ((extChartAt I₀ p).symm z), ‖X‖ = 1 →
          δ*|mvfderiv I₀ u ((extChartAt I₀ p).symm z) X| ≤ L*A ∧
          δ^2*|hessian I₀ u ((extChartAt I₀ p).symm z) X X| ≤ L*A := by
  obtain ⟨C,hC,hc⟩ := chart_bounds p hK hsub
  refine ⟨1+C+C*C+C*C*C,by nlinarith [show 0 < C*C*C by positivity],?_⟩
  intro u hu z hz g heg δ A hd h1 hA hD hH X hX
  obtain ⟨Y,rfl⟩ := (chartTangent_invertible p (hsub hz)).surjective X
  obtain ⟨hΓ,_,hw⟩ := hc z hz
  have hy := hw Y hX
  have hu' := hu.of_le (show (2:WithTop ℕ∞) ≤ ∞ by simp)
  let Γ := Chart.christoffel (chartMetric p) z
  have hD' (Z : E) : δ*|fderiv ℝ g z Z| ≤ A*‖Z‖ := by
    rw [← Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left ((fderiv ℝ g z).le_opNorm _) hd.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hD (norm_nonneg _)
  have hH' : δ^2*|fderiv ℝ (fderiv ℝ g) z Y Y| ≤ A*C*C := by
    rw [← Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left
      ((fderiv ℝ (fderiv ℝ g) z).le_opNorm₂ Y Y) (sq_nonneg _)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul (mul_le_mul hH hy (norm_nonneg _) hA) hy (norm_nonneg _) (by positivity)
  have h₃ : δ^2*|fderiv ℝ g z (Γ Y Y)| ≤ A*(C*C*C) := by
    rw [sq,mul_assoc]
    refine (mul_le_of_le_one_left (by positivity) h1).trans ((hD' _).trans ?_)
    apply mul_le_mul_of_nonneg_left _ hA
    exact (Γ.le_opNorm₂ _ _).trans (mul_le_mul
      (mul_le_mul hΓ hy (norm_nonneg _) hC.le) hy (norm_nonneg _) (by positivity))
  constructor
  · rw [← chart_deriv hu' p (hsub hz),heg.fderiv_eq]
    refine (hD' Y).trans ((mul_le_mul_of_nonneg_left hy hA).trans ?_)
    rw [mul_comm A]
    exact mul_le_mul_of_nonneg_right (by nlinarith [show 0 < C*C*C by positivity]) hA
  · rw [← chart_hessian hu' p (hsub hz)]
    unfold Chart.realHessian
    rw [(heg.fderiv (𝕜:=ℝ)).fderiv_eq,heg.fderiv_eq]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg _)).trans ?_
    rw [mul_add]
    exact (add_le_add hH' h₃).trans (by nlinarith [mul_nonneg hA hC.le])


variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]

/-- The approximation is smooth globally. Its value and derivatives are
estimated on a neighborhood fixed before choosing either data or scale. -/
theorem local_average (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] (x : M) :
    ∃ (W : Set M) (r D : ℝ), IsOpen W ∧ x ∈ W ∧ 0 < r ∧ 1 ≤ D ∧
      ∀ F : M → ℝ, Continuous F → ∀ s m : ℝ, s ∈ Ioc 0 r → 0 ≤ m →
      (∀ y z, dist y z ≤ s → |F y-F z| ≤ m) →
      ∃ u : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ u ∧
        ∀ y ∈ W, |u y-F y| ≤ D*m ∧
          ∀ X : TangentSpace 𝓘(ℝ,E) y, ‖X‖ = 1 →
            s*|mvfderiv 𝓘(ℝ,E) u y X| ≤ D*m ∧ s^2*|hessian 𝓘(ℝ,E) u y X X| ≤ D*m := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=𝓘(ℝ,E)) (n:=∞) (F:=E)
      (V:=fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)
  obtain ⟨K,hK,_,V,hV,hback⟩ := Mollify.riemannian_chart_distance (E:=E) x
  have hk : 0 < K := zero_lt_one.trans_le hK
  let c := chartAt E x
  have hcx : x ∈ c.source := mem_chart_source E x
  have hc : ContinuousAt c x := c.continuousAt hcx
  obtain ⟨r,hr,hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hV (c.open_target.mem_nhds (c.map_source hcx)))
  obtain ⟨e,he,hws⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (c.open_source.mem_nhds hcx)
      (hc.preimage_mem_nhds (ball_mem_nhds _ (half_pos hr))))
  let T := closedBall (c x) r
  have ht : T ⊆ (extChartAt 𝓘(ℝ,E) x).target := by
    simpa [mfld_simps] using (show T ⊆ (chartAt E x).target from fun _ hy => (hrV hy).2)
  obtain ⟨L,hL,hl⟩ := chart_jet_bound x (isCompact_closedBall _ _) ht
  obtain ⟨C,hC,hc'⟩ := scaled_average E
  obtain ⟨χ,hχ₀,hχ₁,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,E)
    c.open_source.isClosed_compl (isClosed_closedBall (x:=x) (ε:=e))
    (disjoint_left.mpr fun _ h₁ h₂ => h₁ (hws h₂).1) (n:=⊤)
  have h0 : 1 ≤ K^2 := one_le_pow₀ hK
  have hD : C ≤ K^2*L*C := le_mul_of_one_le_left (zero_le_one.trans hC)
    (one_le_mul_of_one_le_of_one_le h0 hL)
  refine ⟨ball x e,min (r/2) 1,K^2*L*C,isOpen_ball,mem_ball_self he,
    lt_min (half_pos hr) zero_lt_one,hC.trans hD,?_⟩
  intro F hF s m hs hm hf
  have ht' : ContinuousOn (F ∘ c.symm) T :=
    hF.comp_continuousOn (c.continuousOn_symm.mono fun _ hu => (hrV hu).2)
  let f : C(T, ℝ) := ⟨_, ht'.domRestrict⟩
  have htc : IsClosed T := isClosed_closedBall
  obtain ⟨f',hf'⟩ := f.exists_extension htc.isClosedEmbedding_subtypeVal
  have hEq (v : E) (hv : v ∈ T) : f' v = F (c.symm v) :=
    DFunLike.congr_fun hf' (⟨v,hv⟩ : T)
  let δ := s/K
  have hd : 0 < δ := div_pos hs.1 hk
  have hd' : δ ≤ s := div_le_self hs.1.le hK
  have hδ : δ ≤ 1 := hd'.trans (hs.2.trans (min_le_right _ _))
  obtain ⟨g,hg,hpoint⟩ := hc' _ f'.continuous δ hd
  let u := fun y => χ y * g (c y)
  have hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ u := by
    intro y
    by_cases hy : y ∈ c.source
    · exact (χ.contMDiff y).mul ((contMDiff_iff_contDiff.mpr hg).contMDiffAt.comp y
        ((contMDiffOn_chart (I:=𝓘(ℝ,E)) (x:=x)).contMDiffAt (c.open_source.mem_nhds hy)))
    · apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hχ₀.filter_mono (nhds_le_nhdsSet (show y ∈ c.sourceᶜ from hy))] with z hz
      simp [u,hz]
  refine ⟨u,hu,?_⟩
  intro y hy
  have hy' := ball_subset_closedBall hy
  have hcy := (hws hy').1
  have hyT : c y ∈ T := ball_subset_closedBall
    ((ball_subset_ball (half_lt_self hr).le) (hws hy').2)
  have hp := hpoint (c y) (F y) m hm (fun z hz => by
    have hz' : c y-z ∈ T := by
      have hv : dist (c y) (c x) < r/2 := (hws hy').2
      apply mem_closedBall.mpr
      refine (dist_triangle (c y-z) (c y) (c x)).trans ?_
      rw [dist_eq_norm_sub,sub_right_comm,sub_self,zero_sub,norm_neg]
      linarith [hs.2.trans (min_le_left _ _)]
    rw [hEq _ hz']
    apply hf
    have hb := hback _ (hrV hz').1 _ (hrV hyT).1
    change dist (c.symm (c y-z)) (c.symm (c y)) ≤ K * dist (c y-z) (c y) at hb
    rw [c.left_inv hcy,dist_eq_norm_sub,sub_right_comm,sub_self,zero_sub,norm_neg] at hb
    exact hb.trans (by rw [mul_comm]; exact (le_div_iff₀ hk).mp hz))
  refine ⟨?_,?_⟩
  · rw [show u y = g (c y) by simp [u,hχ₁.self_of_nhdsSet _ hy']]
    exact hp.1.trans (mul_le_mul_of_nonneg_right hD hm)
  have hχ : ∀ᶠ w in 𝓝 (c y), χ (c.symm w) = 1 := by
    have hv := hχ₁.filter_mono (nhds_le_nhdsSet hy')
    rw [← c.left_inv hcy] at hv
    exact (c.continuousAt_symm (c.map_source hcy)).eventually hv
  have heg : localPotential E u x =ᶠ[𝓝 (c y)] g := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hcy),hχ] with w hw hw'
    change χ (c.symm w) * g (c (c.symm w)) = _
    rw [hw',one_mul,c.right_inv hw]
  have hb := hl u hu (c y) hyT g heg δ (C*m) hd hδ
    (mul_nonneg (zero_le_one.trans hC) hm) hp.2.1 hp.2.2
  rw [show (extChartAt 𝓘(ℝ,E) x).symm (c y) = y from c.left_inv hcy] at hb
  intro X hX
  obtain ⟨hD',hH'⟩ := hb X hX
  have hs' : s = K*δ := (mul_div_cancel₀ s hk.ne').symm
  rw [hs',mul_pow,mul_assoc K δ,mul_assoc (K^2) (δ^2)]
  constructor
  · refine (mul_le_mul_of_nonneg_left hD' hk.le).trans ?_
    rw [mul_assoc _ C m,mul_assoc (K^2) L]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hK]) (by positivity)
  · exact (mul_le_mul_of_nonneg_left hH' (sq_nonneg K)).trans_eq (by ring)

end MAKH.AB.Auxiliary
