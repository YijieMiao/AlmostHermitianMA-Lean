module

public import MAKH.GeoPathScalarCoord
public import MAKH.GeoTripleCoord

@[expose] public section

noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.GeoPath

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

local notation "I₀" => 𝓘(ℝ,E)


open MAKH.Riemannian

variable {f : ∀ x : M, TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → ℝ}

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I₀ x)]
  [IsContMDiffRiemannianBundle I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x)] in
theorem inTripleChart_apply (p : M) {x : M} (hx : x ∈ (extChartAt I₀ p).source)
    (V X Y : TangentSpace I₀ x) :
    let A := (trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ x
    inTripleChart E f p (extChartAt I₀ p x,A V,A X,A Y) = f x V X Y := by
  intro A
  have aux {q : M} (T U W : TangentSpace I₀ q) (h : q = x) (hT : T = V) (hU : U = X) (hW : W = Y) :
      f q T U W = f x V X Y := by subst q; rw [hT,hU,hW]
  exact aux _ _ _ ((extChartAt I₀ p).left_inv hx) (chart_recovers p hx V) (chart_recovers p hx X) (chart_recovers p hx Y)


omit [RiemannianBundle (fun x : M ↦ TangentSpace I₀ x)]
  [IsContMDiffRiemannianBundle I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x)] in
theorem triple_fderiv_local (hf : SmoothTriple E f) (p : M) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 p, ∀ V X Y : E, ‖V‖ ≤ A → ‖X‖ ≤ A → ‖Y‖ ≤ A →
      ‖fderiv ℝ (inTripleChart E f p) (extChartAt I₀ p x,V,X,Y)‖ ≤ C := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (extChartAt_target_mem_nhds (I:=I₀) p)
  let K := closedBall (extChartAt I₀ p p) (r/2)
  let L := closedBall (0:E) A
  have hK : IsCompact (K ×ˢ L ×ˢ L ×ˢ L) :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hs : ContinuousOn (fderiv ℝ (inTripleChart E f p)) (K ×ˢ L ×ˢ L ×ˢ L) := by
    intro z hz
    have hx : z.1 ∈ (extChartAt I₀ p).target :=
      hh (closedBall_subset_ball (half_lt_self hr) hz.1)
    exact ((hf p z hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hs
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  have h0 := (continuousAt_extChartAt (I:=I₀) p).eventually
    (closedBall_mem_nhds (extChartAt I₀ p p) (half_pos hr))
  filter_upwards [h0] with x hx
  intro V X Y hV hX hY
  exact (hC (extChartAt I₀ p x,V,X,Y) ⟨hx,mem_closedBall_zero_iff.mpr hV,
    mem_closedBall_zero_iff.mpr hX,mem_closedBall_zero_iff.mpr hY⟩).trans
    (le_max_right _ _)
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000

/-- At this point estimate the differential in all horizontal directions
of the bundle of triples, with all three vectors in the closed unit ball. -/
def TripleBound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    (f : ∀ x : M, TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → ℝ)
    (x : M) (C : ℝ) : Prop :=
  ∀ (γ : ℝ → M) (t : ℝ), γ t = x → MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ,E) γ t →
    ∀ W Z R : ∀ s, TangentSpace 𝓘(ℝ,E) (γ s),
      MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ,E)).tangent (fun s ↦ TotalSpace.mk' E (γ s) (W s)) t →
      MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ,E)).tangent (fun s ↦ TotalSpace.mk' E (γ s) (Z s)) t →
      MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ,E)).tangent (fun s ↦ TotalSpace.mk' E (γ s) (R s)) t →
      alongCurve (leviCivitaConnection 𝓘(ℝ,E) M) γ W t = 0 →
      alongCurve (leviCivitaConnection 𝓘(ℝ,E) M) γ Z t = 0 →
      alongCurve (leviCivitaConnection 𝓘(ℝ,E) M) γ R t = 0 →
      ‖W t‖ ≤ 1 → ‖Z t‖ ≤ 1 → ‖R t‖ ≤ 1 →
      ∃ d : ℝ, HasDerivAt (fun u ↦ f (γ u) (W u) (Z u) (R u)) d t ∧
        ‖d‖ ≤ C*‖curveVelocity 𝓘(ℝ,E) γ t‖

theorem triple_estimate_local (hf : SmoothTriple E f) (p : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 p, TripleBound E f x C := by
  obtain ⟨A,hA,ha⟩ := coord_bounds (E:=E) p
  obtain ⟨B,hB,hb⟩ := triple_fderiv_local hf p A
  refine ⟨B * (A + A*A*A),by positivity,?_⟩
  filter_upwards [ha,hb] with x hx hb'
  intro γ t he hγ W Z R hW hZ hR hW₀ hZ₀ hR₀ hw hz hr
  subst x
  obtain ⟨hp,hT,hΓ⟩ := hx
  let T := (trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ (γ t)
  let cv := curveVelocity I₀ γ t
  let w := sectionCoord ℝ (F:=E) γ W p
  let z := sectionCoord ℝ (F:=E) γ Z p
  let k := sectionCoord ℝ (F:=E) γ R p
  let β := fun u ↦ (extChartAt I₀ p (γ u), w u, z u, k u)
  let Γ := localConnection E p (γ t)
  let β' := (T cv, -(Γ (w t) (T cv)), -(Γ (z t) (T cv)), -(Γ (k t) (T cv)))
  have hbase := base_coord_deriv p hp hγ
  have h₁ := parallel_coord_deriv p hp hγ W hW hW₀
  have h₂ := parallel_coord_deriv p hp hγ Z hZ hZ₀
  have h₃ := parallel_coord_deriv p hp hγ R hR hR₀
  rw [hbase.deriv] at h₁ h₂ h₃
  have hd : HasDerivAt β β' t := hbase.prodMk (h₁.prodMk (h₂.prodMk h₃))
  have heq : (fun s ↦ f (γ s) (W s) (Z s) (R s)) =ᶠ[𝓝 t] (inTripleChart E f p ∘ β) := by
    have hopen : IsOpen (extChartAt I₀ p).source := by simpa [mfld_simps] using (chartAt E p).open_source
    filter_upwards [hγ.continuousAt.eventually (hopen.mem_nhds hp)] with s hs
    simp only [Function.comp_apply,β,w,z,k,sectionCoord_apply]
    exact (inTripleChart_apply (f:=f) p hs (W s) (Z s) (R s)).symm
  have hf' := (hf p (β t) ((extChartAt I₀ p).map_source hp)).differentiableAt_one
  refine ⟨_,(hf'.hasFDerivAt.comp_hasDerivAt t hd).congr_of_eventuallyEq heq,?_⟩
  have hT' (v : TangentSpace I₀ (γ t)) : ‖T v‖ ≤ A*‖v‖ :=
    (T.le_opNorm v).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  have h1 : ‖w t‖ ≤ A := by rw [show w t = T (W t) by unfold w T; rw [sectionCoord_apply]]; exact (hT' (W t)).trans (mul_le_of_le_one_right hA.le hw)
  have h2 : ‖z t‖ ≤ A := by rw [show z t = T (Z t) by unfold z T; rw [sectionCoord_apply]]; exact (hT' (Z t)).trans (mul_le_of_le_one_right hA.le hz)
  have h4 : ‖k t‖ ≤ A := by rw [show k t = T (R t) by unfold k T; rw [sectionCoord_apply]]; exact (hT' (R t)).trans (mul_le_of_le_one_right hA.le hr)
  have h3 (u : E) (hu : ‖u‖ ≤ A) : ‖Γ u (T cv)‖ ≤ (A + A*A*A)*‖cv‖ := by
    calc
      _ ≤ ‖Γ‖ * ‖u‖ * ‖T cv‖ := ((Γ u).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (Γ.le_opNorm _) (norm_nonneg _))
      _ ≤ A*A*(A*‖cv‖) := by gcongr; exact hT' _
      _ ≤ _ := by nlinarith only [mul_nonneg hA.le (norm_nonneg cv)]
  apply (ContinuousLinearMap.le_opNorm _ β').trans
  rw [mul_assoc]
  apply mul_le_mul (hb' _ _ _ h1 h2 h4) _ (norm_nonneg _) hB.le
  simp only [β',Prod.norm_def,max_le_iff,norm_neg]
  exact ⟨(hT' cv).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)),h3 _ h1,h3 _ h2,h3 _ h4⟩


theorem TripleBound.mono {C D : ℝ} {x : M} (h : TripleBound E f x C) (hle : C ≤ D) :
    TripleBound E f x D := by
  intro γ t hx hγ W Z R hW hZ hR hW₀ hZ₀ hR₀ hw hz hr
  obtain ⟨d,hd,hb⟩ := h γ t hx hγ W Z R hW hZ hR hW₀ hZ₀ hR₀ hw hz hr
  exact ⟨d,hd,hb.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩

theorem triple_estimate_uniform [CompactSpace M] (hf : SmoothTriple E f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : M, TripleBound E f x C := by
  suffices h : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ (univ : Set M), TripleBound E f x C by simpa using h
  refine isCompact_univ.induction_on ⟨1,zero_lt_one,by simp⟩
    (fun _ _ hst ⟨C,hC,h⟩ ↦ ⟨C,hC,fun x hx ↦ h x (hst hx)⟩)
    (fun _ _ ⟨C,hC,h⟩ ⟨D,_,g⟩ ↦ ⟨max C D,lt_max_of_lt_left hC,fun x hx ↦ ?_⟩) fun x _ ↦ ?_
  · rcases hx with hx | hx
    · exact (h x hx).mono (le_max_left _ _)
    · exact (g x hx).mono (le_max_right _ _)
  · obtain ⟨C,hC,h⟩ := triple_estimate_local hf x
    exact ⟨{y | TripleBound E f y C},mem_nhdsWithin_of_mem_nhds h,C,hC,fun _ hy ↦ hy⟩

end MAKH.GeoPath
