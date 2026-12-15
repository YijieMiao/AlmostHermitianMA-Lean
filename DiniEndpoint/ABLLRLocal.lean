module

public import DiniEndpoint.ABLLRChart

/-! A compactness bound with nonparallel arguments in the three tangent slots. -/

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.AB.Cov
open MAKH.GeoPath MAKH.Riemannian

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 4096

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

local notation "I₀" => 𝓘(ℝ,E)

variable {f : ∀ x : M, TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → ℝ}

def TripleSlope (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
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
      ∀ D : ℝ, 0 ≤ D → ‖curveVelocity 𝓘(ℝ,E) γ t‖ ≤ 1 →
    ‖alongCurve (leviCivitaConnection 𝓘(ℝ,E) M) γ W t‖ ≤ D →
    ‖alongCurve (leviCivitaConnection 𝓘(ℝ,E) M) γ Z t‖ ≤ D →
    ‖alongCurve (leviCivitaConnection 𝓘(ℝ,E) M) γ R t‖ ≤ D →
    ‖W t‖ ≤ 1 → ‖Z t‖ ≤ 1 → ‖R t‖ ≤ 1 →
      ‖deriv (fun u ↦ f (γ u) (W u) (Z u) (R u)) t‖ ≤ C*(1+D)

theorem triple_slope_local (hf : SmoothTriple E f) (p : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 p, TripleSlope E f x C := by
  obtain ⟨A,hA,ha⟩ := coord_bounds (E:=E) p
  obtain ⟨B,hB,hb⟩ := triple_fderiv_local hf p A
  refine ⟨B * (A + A*A*A),by positivity,?_⟩
  filter_upwards [ha,hb] with x hx hb'
  intro γ t he hγ W Z R hW hZ hR D hD hcv hW₀ hZ₀ hR₀ hw hz hr
  subst x
  obtain ⟨hp,hT,hΓ⟩ := hx
  let T := (trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ (γ t)
  let cv := curveVelocity I₀ γ t
  let w := sectionCoord ℝ (F:=E) γ W p
  let z := sectionCoord ℝ (F:=E) γ Z p
  let k := sectionCoord ℝ (F:=E) γ R p
  let β := fun u ↦ (extChartAt I₀ p (γ u), w u, z u, k u)
  let Γ := localConnection E p (γ t)
  let dW := alongCurve (leviCivitaConnection I₀ M) γ W t
  let dZ := alongCurve (leviCivitaConnection I₀ M) γ Z t
  let dR := alongCurve (leviCivitaConnection I₀ M) γ R t
  let β' := (T cv, T dW - Γ (w t) (T cv), T dZ - Γ (z t) (T cv), T dR - Γ (k t) (T cv))
  have hbase := base_coord_deriv p hp hγ
  have h₁ := section_deriv p hp hγ W hW
  have h₂ := section_deriv p hp hγ Z hZ
  have h₃ := section_deriv p hp hγ R hR
  have hd : HasDerivAt β β' t := hbase.prodMk (h₁.prodMk (h₂.prodMk h₃))
  have heq : (fun s ↦ f (γ s) (W s) (Z s) (R s)) =ᶠ[𝓝 t] (inTripleChart E f p ∘ β) := by
    have hopen : IsOpen (extChartAt I₀ p).source := by simpa [mfld_simps] using (chartAt E p).open_source
    filter_upwards [hγ.continuousAt.eventually (hopen.mem_nhds hp)] with s hs
    simp only [Function.comp_apply,β,w,z,k,sectionCoord_apply]
    exact (inTripleChart_apply (f:=f) p hs (W s) (Z s) (R s)).symm
  have hf' := (hf p (β t) ((extChartAt I₀ p).map_source hp)).differentiableAt_one
  rw [((hf'.hasFDerivAt.comp_hasDerivAt t hd).congr_of_eventuallyEq heq).deriv]
  have hT' (v : TangentSpace I₀ (γ t)) : ‖T v‖ ≤ A*‖v‖ :=
    (T.le_opNorm v).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  have h1 : ‖w t‖ ≤ A := by rw [show w t = T (W t) by unfold w T; rw [sectionCoord_apply]]; exact (hT' (W t)).trans (mul_le_of_le_one_right hA.le hw)
  have h2 : ‖z t‖ ≤ A := by rw [show z t = T (Z t) by unfold z T; rw [sectionCoord_apply]]; exact (hT' (Z t)).trans (mul_le_of_le_one_right hA.le hz)
  have h4 : ‖k t‖ ≤ A := by rw [show k t = T (R t) by unfold k T; rw [sectionCoord_apply]]; exact (hT' (R t)).trans (mul_le_of_le_one_right hA.le hr)
  have hcv' : ‖T cv‖ ≤ A := (hT' cv).trans (mul_le_of_le_one_right hA.le hcv)
  have h3 (u : E) (hu : ‖u‖ ≤ A) (L : TangentSpace I₀ (γ t)) (hL : ‖L‖ ≤ D) :
      ‖T L - Γ u (T cv)‖ ≤ (A + A*A*A)*(1+D) := by
    calc
      _ ≤ ‖T L‖ + ‖Γ u (T cv)‖ := norm_sub_le _ _
      _ ≤ A*‖L‖ + ‖Γ‖ * ‖u‖ * ‖T cv‖ := add_le_add (hT' L) (((Γ u).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (Γ.le_opNorm _) (norm_nonneg _)))
      _ ≤ A*D + A*A*A := by gcongr
      _ ≤ _ := by nlinarith only [hA,mul_nonneg (show 0 ≤ A*A*A by positivity) hD]
  apply (ContinuousLinearMap.le_opNorm _ β').trans
  rw [mul_assoc]
  apply mul_le_mul (hb' _ _ _ h1 h2 h4) _ (norm_nonneg _) hB.le
  simp only [β',Prod.norm_def,max_le_iff]
  exact ⟨hcv'.trans (le_trans (le_add_of_nonneg_right (by positivity))
    (le_mul_of_one_le_right (by positivity) (by linarith only [hD]))),
    h3 _ h1 _ hW₀,h3 _ h2 _ hZ₀,h3 _ h4 _ hR₀⟩

theorem TripleSlope.mono {C D : ℝ} {x : M} (h : TripleSlope E f x C) (hle : C ≤ D) :
    TripleSlope E f x D := by
  intro γ t hx hγ W Z R hW hZ hR d hd hcv hW₀ hZ₀ hR₀ hw hz hr
  exact (h γ t hx hγ W Z R hW hZ hR d hd hcv hW₀ hZ₀ hR₀ hw hz hr).trans
    (mul_le_mul_of_nonneg_right hle (by positivity))

theorem triple_slope_uniform [CompactSpace M] (hf : SmoothTriple E f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : M, TripleSlope E f x C := by
  suffices h : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ (univ : Set M), TripleSlope E f x C by simpa using h
  refine isCompact_univ.induction_on ⟨1,zero_lt_one,by simp⟩
    (fun _ _ hst ⟨C,hC,h⟩ ↦ ⟨C,hC,fun x hx ↦ h x (hst hx)⟩)
    (fun _ _ ⟨C,hC,h⟩ ⟨D,_,g⟩ ↦ ⟨max C D,lt_max_of_lt_left hC,fun x hx ↦ ?_⟩) fun x _ ↦ ?_
  · rcases hx with hx | hx
    · exact (h x hx).mono (le_max_left _ _)
    · exact (g x hx).mono (le_max_right _ _)
  · obtain ⟨C,hC,h⟩ := triple_slope_local hf x
    exact ⟨{y | TripleSlope E f y C},mem_nhdsWithin_of_mem_nhds h,C,hC,fun _ hy ↦ hy⟩

end MAKH.AB.Cov
