module

public import MAKH.GeoPathScalarCoord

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

variable {f : ∀ x : M, TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → ℝ}

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000

/-- At this point estimate the differential in all horizontal directions
of the two-vector bundle, with both vectors in the closed unit ball. -/
def AtBound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    (f : ∀ x : M, TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → ℝ)
    (x : M) (C : ℝ) : Prop :=
  ∀ (γ : ℝ → M) (t : ℝ), γ t = x → MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ,E) γ t →
    ∀ W Z : ∀ s, TangentSpace 𝓘(ℝ,E) (γ s),
      MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ,E)).tangent (fun s ↦ TotalSpace.mk' E (γ s) (W s)) t →
      MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ,E)).tangent (fun s ↦ TotalSpace.mk' E (γ s) (Z s)) t →
      alongCurve (leviCivitaConnection 𝓘(ℝ,E) M) γ W t = 0 →
      alongCurve (leviCivitaConnection 𝓘(ℝ,E) M) γ Z t = 0 →
      ‖W t‖ ≤ 1 → ‖Z t‖ ≤ 1 →
      ∃ d : ℝ, HasDerivAt (fun u ↦ f (γ u) (W u) (Z u)) d t ∧
        ‖d‖ ≤ C*‖curveVelocity 𝓘(ℝ,E) γ t‖

theorem estimate_local (hf : SmoothPair E f) (p : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 p, AtBound E f x C := by
  obtain ⟨A,hA,ha⟩ := coord_bounds (E:=E) p
  obtain ⟨B,hB,hb⟩ := pair_fderiv_local hf p A
  refine ⟨B * (A + A*A*A),by positivity,?_⟩
  filter_upwards [ha,hb] with x hx hb'
  intro γ t he hγ W Z hW hZ hW₀ hZ₀ hw hz
  subst x
  obtain ⟨hp,hT,hΓ⟩ := hx
  let T := (trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ (γ t)
  let cv := curveVelocity I₀ γ t
  let w := sectionCoord ℝ (F:=E) γ W p
  let z := sectionCoord ℝ (F:=E) γ Z p
  let β := fun u ↦ (extChartAt I₀ p (γ u), w u, z u)
  let Γ := localConnection E p (γ t)
  let β' := (T cv, -(Γ (w t) (T cv)), -(Γ (z t) (T cv)))
  have hbase := base_coord_deriv p hp hγ
  have h₁ := parallel_coord_deriv p hp hγ W hW hW₀
  have h₂ := parallel_coord_deriv p hp hγ Z hZ hZ₀
  rw [hbase.deriv] at h₁ h₂
  have hd : HasDerivAt β β' t := hbase.prodMk (h₁.prodMk h₂)
  have heq : (fun s ↦ f (γ s) (W s) (Z s)) =ᶠ[𝓝 t] (inPairChart E f p ∘ β) := by
    have hopen : IsOpen (extChartAt I₀ p).source := by simpa [mfld_simps] using (chartAt E p).open_source
    filter_upwards [hγ.continuousAt.eventually (hopen.mem_nhds hp)] with s hs
    simp only [Function.comp_apply,β,w,z,sectionCoord_apply]
    exact (inPairChart_apply (f:=f) p hs (W s) (Z s)).symm
  have hf' := (hf p (β t) ((extChartAt I₀ p).map_source hp)).differentiableAt_one
  refine ⟨_,(hf'.hasFDerivAt.comp_hasDerivAt t hd).congr_of_eventuallyEq heq,?_⟩
  have hT' (v : TangentSpace I₀ (γ t)) : ‖T v‖ ≤ A*‖v‖ :=
    (T.le_opNorm v).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  have h1 : ‖w t‖ ≤ A := by rw [show w t = T (W t) by unfold w T; rw [sectionCoord_apply]]; exact (hT' (W t)).trans (mul_le_of_le_one_right hA.le hw)
  have h2 : ‖z t‖ ≤ A := by rw [show z t = T (Z t) by unfold z T; rw [sectionCoord_apply]]; exact (hT' (Z t)).trans (mul_le_of_le_one_right hA.le hz)
  have h3 (u : E) (hu : ‖u‖ ≤ A) : ‖Γ u (T cv)‖ ≤ (A + A*A*A)*‖cv‖ := by
    calc
      _ ≤ ‖Γ‖ * ‖u‖ * ‖T cv‖ := ((Γ u).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (Γ.le_opNorm _) (norm_nonneg _))
      _ ≤ A*A*(A*‖cv‖) := by gcongr; exact hT' _
      _ ≤ _ := by nlinarith only [mul_nonneg hA.le (norm_nonneg cv)]
  apply (ContinuousLinearMap.le_opNorm _ β').trans
  rw [mul_assoc]
  apply mul_le_mul (hb' _ _ h1 h2) _ (norm_nonneg _) hB.le
  simp only [β',Prod.norm_def,max_le_iff,norm_neg]
  exact ⟨(hT' cv).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)),h3 _ h1,h3 _ h2⟩


theorem AtBound.mono {C D : ℝ} {x : M} (h : AtBound E f x C) (hle : C ≤ D) :
    AtBound E f x D := by
  intro γ t hx hγ W Z hW hZ hW₀ hZ₀ hw hz
  obtain ⟨d,hd,hb⟩ := h γ t hx hγ W Z hW hZ hW₀ hZ₀ hw hz
  exact ⟨d,hd,hb.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩

theorem estimate_uniform [CompactSpace M] (hf : SmoothPair E f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : M, AtBound E f x C := by
  suffices h : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ (univ : Set M), AtBound E f x C by simpa using h
  refine isCompact_univ.induction_on ⟨1,zero_lt_one,by simp⟩
    (fun _ _ hst ⟨C,hC,h⟩ ↦ ⟨C,hC,fun x hx ↦ h x (hst hx)⟩)
    (fun _ _ ⟨C,hC,h⟩ ⟨D,_,g⟩ ↦ ⟨max C D,lt_max_of_lt_left hC,fun x hx ↦ ?_⟩) fun x _ ↦ ?_
  · rcases hx with hx | hx
    · exact (h x hx).mono (le_max_left _ _)
    · exact (g x hx).mono (le_max_right _ _)
  · obtain ⟨C,hC,h⟩ := estimate_local hf x
    exact ⟨{y | AtBound E f y C},mem_nhdsWithin_of_mem_nhds h,C,hC,fun _ hy ↦ hy⟩

end MAKH.GeoPath
