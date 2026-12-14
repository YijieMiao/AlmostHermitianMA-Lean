module

public import MAKH.TraceForwardLocal

@[expose] public section

noncomputable section
open Bundle Manifold Filter Topology Set Metric Module TauCeti.Manifold
open MAKH.Riemannian MAKH.AH MAKH.GeoPath MAKH.TwoPoint
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.TraceForward

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {M : Type*} [MetricSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable [CompactSpace M] [ConnectedSpace M] [IsRiemannianManifold 𝓘(ℝ,V) M]
  {n : ℕ} {J : EndField V M} {ωg χ : TwoField V M}

/-- Lemma 4.1, first assertion. The constant is fixed before a potential,
right-hand side, normalizing constant, or representative of the trace is chosen. -/
theorem global_forward (hd : finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (R A T : ℝ) (Ω : ℝ → ℝ) (hi : DiniAt Ω R 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) →
      IsDataModulus F Ω R → TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T → hessianSup (E:=V) φ ≤ C := by
  let P (x : M) (C : ℝ) := ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) →
      IsDataModulus F Ω R → TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T →
    ∀ X : TangentSpace I₀ x, ‖X‖ = 1 →
      |hessian I₀ φ x X X| ≤ C + hessianSup (E:=V) φ / 2
  have hl (p : M) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 p, P x C := by
    obtain ⟨U,hU,C,hC,hmain⟩ := local_forward hd hn hJ hw hχ hg R A T Ω hi p
      (extChartAt I₀ p p) (mem_extChartAt_target _)
    obtain ⟨δ,_,h⟩ := hmain 0 le_rfl 1 zero_lt_one
    refine ⟨C,hC,?_⟩
    filter_upwards [(continuousAt_extChartAt (I:=I₀) p).eventually hU,
      extChartAt_source_mem_nhds (I:=I₀) p] with x hx hs
    intro φ F b τ hsol hsmooth hF hmod ht hτ
    have h' := (h φ F b τ hsol hsmooth hF hmod ht hτ).1 _ hx
    rw [(extChartAt I₀ p).left_inv hs] at h'
    exact h'
  have hu : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ (univ : Set M), P x C := by
    refine isCompact_univ.induction_on ⟨1,zero_lt_one,by simp⟩
      (fun _ _ hst ⟨C,hC,h⟩ ↦ ⟨C,hC,fun x hx ↦ h x (hst hx)⟩)
      (fun _ _ ⟨C,hC,h⟩ ⟨D,_,g⟩ ↦ ⟨max C D,lt_max_of_lt_left hC,fun x hx ↦ ?_⟩) fun x _ ↦ ?_
    · intro φ F b τ hs hφ hF hm ht hτ X hX
      rcases hx with hx | hx
      · exact (h x hx φ F b τ hs hφ hF hm ht hτ X hX).trans
          (add_le_add_left (le_max_left _ _) _)
      · exact (g x hx φ F b τ hs hφ hF hm ht hτ X hX).trans
          (add_le_add_left (le_max_right _ _) _)
    · obtain ⟨C,hC,h⟩ := hl x
      exact ⟨{y | P y C},mem_nhdsWithin_of_mem_nhds h,C,hC,fun _ hy ↦ hy⟩
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨2*C,by positivity,?_⟩
  intro φ F b τ hs hφ hF hm ht hτ
  have hH := hessianSup_nonneg hφ
  have hbound : hessianSup (E:=V) φ ≤ C + hessianSup (E:=V) φ / 2 :=
    (hessianSup_le_iff_unit hφ (by positivity)).mpr fun x ↦
      h x (mem_univ x) φ F b τ hs hφ hF hm ht hτ
  linarith only [hbound]

end MAKH.TraceForward
