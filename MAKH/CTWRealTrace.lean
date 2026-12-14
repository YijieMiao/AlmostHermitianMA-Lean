module

public import MAKH.CTWRealExistence
public import MAKH.TraceWindowHolderData
public import MAKH.Holder

@[expose] public section

noncomputable section

open Bundle Filter Topology Set Module Metric
open scoped Manifold ContDiff

namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong MAKH.TwoPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M} {F : M → ℝ}

local notation "I₀" => 𝓘(ℝ,E)

set_option maxHeartbeats 1400000 in
/-- A single second-order trace bound along the path suffices for the
modulus at order two. This applies the forward estimate on smooth
solutions only and makes no appeal to existence for other data. -/
theorem modulus_of_path_trace (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F)
    (hT : ∃ T : ℝ, ∀ (t : Icc (0:ℝ) 1) (φ : M → ℝ) (b : ℝ) (τ : M → ℝ),
      ContMDiff I₀ 𝓘(ℝ) ∞ φ → solution n hw hw φ (fun x ↦ (t:ℝ)*F x) b →
      TraceDensity n hw hw φ τ → (⨆ x, τ x) ≤ T) :
    PathModulus 2 n hw F := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I₀ x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=E)
      (V:=fun x : M ↦ TangentSpace I₀ x)
  obtain ⟨T,hT⟩ := hT
  obtain ⟨L,hL,hLip⟩ := Mollify.smooth_lipschitz
    (Mollify.riemannian_chart_distance (E:=E) (M:=M)) hF
  obtain ⟨A,hA⟩ := (isCompact_range hF.continuous.abs).bddAbove
  let Ω := fun r : ℝ ↦ L * r ^ (1:ℝ)
  have hi : DiniAt Ω 1 1 := (power_dini hL zero_lt_one zero_lt_one zero_lt_one).1
  have h := (TraceForward.forward hd hn hJ hw hw hg 1 A T Ω hi).2
  intro p
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((chartAt E p).open_target.mem_nhds (mem_chart_target E p))
  refine ⟨_,closedBall_mem_nhds _ hr,fun ε hε ↦ ?_⟩
  obtain ⟨d,hd',hd''⟩ := h p _ (isCompact_closedBall _ _) hs ε hε
  refine ⟨d,hd',fun t φ b hφ hsol y hy z hz hyz ↦ ?_⟩
  have hbound (x : M) : |(t:ℝ)*F x| ≤ A := by
    rw [abs_mul,abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) t.property.2).trans (hA (mem_range_self x))
  have hm : IsDataModulus (fun x ↦ (t:ℝ)*F x) Ω 1 := by
    refine (Frozen.holder_inputs hL zero_lt_one _ ?_).1
    intro x x'
    rw [← mul_sub,abs_mul,abs_of_nonneg t.property.1,Real.rpow_one]
    exact (mul_le_of_le_one_left (abs_nonneg _) t.property.2).trans (hLip _ _)
  obtain ⟨τ,hτ⟩ := (trace_exists hd hJ hw hw φ).exists
  rw [← hessian_dist]
  refine (dist_eq_norm (fderiv ℝ (fderiv ℝ (localPotential E φ p)) y)
    (fderiv ℝ (fderiv ℝ (localPotential E φ p)) z)).trans_lt ?_
  exact hd'' _ _ _ _ hsol hφ hbound hm hτ (hT t φ b τ hφ hsol hτ) y hy z hz hyz.le

end MAKH.CTW
