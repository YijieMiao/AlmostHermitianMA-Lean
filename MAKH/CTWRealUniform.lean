module

public import MAKH.CTWRealFinal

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

set_option maxHeartbeats 1600000 in
/-- Use the same reference form for the path and the final trace
estimate. Write the path in that background with logarithmic data
`t F + G`, where `exp G = ω^n / χ^n`. The constants are simultaneous
in the entire interval of parameters. -/
theorem modulus_of_uniform_trace (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F)
    (htrace : ∀ (A R : ℝ) (Ω : ℝ → ℝ), 0 ≤ A → 0 < R → MonotoneOn Ω (Icc 0 R) →
      (∀ t ∈ Icc 0 R, 0 ≤ Ω t) → DiniAt Ω R (1/2) →
      ∃ T : ℝ, ∀ (u G : M → ℝ) (b : ℝ) (τ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ G →
        (∀ x, |G x| ≤ A) → IsDataModulus G Ω R →
        ContMDiff I₀ 𝓘(ℝ) ∞ u → solution n hw hχ u G b →
        TraceDensity n hw hχ u τ → (⨆ x, τ x) ≤ T)
    : PathModulus 2 n hw F := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I₀ x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=E)
      (V:=fun x : M ↦ TangentSpace I₀ x)
  obtain ⟨G,hG⟩ := (background_ratio hd hJ hw hχ).exists
  have hG' := background_ratio_smooth hd hJ hw hχ hG
  have hdist := Mollify.riemannian_chart_distance (E:=E) (M:=M)
  obtain ⟨L,hL,hLip⟩ := Mollify.smooth_lipschitz hdist hF
  obtain ⟨L',hL',hLip'⟩ := Mollify.smooth_lipschitz hdist hG'
  obtain ⟨A,hA⟩ := (isCompact_range hF.continuous.abs).bddAbove
  obtain ⟨B,hB⟩ := (isCompact_range hG'.continuous.abs).bddAbove
  let Ω := fun r : ℝ ↦ (L+L') * r ^ (1:ℝ)
  have hp : 0 ≤ L + L' := add_nonneg hL hL'
  have hi : DiniAt Ω 1 1 := (power_dini hp zero_lt_one zero_lt_one zero_lt_one).1
  have hi' : DiniAt Ω 1 (1/2) :=
    (power_dini hp zero_lt_one zero_lt_one (show 0 < (1:ℝ)/2 by norm_num)).1
  have hmo : MonotoneOn Ω (Icc 0 1) := by
    intro x _ y _ h
    simpa [Ω] using mul_le_mul_of_nonneg_left h hp
  have hnn (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ Ω x := by
    simpa [Ω] using mul_nonneg hp hx.1
  obtain ⟨T,hT⟩ := htrace (max (A+B) 0) 1 Ω (le_max_right _ _) zero_lt_one hmo hnn hi'
  have h := (TraceForward.forward hd hn hJ hw hχ hg 1 (max (A+B) 0) T Ω hi).2
  intro p
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((chartAt E p).open_target.mem_nhds (mem_chart_target E p))
  refine ⟨_,closedBall_mem_nhds _ hr,fun ε hε ↦ ?_⟩
  obtain ⟨d,hd',hd''⟩ := h p _ (isCompact_closedBall _ _) hs ε hε
  refine ⟨d,hd',fun t φ b hφ hsol y hy z hz hyz ↦ ?_⟩
  let g := fun p ↦ (t:ℝ)*F p + G p
  have hsm : ContMDiff I₀ 𝓘(ℝ) ∞ g :=
    ((contMDiff_const (c := (t:ℝ))).mul hF).add hG'
  have hs' : solution n hw hχ φ g b := by
    refine ⟨hsol.1,hsol.2.1,hsol.2.2.1,fun x ↦ ?_⟩
    rw [hsol.2.2.2 x,hG x,smul_smul,← Real.exp_add,add_right_comm]
  have hbound (x : M) : |g x| ≤ max (A+B) 0 := by
    refine (abs_add_le _ _).trans ((add_le_add ?_ (hB (mem_range_self x))).trans (le_max_left _ _))
    rw [abs_mul,abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) t.property.2).trans (hA (mem_range_self x))
  have hm : IsDataModulus g Ω 1 := by
    refine (Frozen.holder_inputs hp zero_lt_one _ ?_).1
    intro x x'
    unfold g
    rw [add_sub_add_comm,← mul_sub,Real.rpow_one,add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hLip' x x'))
    rw [abs_mul,abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) t.property.2).trans (hLip _ _)
  obtain ⟨τ,hτ⟩ := (trace_exists hd hJ hw hχ φ).exists
  rw [← hessian_dist]
  refine (dist_eq_norm (fderiv ℝ (fderiv ℝ (localPotential E φ p)) y)
    (fderiv ℝ (fderiv ℝ (localPotential E φ p)) z)).trans_lt ?_
  exact hd'' _ _ _ _ hs' hφ hbound hm hτ (hT φ g b τ hsm hbound hm hφ hs' hτ) y hy z hz hyz.le

end MAKH.CTW
