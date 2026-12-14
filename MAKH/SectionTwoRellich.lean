module

public import MAKH.CTWRellich
public import MAKH.Compactness

@[expose] public section
noncomputable section

open Bundle Set Filter MeasureTheory Topology Metric Module TauCeti TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace
namespace MAKH.Abp
open MAKH.AH MAKH.Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
local notation "I₀" => 𝓘(ℝ,E)
local notation "dV" => riemannianVolume I₀ M
set_option maxHeartbeats 780000

open SobolevH1

section LowerExponent

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The value of an L² class as an L¹ class on a finite measure space. -/
def lowerExponent (v : Lp ℝ 2 μ) : Lp ℝ 1 μ :=
  ((Lp.memLp v).mono_exponent one_le_two).toLp v

theorem lowerExponent_ae (v : Lp ℝ 2 μ) : lowerExponent v =ᵐ[μ] v :=
  MemLp.coeFn_toLp _

theorem lowerExponent_dist (v w : Lp ℝ 2 μ) :
    dist (lowerExponent v) (lowerExponent w) ≤
      (μ univ ^ (1 - 1 / (2 : ENNReal).toReal)).toReal * dist v w := by
  rw [dist_eq_norm,dist_eq_norm,L1.norm_eq_integral_norm]
  refine le_trans (le_of_eq ?_) (Lp.integral_norm_le_mul_norm (v-w))
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (lowerExponent v) (lowerExponent w),
    Lp.coeFn_sub v w,lowerExponent_ae v,lowerExponent_ae w] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,h₃,h₄]

end LowerExponent

/-- The actual completion of smooth functions for the global Dirichlet
norm. The subsequence is L¹ Cauchy even for nonsmooth members of H¹. -/
theorem rellich_h1 (u : ℕ → SobolevH1 I₀ M) {B : ℝ} (hb : ∀ i, ‖u i‖ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ CauchySeq (fun i => lowerExponent (toLp (u (σ i)))) := by
  let T := toLp (I:=I₀) (M:=M)
  have ht : IsCompactOperator T := CTW.rellich_toLp
  obtain ⟨s,hs,hi⟩ := ht.image_closedBall_subset_compact (f := T.toLinearMap) B
  have hm (i : ℕ) : T (u i) ∈ s :=
    hi ⟨u i,by simpa using hb i,rfl⟩
  obtain ⟨_,_,σ,hσ,hc⟩ := hs.tendsto_subseq hm
  have hl := cauchySeq_iff_tendsto_dist_atTop_0.mp hc.cauchySeq
  have hh := hl.const_mul ((dV univ ^ (1 - 1 / (2 : ENNReal).toReal)).toReal)
  rw [mul_zero] at hh
  refine ⟨σ,hσ,cauchySeq_iff_tendsto_dist_atTop_0.mpr ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => lowerExponent_dist _ _) hh

/-- The Cauchy sequence for a smooth input is represented by the same
continuous functions as in the chart ABP estimate. -/
theorem rellich_smooth (u : ℕ → C^∞⟮I₀,M; ℝ⟯)
    {B : ℝ} (hb : ∀ i, ‖ofSmooth (u i)‖ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      CauchySeq (fun i => ContinuousMap.toLp 1 dV ℝ (u (σ i) : C(M,ℝ))) := by
  obtain ⟨σ,hσ,hs⟩ := rellich_h1 (fun i => ofSmooth (u i)) hb
  have he (φ : C^∞⟮I₀,M; ℝ⟯) : lowerExponent (toLp (ofSmooth φ)) =
      ContinuousMap.toLp 1 dV ℝ (φ : C(M,ℝ)) := by
    apply Lp.ext
    exact ((lowerExponent_ae _).trans (toLp_ofSmooth_ae_eq φ)).trans
      (ContinuousMap.coeFn_toLp (p:=1) (𝕜:=ℝ) dV (φ : C(M,ℝ))).symm
  simp_rw [he] at hs
  exact ⟨σ,hσ,hs⟩

end MAKH.Abp
