module

public import MAKH.MaxBasePenalty
public import MAKH.MaxBaseTaylor

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace ContDiff
namespace MAKH.Profile

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : X → E → ℝ} {θ : ℝ → ℝ} {K B ρ : ℝ}

theorem orbit_strict (hρ : 0 < ρ) (hK : 0 < K)
    (h : ∀ x, ContDiff ℝ ∞ (U x)) (h0 : ∀ x, U x 0 = 0)
    (hx : ∃ x e, ‖e‖ = 1 ∧ Jet.d2 (U x) 0 e e = K)
    (hl : ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] 0, c * √r ≤ gaugeI θ r) :
    ∃ q ∈ trialValues U (penalty θ) B ρ, K/2 < q := by
  obtain ⟨x,e,he,he'⟩ := hx
  obtain ⟨b,M,d,hM,hd,hc⟩ := orbit_cubic (h x) (h0 x) he he'
  obtain ⟨c,hc₁,hc₂⟩ := hl
  obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hc₂
  let σ : ℝ := √(1/3)
  have hσ : 0 < σ := by unfold σ; positivity
  have hs : (∫ t, (id t)^2 ∂intervalLaw) = σ^2 :=
    intervalLaw_second.trans (Real.sq_sqrt (by norm_num)).symm
  let δ := min (min ρ d) (a/σ/2)
  have hδ : 0 < δ := lt_min (lt_min hρ hd) (half_pos (div_pos ha hσ))
  have hδ₁ : δ ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₃ : δ ≤ a/σ/2 := min_le_right _ _
  have ht (t : ℝ) (ht₀ : 0 < t) (ht : t ≤ δ) := linear_trial (z:=id) he ht₀
    (ht.trans hδ₁) intervalLaw_memLp intervalLaw_mean intervalLaw_bound hσ hs B
  have hv := strict_linear_test (X:=e) (I:=fun t => gaugeI θ (σ*t)) (z:=id)
    intervalLaw_memLp intervalLaw_mean intervalLaw_bound hσ hs hK hM
    (show 0 < c * √σ by positivity) hδ (fun s hs' => hc s (hs'.trans hδ₂))
    (fun t hp h' => profile_integrable (h x).continuous
      (ht t hp h').1.aestronglyMeasurable (ht t hp h').2.2.1)
    (fun t hp h' => by
      have hu : σ*t < a := by
        rw [mul_comm,← lt_div_iff₀ hσ]
        linarith
      rw [mul_assoc, ← Real.sqrt_mul hσ.le]
      exact ha' ⟨mul_pos hσ hp,hu⟩)
  obtain ⟨t,hq,ht'⟩ := (hv.and (Ioo_mem_nhdsGT hδ)).exists
  obtain ⟨hp,hm,hb,_,hP⟩ := ht t ht'.1 ht'.2.le
  have ht₀ := ht'.1
  refine ⟨_,trial_of_profile (U:=U) (B:=B) (x:=x) (penalty θ)
    hp.aestronglyMeasurable hm hb (by rw [hP]; positivity),?_⟩
  rw [hP,penalty,← mul_pow,Real.sqrt_sq (by positivity : 0 ≤ σ*t),mul_pow]
  exact hq

end MAKH.Profile
