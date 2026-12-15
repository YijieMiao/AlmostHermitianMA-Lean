module
public import Paper.BTTransfer
public import MAKH.BTTestSpan

/-! Regular measures on a coordinate ball are determined by their
smooth tests. The approximations are supported in a common compact
subset of the ball. No total mass bound on the open ball is needed. -/

@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT
set_option maxHeartbeats 1400000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {z : E} {R : ℝ}

theorem equal_on_smooth_tests {μ ν : Measure (ball z R)} (hm : μ.Regular) (hn : ν.Regular)
    (h : ∀ g : E → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ ball z R →
      (∫ x : ball z R, g x ∂μ) = ∫ x : ball z R, g x ∂ν) : μ = ν := by
  refine equal_on_tests hm hn fun g hg hs => ?_
  let e := fun k : ℕ => 1 / ((k:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he' (k) : 0 < e k := by unfold e; positivity
  choose a ha hd hk using fun k =>
    hg.exists_contDiff_approx ⊤ (ε := fun _ => e k) continuous_const (fun _ => he' k)
  have hsp (k) : tsupport (a k) ⊆ ball z R := (closure_mono (hk k)).trans hs
  obtain ⟨η,hη,hηs,hηg⟩ := test_cutoff hs
  obtain ⟨φ,hφ⟩ := restrict_test hη hηs
  obtain ⟨ψ,hψ⟩ := restrict_test hg hs
  have hl (ρ : Measure (ball z R)) [ρ.Regular] :
      Tendsto (fun k => ∫ x : ball z R, a k x ∂ρ) atTop
        (𝓝 (∫ x : ball z R, g x ∂ρ)) := by
    have hi := (map_continuous φ).norm.integrable_of_hasCompactSupport
      (μ:=ρ) φ.hasCompactSupport.norm
    have hj := (map_continuous ψ).norm.integrable_of_hasCompactSupport
      (μ:=ρ) ψ.hasCompactSupport.norm
    refine tendsto_integral_of_dominated_convergence (fun x => ‖φ x‖ + ‖ψ x‖)
      (fun k => ((ha k).continuous.comp continuous_subtype_val).aestronglyMeasurable)
      (hi.add hj) (fun k => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · by_cases hx : g x = 0
      · have hz : a k x = 0 := by
          by_contra h'
          exact hk k (show (x:E) ∈ Function.support (a k) from h') hx
        rw [hz,norm_zero]
        exact add_nonneg (norm_nonneg _) (norm_nonneg _)
      · have h1 := hηg (subset_tsupport g hx)
        rw [hφ,hψ,h1,Pi.one_apply,norm_one]
        have he1 : e k ≤ 1 := by
          unfold e
          rw [div_le_iff₀ (by positivity),one_mul]
          simp
        have hu := dist_triangle (a k x) (g x) 0
        rw [dist_zero_right,dist_zero_right] at hu
        exact hu.trans
          (add_le_add_left ((hd k x).le.trans he1) _)
    · exact tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun k => dist_nonneg) (fun k => (hd k x).le) he)
  exact tendsto_nhds_unique (hl μ) ((hl ν).congr' (Eventually.of_forall fun k =>
    (h _ (ha k) (hsp k)).symm))

end MAKH.BT
